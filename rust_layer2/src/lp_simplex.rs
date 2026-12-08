//! Sparse Markowitz LU + Bounded Dual Simplex + Exact Zero-Dependency BigRat Farkas Clearing + Dual-Phi Cut Finder.
//!
//! Ported genuinely from Paper III Key 1 (`key1_bidirectional_sp.py`) with zero external crates.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use crate::instance::{Incidence, Instance};
use crate::ledger::BitLedger;

pub const EPS_PRIMAL: f64 = 1e-7;
pub const EPS_DUAL: f64 = 1e-8;
pub const EPS_PIV: f64 = 1e-9;
pub const EPS_ZERO: f64 = 1e-12;
pub const EPS_CUT: f64 = 1e-5;
pub const REFACTOR_FREQ: usize = 35;

// ---------------------------------------------------------------------------
// Zero-Dependency Arbitrary-Precision Integer & Rational (`BigInt`, `BigRat`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    /// -1, 0, or 1
    sign: i8,
    /// Little-endian base 2^32 limbs
    limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            sign: 0,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            sign: 1,
            limbs: vec![1],
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self::from_i128(v as i128)
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let sign = if v < 0 { -1 } else { 1 };
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag & 0xffff_ffff) as u32);
            mag >>= 32;
        }
        Self { sign, limbs }
    }

    pub fn from_u128(mut mag: u128) -> Self {
        if mag == 0 {
            return Self::zero();
        }
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag & 0xffff_ffff) as u32);
            mag >>= 32;
        }
        Self { sign: 1, limbs }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.sign = 0;
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.sign == 0
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.sign == 1 && self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn neg(&self) -> Self {
        if self.sign == 0 {
            Self::zero()
        } else {
            Self {
                sign: -self.sign,
                limbs: self.limbs.clone(),
            }
        }
    }

    pub fn abs(&self) -> Self {
        if self.sign == 0 {
            Self::zero()
        } else {
            Self {
                sign: 1,
                limbs: self.limbs.clone(),
            }
        }
    }

    fn cmp_abs(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let len = a.len().max(b.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry: u64 = 0;
        for i in 0..len {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum & 0xffff_ffff) as u32);
            carry = sum >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Requires a >= b
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for i in 0..a.len() {
            let av = a[i] as u64;
            let mut carry: u64 = 0;
            for j in 0..b.len() {
                let prod = av * (b[j] as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (prod & 0xffff_ffff) as u32;
                carry = prod >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn shl1_add_bit(limbs: &mut Vec<u32>, bit: u32) {
        let mut carry = bit;
        for l in limbs.iter_mut() {
            let next_carry = *l >> 31;
            *l = (*l << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            limbs.push(carry);
        }
    }

    fn shl_bits(&self, shift: u32) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = (shift / 32) as usize;
        let bit_shift = shift % 32;
        let mut limbs = vec![0u32; word_shift];
        let mut carry: u32 = 0;
        for &l in &self.limbs {
            if bit_shift == 0 {
                limbs.push(l);
            } else {
                limbs.push((l << bit_shift) | carry);
                carry = l >> (32 - bit_shift);
            }
        }
        if carry != 0 {
            limbs.push(carry);
        }
        let mut res = Self {
            sign: self.sign,
            limbs,
        };
        res.normalize();
        res
    }

    fn shr1(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let mut limbs = self.limbs.clone();
        let mut carry: u32 = 0;
        for l in limbs.iter_mut().rev() {
            let next_carry = (*l & 1) << 31;
            *l = (*l >> 1) | carry;
            carry = next_carry;
        }
        let mut res = Self {
            sign: self.sign,
            limbs,
        };
        res.normalize();
        res
    }

    /// Exact unsigned Euclidean division `(q, r)` for `a >= 0, b > 0`.
    fn div_rem_abs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "BigInt division by zero");
        if Self::cmp_abs(a, b) == Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        // Fast path when b fits in u32
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = (rem << 32) | (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }

        let mut q = vec![0u32; a.len()];
        let mut r: Vec<u32> = Vec::new();
        for wi in (0..a.len()).rev() {
            let word = a[wi];
            for bi in (0..32).rev() {
                let bit = (word >> bi) & 1;
                Self::shl1_add_bit(&mut r, bit);
                if Self::cmp_abs(&r, b) != Ordering::Less {
                    r = Self::sub_abs(&r, b);
                    q[wi] |= 1u32 << bi;
                }
            }
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        (q, r)
    }

    fn gcd_abs(mut a: Vec<u32>, mut b: Vec<u32>) -> Vec<u32> {
        while !b.is_empty() {
            let (_, r) = Self::div_rem_abs(&a, &b);
            a = b;
            b = r;
        }
        a
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.sign == other.sign {
            let mut res = Self {
                sign: self.sign,
                limbs: Self::add_abs(&self.limbs, &other.limbs),
            };
            res.normalize();
            res
        } else {
            match Self::cmp_abs(&self.limbs, &other.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut res = Self {
                        sign: self.sign,
                        limbs: Self::sub_abs(&self.limbs, &other.limbs),
                    };
                    res.normalize();
                    res
                }
                Ordering::Less => {
                    let mut res = Self {
                        sign: other.sign,
                        limbs: Self::sub_abs(&other.limbs, &self.limbs),
                    };
                    res.normalize();
                    res
                }
            }
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut res = Self {
            sign: self.sign * other.sign,
            limbs: Self::mul_abs(&self.limbs, &other.limbs),
        };
        res.normalize();
        res
    }

    pub fn to_u128(&self) -> Option<u128> {
        if self.sign < 0 || self.limbs.len() > 4 {
            return None;
        }
        let mut val: u128 = 0;
        for (i, &l) in self.limbs.iter().enumerate() {
            val |= (l as u128) << (32 * i);
        }
        Some(val)
    }

    pub fn to_i128(&self) -> Option<i128> {
        if self.is_zero() {
            return Some(0);
        }
        if self.limbs.len() > 4 {
            return None;
        }
        let mut mag: u128 = 0;
        for (i, &l) in self.limbs.iter().enumerate() {
            mag |= (l as u128) << (32 * i);
        }
        if self.sign > 0 {
            if mag <= i128::MAX as u128 {
                Some(mag as i128)
            } else {
                None
            }
        } else if mag <= (i128::MAX as u128) + 1 {
            if mag == (i128::MAX as u128) + 1 {
                Some(i128::MIN)
            } else {
                Some(-(mag as i128))
            }
        } else {
            None
        }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.sign != other.sign {
            return self.sign.cmp(&other.sign);
        }
        if self.sign == 0 {
            return Ordering::Equal;
        }
        let c = Self::cmp_abs(&self.limbs, &other.limbs);
        if self.sign > 0 {
            c
        } else {
            c.reverse()
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self {
            num: BigInt::from_i64(v),
            den: BigInt::one(),
        }
    }

    pub fn from_i128(v: i128) -> Self {
        Self {
            num: BigInt::from_i128(v),
            den: BigInt::one(),
        }
    }

    pub fn from_pair(num: BigInt, den: BigInt) -> Self {
        assert!(!den.is_zero(), "BigRat zero denominator");
        if num.is_zero() {
            return Self::zero();
        }
        let sign = num.sign * den.sign;
        let g = BigInt::gcd_abs(num.limbs.clone(), den.limbs.clone());
        let (n_limbs, _) = BigInt::div_rem_abs(&num.limbs, &g);
        let (d_limbs, _) = BigInt::div_rem_abs(&den.limbs, &g);
        let mut rn = BigInt {
            sign,
            limbs: n_limbs,
        };
        rn.normalize();
        let mut rd = BigInt {
            sign: 1,
            limbs: d_limbs,
        };
        rd.normalize();
        Self { num: rn, den: rd }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[inline]
    pub fn is_pos(&self) -> bool {
        self.num.sign > 0
    }

    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.den == other.den {
            return Self::from_pair(self.num.add(&other.num), self.den.clone());
        }
        let num = self.num.mul(&other.den).add(&other.num.mul(&self.den));
        let den = self.den.mul(&other.den);
        Self::from_pair(num, den)
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        Self::from_pair(self.num.mul(&other.num), self.den.mul(&other.den))
    }

    pub fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero(), "BigRat division by zero");
        if self.is_zero() {
            return Self::zero();
        }
        Self::from_pair(self.num.mul(&other.den), self.den.mul(&other.num))
    }

    /// Nearest integer to `self * 2^k` as `i128` (returns `None` on overflow).
    pub fn round_scaled_pow2(&self, k: u32) -> Option<i128> {
        if self.is_zero() {
            return Some(0);
        }
        let scaled = self.num.abs().shl_bits(k);
        let half_den = self.den.shr1();
        let adj = scaled.add(&half_den);
        let (q_limbs, _) = BigInt::div_rem_abs(&adj.limbs, &self.den.limbs);
        let q = BigInt {
            sign: self.num.sign,
            limbs: q_limbs,
        };
        q.to_i128()
    }
}

// ---------------------------------------------------------------------------
// 1. Sparse Markowitz LU + Eta-File + Exact BigRat Basis Solver
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct SparseMarkowitzLU {
    pub m: usize,
    pub l_ops: Vec<(usize, usize, f64)>,
    pub u_rows: Vec<BTreeMap<usize, f64>>,
    pub piv_order: Vec<(usize, usize)>,
    pub etas: Vec<(usize, f64, Vec<(usize, f64)>)>,
    pub singular: bool,
}

impl SparseMarkowitzLU {
    pub fn new(m: usize) -> Self {
        Self {
            m,
            l_ops: Vec::new(),
            u_rows: vec![BTreeMap::new(); m],
            piv_order: Vec::new(),
            etas: Vec::new(),
            singular: false,
        }
    }

    pub fn factorize(&mut self, basis_cols: &[BTreeMap<usize, f64>]) -> bool {
        let m = self.m;
        self.l_ops.clear();
        self.piv_order.clear();
        self.etas.clear();
        self.singular = false;

        if m == 0 {
            self.u_rows.clear();
            return true;
        }

        let mut rows: Vec<BTreeMap<usize, f64>> = vec![BTreeMap::new(); m];
        let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); m];
        for c in 0..m {
            for (&r, &v) in &basis_cols[c] {
                if v.abs() > EPS_ZERO {
                    rows[r].insert(c, v);
                    col_rows[c].insert(r);
                }
            }
        }

        let mut active_rows = vec![true; m];
        let mut active_cols = vec![true; m];
        let mut row_singletons = VecDeque::new();
        let mut col_singletons = VecDeque::new();
        for r in 0..m {
            if rows[r].len() == 1 {
                row_singletons.push_back(r);
            }
        }
        for c in 0..m {
            if col_rows[c].len() == 1 {
                col_singletons.push_back(c);
            }
        }

        for _step in 0..m {
            let mut pr: Option<usize> = None;
            let mut pc: Option<usize> = None;

            while let Some(r_cand) = row_singletons.pop_front() {
                if active_rows[r_cand] && rows[r_cand].len() == 1 {
                    let (&c_cand, &val) = rows[r_cand].iter().next().unwrap();
                    if active_cols[c_cand] && val.abs() > 1e-10 {
                        pr = Some(r_cand);
                        pc = Some(c_cand);
                        break;
                    }
                }
            }

            if pr.is_none() {
                while let Some(c_cand) = col_singletons.pop_front() {
                    if active_cols[c_cand] && col_rows[c_cand].len() == 1 {
                        let &r_cand = col_rows[c_cand].iter().next().unwrap();
                        if active_rows[r_cand] {
                            let val = *rows[r_cand].get(&c_cand).unwrap_or(&0.0);
                            if val.abs() > 1e-10 {
                                pr = Some(r_cand);
                                pc = Some(c_cand);
                                break;
                            }
                        }
                    }
                }
            }

            if pr.is_none() {
                let mut best_score = usize::MAX;
                let mut best_abs = 0.0f64;
                let mut by_len: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
                for r in 0..m {
                    if !active_rows[r] {
                        continue;
                    }
                    let rl = rows[r].len();
                    if rl == 0 {
                        self.singular = true;
                        return false;
                    }
                    if rl <= 32 {
                        let lst = by_len.entry(rl).or_default();
                        if lst.len() < 8 {
                            lst.push(r);
                        }
                        if rl == 2 && lst.len() >= 8 {
                            break;
                        }
                    }
                }
                let mut short_rows: Vec<usize> = Vec::with_capacity(16);
                for (_, lst) in by_len {
                    for r in lst {
                        short_rows.push(r);
                        if short_rows.len() >= 16 {
                            break;
                        }
                    }
                    if short_rows.len() >= 16 {
                        break;
                    }
                }
                if short_rows.is_empty() {
                    let mut rem: Vec<usize> = (0..m).filter(|&r| active_rows[r]).collect();
                    rem.sort_by_key(|&r| (rows[r].len(), r));
                    rem.truncate(16);
                    short_rows = rem;
                }

                for &r in &short_rows {
                    let mut row_max = 0.0f64;
                    for &val in rows[r].values() {
                        row_max = row_max.max(val.abs());
                    }
                    if row_max <= 1e-11 {
                        self.singular = true;
                        return false;
                    }
                    let rlen_m1 = rows[r].len() - 1;
                    let thresh = 0.05 * row_max;
                    for (&c, &val) in &rows[r] {
                        let aval = val.abs();
                        if aval < thresh || aval < 1e-10 {
                            continue;
                        }
                        let score = rlen_m1 * col_rows[c].len().saturating_sub(1);
                        if score < best_score || (score == best_score && aval > best_abs) {
                            best_score = score;
                            best_abs = aval;
                            pr = Some(r);
                            pc = Some(c);
                            if score == 0 {
                                break;
                            }
                        }
                    }
                    if best_score == 0 {
                        break;
                    }
                }

                if pr.is_none() {
                    let mut rem: Vec<usize> = (0..m).filter(|&r| active_rows[r]).collect();
                    rem.sort_by_key(|&r| (rows[r].len(), r));
                    for r in rem {
                        let rlen_m1 = rows[r].len() - 1;
                        for (&c, &val) in &rows[r] {
                            let aval = val.abs();
                            if aval > 1e-11 {
                                let score = rlen_m1 * col_rows[c].len().saturating_sub(1);
                                if score < best_score || (score == best_score && aval > best_abs) {
                                    best_score = score;
                                    best_abs = aval;
                                    pr = Some(r);
                                    pc = Some(c);
                                }
                            }
                        }
                        if pr.is_some() {
                            break;
                        }
                    }
                }
            }

            let (Some(pr), Some(pc)) = (pr, pc) else {
                self.singular = true;
                return false;
            };

            let piv_val = *rows[pr].get(&pc).unwrap_or(&0.0);
            if piv_val.abs() <= 1e-12 {
                self.singular = true;
                return false;
            }

            self.piv_order.push((pr, pc));
            active_rows[pr] = false;
            active_cols[pc] = false;

            let piv_row_terms: Vec<(usize, f64)> =
                rows[pr].iter().map(|(&c, &v)| (c, v)).collect();
            for &(c, _) in &piv_row_terms {
                if c != pc {
                    col_rows[c].remove(&pr);
                    if col_rows[c].len() == 1 && active_cols[c] {
                        col_singletons.push_back(c);
                    }
                }
            }

            let elim_rows: Vec<usize> = col_rows[pc].iter().copied().collect();
            col_rows[pc].clear();
            for r in elim_rows {
                if r == pr || !active_rows[r] {
                    continue;
                }
                let entry = rows[r].remove(&pc).unwrap_or(0.0);
                if entry.abs() <= EPS_ZERO {
                    continue;
                }
                let mult = entry / piv_val;
                self.l_ops.push((pr, r, mult));
                for &(c, pv) in &piv_row_terms {
                    if c == pc {
                        continue;
                    }
                    let nv = *rows[r].get(&c).unwrap_or(&0.0) - mult * pv;
                    if nv.abs() <= EPS_ZERO {
                        if rows[r].remove(&c).is_some() {
                            col_rows[c].remove(&r);
                            if col_rows[c].len() == 1 && active_cols[c] {
                                col_singletons.push_back(c);
                            }
                        }
                    } else {
                        if !rows[r].contains_key(&c) {
                            col_rows[c].insert(r);
                        }
                        rows[r].insert(c, nv);
                    }
                }
                if rows[r].len() == 1 {
                    row_singletons.push_back(r);
                }
            }
        }

        self.u_rows = rows;
        true
    }

    pub fn ftran(&self, rhs: &[f64]) -> Vec<f64> {
        let m = self.m;
        let mut x = rhs.to_vec();
        if m == 0 {
            return x;
        }
        for &(pr, r, mult) in &self.l_ops {
            let xp = x[pr];
            if xp != 0.0 {
                x[r] -= mult * xp;
            }
        }
        let mut sol = vec![0.0f64; m];
        for &(pr, pc) in self.piv_order.iter().rev() {
            let mut s = x[pr];
            let mut diag = 1.0f64;
            for (&c, &val) in &self.u_rows[pr] {
                if c == pc {
                    diag = val;
                } else {
                    s -= val * sol[c];
                }
            }
            sol[pc] = s / diag;
        }
        for (r_piv, piv_inv, off_diag) in &self.etas {
            let val = sol[*r_piv];
            if val != 0.0 {
                sol[*r_piv] = val * (*piv_inv);
                for &(i, coef) in off_diag {
                    sol[i] += val * coef;
                }
            }
        }
        sol
    }

    pub fn ftran_map(&self, rhs_map: &BTreeMap<usize, f64>) -> Vec<f64> {
        let mut x = vec![0.0f64; self.m];
        for (&r, &v) in rhs_map {
            x[r] = v;
        }
        self.ftran(&x)
    }

    pub fn btran(&self, rhs: &[f64]) -> Vec<f64> {
        let m = self.m;
        let mut w = rhs.to_vec();
        if m == 0 {
            return w;
        }
        for (r_piv, piv_inv, off_diag) in self.etas.iter().rev() {
            let mut acc = w[*r_piv] * (*piv_inv);
            for &(i, coef) in off_diag {
                let wi = w[i];
                if wi != 0.0 {
                    acc += wi * coef;
                }
            }
            w[*r_piv] = acc;
        }
        let mut z = vec![0.0f64; m];
        for &(pr, pc) in &self.piv_order {
            let wc = w[pc];
            if wc != 0.0 {
                let diag = self.u_rows[pr][&pc];
                let zp = wc / diag;
                z[pr] = zp;
                for (&c, &val) in &self.u_rows[pr] {
                    if c != pc {
                        w[c] -= val * zp;
                    }
                }
            }
        }
        for &(pr, r, mult) in self.l_ops.iter().rev() {
            let zr = z[r];
            if zr != 0.0 {
                z[pr] -= mult * zr;
            }
        }
        z
    }

    pub fn append_eta(&mut self, r_piv: usize, v_col: &[f64]) -> bool {
        let piv = v_col[r_piv];
        if piv.abs() < 1e-8 {
            return false;
        }
        let piv_inv = 1.0 / piv;
        let mut off_diag = Vec::new();
        for (i, &vi) in v_col.iter().enumerate() {
            if i != r_piv && vi.abs() > EPS_ZERO {
                off_diag.push((i, -vi * piv_inv));
            }
        }
        self.etas.push((r_piv, piv_inv, off_diag));
        true
    }
}

/// Exact `BigRat` sparse Markowitz LU solve for `B^T u = rhs`.
pub fn solve_exact_rat_transpose(
    m: usize,
    basis_cols: &[BTreeMap<usize, BigRat>],
    rhs: &[BigRat],
) -> Option<Vec<BigRat>> {
    if m == 0 {
        return Some(Vec::new());
    }
    let mut rows: Vec<BTreeMap<usize, BigRat>> = vec![BTreeMap::new(); m];
    let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); m];
    for c in 0..m {
        for (&r, v) in &basis_cols[c] {
            if !v.is_zero() {
                rows[r].insert(c, v.clone());
                col_rows[c].insert(r);
            }
        }
    }

    let mut active_rows = vec![true; m];
    let mut active_cols = vec![true; m];
    let mut piv_order: Vec<(usize, usize)> = Vec::with_capacity(m);
    let mut l_ops: Vec<(usize, usize, BigRat)> = Vec::new();
    let mut row_singletons: VecDeque<usize> = (0..m).filter(|&r| rows[r].len() == 1).collect();
    let mut col_singletons: VecDeque<usize> = (0..m).filter(|&c| col_rows[c].len() == 1).collect();

    for _ in 0..m {
        let mut pr: Option<usize> = None;
        let mut pc: Option<usize> = None;
        while let Some(rc) = row_singletons.pop_front() {
            if active_rows[rc] && rows[rc].len() == 1 {
                let (&cc, val) = rows[rc].iter().next().unwrap();
                if active_cols[cc] && !val.is_zero() {
                    pr = Some(rc);
                    pc = Some(cc);
                    break;
                }
            }
        }
        if pr.is_none() {
            while let Some(cc) = col_singletons.pop_front() {
                if active_cols[cc] && col_rows[cc].len() == 1 {
                    let &rc = col_rows[cc].iter().next().unwrap();
                    if active_rows[rc] && rows[rc].get(&cc).is_some_and(|v| !v.is_zero()) {
                        pr = Some(rc);
                        pc = Some(cc);
                        break;
                    }
                }
            }
        }
        if pr.is_none() {
            let mut best_score = usize::MAX;
            let mut rem: Vec<usize> = (0..m).filter(|&r| active_rows[r]).collect();
            rem.sort_by_key(|&r| (rows[r].len(), r));
            for r in rem {
                if rows[r].is_empty() {
                    return None;
                }
                let rlen_m1 = rows[r].len() - 1;
                for (&c, val) in &rows[r] {
                    if val.is_zero() {
                        continue;
                    }
                    let score = rlen_m1 * col_rows[c].len().saturating_sub(1);
                    if score < best_score {
                        best_score = score;
                        pr = Some(r);
                        pc = Some(c);
                        if score == 0 {
                            break;
                        }
                    }
                }
                if best_score == 0 {
                    break;
                }
            }
        }

        let (Some(pr), Some(pc)) = (pr, pc) else {
            return None;
        };

        let piv_val = rows[pr].get(&pc)?.clone();
        piv_order.push((pr, pc));
        active_rows[pr] = false;
        active_cols[pc] = false;

        let piv_terms: Vec<(usize, BigRat)> =
            rows[pr].iter().map(|(&c, v)| (c, v.clone())).collect();
        for &(c, _) in &piv_terms {
            if c != pc {
                col_rows[c].remove(&pr);
                if col_rows[c].len() == 1 && active_cols[c] {
                    col_singletons.push_back(c);
                }
            }
        }

        let elim_rows: Vec<usize> = col_rows[pc].iter().copied().collect();
        col_rows[pc].clear();
        for r in elim_rows {
            if r == pr || !active_rows[r] {
                continue;
            }
            let Some(entry) = rows[r].remove(&pc) else {
                continue;
            };
            if entry.is_zero() {
                continue;
            }
            let mult = entry.div(&piv_val);
            l_ops.push((pr, r, mult.clone()));
            for &(c, ref pv) in &piv_terms {
                if c == pc {
                    continue;
                }
                let nv = rows[r]
                    .get(&c)
                    .cloned()
                    .unwrap_or_else(BigRat::zero)
                    .sub(&mult.mul(pv));
                if nv.is_zero() {
                    if rows[r].remove(&c).is_some() {
                        col_rows[c].remove(&r);
                        if col_rows[c].len() == 1 && active_cols[c] {
                            col_singletons.push_back(c);
                        }
                    }
                } else {
                    if !rows[r].contains_key(&c) {
                        col_rows[c].insert(r);
                    }
                    rows[r].insert(c, nv);
                }
            }
            if rows[r].len() == 1 {
                row_singletons.push_back(r);
            }
        }
    }

    let mut w = rhs.to_vec();
    let mut z = vec![BigRat::zero(); m];
    for &(pr, pc) in &piv_order {
        let wc = w[pc].clone();
        if !wc.is_zero() {
            let zp = wc.div(&rows[pr][&pc]);
            z[pr] = zp.clone();
            for (&c, val) in &rows[pr] {
                if c != pc {
                    w[c] = w[c].sub(&val.mul(&zp));
                }
            }
        }
    }
    for (pr, r, mult) in l_ops.iter().rev() {
        let zr = z[*r].clone();
        if !zr.is_zero() {
            z[*pr] = z[*pr].sub(&mult.mul(&zr));
        }
    }
    Some(z)
}

// ---------------------------------------------------------------------------
// 2. Integerized Farkas Output & Sparse Bounded Dual Simplex
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct IntegerFarkas {
    /// Signed multipliers on `eq_rows` (scaled by common denominator `d`)
    pub u_full: BTreeMap<usize, i128>,
    /// Non-negative multipliers on `ineq_rows` (scaled by common denominator `d`)
    pub y_full: BTreeMap<usize, i128>,
    /// Positive common denominator `d >= 1`
    pub d: i128,
}

#[derive(Clone, Debug)]
struct SubstPlan {
    n_red: usize,
    orig_to_red: Vec<isize>,
    rep_sign: Vec<i8>,
    rep_shift: Vec<i64>,
    tree_edges: Vec<(usize, usize, usize)>,
    fixed_roots: Vec<(usize, usize)>,
    kept_eq_ids: Vec<usize>,
    red_eq_rows: Vec<(BTreeMap<usize, i64>, i64)>,
    trivial_unsat_farkas: Option<IntegerFarkas>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LpStatus {
    Optimal,
    Infeasible,
    Bounded,
    Limit,
}

#[derive(Clone)]
pub struct SparseBoundedDualSimplex {
    pub n_orig: usize,
    pub eq_rows: Vec<(Vec<(usize, i64)>, i64)>,
    pub ineq_rows: Vec<(Vec<(usize, i64)>, i64)>,
    plan: SubstPlan,
    pub n_red: usize,
    pub trivial_unsat: bool,
    active_ineqs: Vec<(BTreeMap<usize, i64>, i64, usize)>,
    active_ineq_set: HashSet<usize>,
    lazy_ineq_pool: Vec<(usize, BTreeMap<usize, i64>, i64)>,
    built: bool,
    m_eq: usize,
    m_total: usize,
    n_vars_full: usize,
    col_dicts: Vec<BTreeMap<usize, f64>>,
    col_dicts_exact: Vec<BTreeMap<usize, i64>>,
    rhs_vec: Vec<f64>,
    kept_eq_active_ids: Vec<usize>,
    chosen_red_eqs: Vec<(BTreeMap<usize, i64>, i64)>,
    base_eq_basis_cols: Vec<usize>,
    basis: Vec<usize>,
    is_basic: Vec<bool>,
    nb_state: Vec<u8>,
    lu: Option<SparseMarkowitzLU>,
    x_b: Vec<f64>,
    pi: Vec<f64>,
    red_cost: Vec<f64>,
    c_full: Vec<f64>,
    pub last_x_orig: Option<Vec<f64>>,
    pub last_lp_feasible: bool,
}

impl SparseBoundedDualSimplex {
    pub fn new(
        n_orig: usize,
        eq_rows: Vec<(Vec<(usize, i64)>, i64)>,
        ineq_rows: Vec<(Vec<(usize, i64)>, i64)>,
    ) -> Self {
        let plan = Self::build_substitution_plan(n_orig, &eq_rows, &ineq_rows);
        let n_red = plan.n_red;
        let trivial_unsat = plan.trivial_unsat_farkas.is_some();
        Self {
            n_orig,
            eq_rows,
            ineq_rows,
            plan,
            n_red,
            trivial_unsat,
            active_ineqs: Vec::new(),
            active_ineq_set: HashSet::new(),
            lazy_ineq_pool: Vec::new(),
            built: false,
            m_eq: 0,
            m_total: 0,
            n_vars_full: 0,
            col_dicts: Vec::new(),
            col_dicts_exact: Vec::new(),
            rhs_vec: Vec::new(),
            kept_eq_active_ids: Vec::new(),
            chosen_red_eqs: Vec::new(),
            base_eq_basis_cols: Vec::new(),
            basis: Vec::new(),
            is_basic: Vec::new(),
            nb_state: Vec::new(),
            lu: None,
            x_b: Vec::new(),
            pi: Vec::new(),
            red_cost: Vec::new(),
            c_full: Vec::new(),
            last_x_orig: None,
            last_lp_feasible: true,
        }
    }

    pub fn trivial_farkas(&self) -> Option<IntegerFarkas> {
        self.plan.trivial_unsat_farkas.clone()
    }

    fn pullback_duals_i128(
        n: usize,
        eq_rows: &[(Vec<(usize, i64)>, i64)],
        ineq_rows: &[(Vec<(usize, i64)>, i64)],
        tree_edges: &[(usize, usize, usize)],
        fixed_roots: &[(usize, usize)],
        eq_seed: &BTreeMap<usize, i128>,
        ineq_seed: &BTreeMap<usize, i128>,
        grad_offset: Option<&[(usize, i128)]>,
    ) -> Option<(BTreeMap<usize, i128>, BTreeMap<usize, i128>)> {
        let mut u_out = eq_seed.clone();
        let y_out = ineq_seed.clone();
        let mut s = vec![0i128; n];
        if let Some(go) = grad_offset {
            for &(v, val) in go {
                s[v] = s[v].checked_add(val)?;
            }
        }
        for (&eid, &mult) in &u_out {
            if mult != 0 {
                for &(v, c) in &eq_rows[eid].0 {
                    let prod = mult.checked_mul(c as i128)?;
                    s[v] = s[v].checked_add(prod)?;
                }
            }
        }
        for (&iid, &mult) in &y_out {
            if mult != 0 {
                for &(v, c) in &ineq_rows[iid].0 {
                    let prod = mult.checked_mul(c as i128)?;
                    s[v] = s[v].checked_add(prod)?;
                }
            }
        }

        for &(p, ch, eid) in tree_edges.iter().rev() {
            let sc = s[ch];
            if sc != 0 {
                let mut ac = 0i64;
                let mut ap = 0i64;
                for &(v, c) in &eq_rows[eid].0 {
                    if v == ch {
                        ac = c;
                    } else if v == p {
                        ap = c;
                    }
                }
                debug_assert!(ac == 1 || ac == -1);
                let delta = sc.checked_neg()?.checked_div(ac as i128)?;
                let next_u = u_out.get(&eid).copied().unwrap_or(0).checked_add(delta)?;
                if next_u == 0 {
                    u_out.remove(&eid);
                } else {
                    u_out.insert(eid, next_u);
                }
                s[ch] = 0;
                s[p] = s[p].checked_add(delta.checked_mul(ap as i128)?)?;
            }
        }

        for &(root, ceid) in fixed_roots {
            let sr = s[root];
            if sr != 0 {
                let next_u = u_out.get(&ceid).copied().unwrap_or(0).checked_sub(sr)?;
                if next_u == 0 {
                    u_out.remove(&ceid);
                } else {
                    u_out.insert(ceid, next_u);
                }
                s[root] = 0;
            }
        }

        Some((u_out, y_out))
    }

    fn verify_farkas_delta_i128(&self, f: &IntegerFarkas) -> bool {
        let mut s = vec![0i128; self.n_orig];
        let mut rhs_acc: i128 = 0;
        for (&eid, &mult) in &f.u_full {
            if mult == 0 {
                continue;
            }
            if eid >= self.eq_rows.len() {
                return false;
            }
            let Some(rp) = mult.checked_mul(self.eq_rows[eid].1 as i128) else {
                return false;
            };
            let Some(nr) = rhs_acc.checked_add(rp) else {
                return false;
            };
            rhs_acc = nr;
            for &(v, c) in &self.eq_rows[eid].0 {
                let Some(p) = mult.checked_mul(c as i128) else {
                    return false;
                };
                let Some(ns) = s[v].checked_add(p) else {
                    return false;
                };
                s[v] = ns;
            }
        }
        for (&iid, &mult) in &f.y_full {
            if mult < 0 {
                return false;
            }
            if mult == 0 {
                continue;
            }
            if iid >= self.ineq_rows.len() {
                return false;
            }
            let Some(rp) = mult.checked_mul(self.ineq_rows[iid].1 as i128) else {
                return false;
            };
            let Some(nr) = rhs_acc.checked_add(rp) else {
                return false;
            };
            rhs_acc = nr;
            for &(v, c) in &self.ineq_rows[iid].0 {
                let Some(p) = mult.checked_mul(c as i128) else {
                    return false;
                };
                let Some(ns) = s[v].checked_add(p) else {
                    return false;
                };
                s[v] = ns;
            }
        }
        for si in s {
            if si < 0 {
                let Some(neg) = si.checked_neg() else {
                    return false;
                };
                let Some(nr) = rhs_acc.checked_add(neg) else {
                    return false;
                };
                rhs_acc = nr;
            }
        }
        rhs_acc < 0
    }

    fn verify_farkas_bound_i128(
        &self,
        a_terms: &[(usize, i64)],
        u_int_target: i64,
        f: &IntegerFarkas,
    ) -> bool {
        if f.d <= 0 {
            return false;
        }
        let mut delta = vec![0i128; self.n_orig];
        for &(v, c) in a_terms {
            let Some(scaled) = f.d.checked_mul(c as i128) else {
                return false;
            };
            let Some(nd) = delta[v].checked_sub(scaled) else {
                return false;
            };
            delta[v] = nd;
        }
        let mut rhs_acc: i128 = 0;
        for (&eid, &mult) in &f.u_full {
            if mult == 0 {
                continue;
            }
            let Some(rp) = mult.checked_mul(self.eq_rows[eid].1 as i128) else {
                return false;
            };
            let Some(nr) = rhs_acc.checked_add(rp) else {
                return false;
            };
            rhs_acc = nr;
            for &(v, c) in &self.eq_rows[eid].0 {
                let Some(p) = mult.checked_mul(c as i128) else {
                    return false;
                };
                let Some(nd) = delta[v].checked_add(p) else {
                    return false;
                };
                delta[v] = nd;
            }
        }
        for (&iid, &mult) in &f.y_full {
            if mult < 0 {
                return false;
            }
            if mult == 0 {
                continue;
            }
            let Some(rp) = mult.checked_mul(self.ineq_rows[iid].1 as i128) else {
                return false;
            };
            let Some(nr) = rhs_acc.checked_add(rp) else {
                return false;
            };
            rhs_acc = nr;
            for &(v, c) in &self.ineq_rows[iid].0 {
                let Some(p) = mult.checked_mul(c as i128) else {
                    return false;
                };
                let Some(nd) = delta[v].checked_add(p) else {
                    return false;
                };
                delta[v] = nd;
            }
        }
        for di in delta {
            if di < 0 {
                let Some(neg) = di.checked_neg() else {
                    return false;
                };
                let Some(nr) = rhs_acc.checked_add(neg) else {
                    return false;
                };
                rhs_acc = nr;
            }
        }
        let Some(lim) = f.d.checked_mul((u_int_target as i128) + 1) else {
            return false;
        };
        rhs_acc < lim
    }

    fn build_substitution_plan(
        n: usize,
        eq_rows: &[(Vec<(usize, i64)>, i64)],
        ineq_rows: &[(Vec<(usize, i64)>, i64)],
    ) -> SubstPlan {
        let mut const_eq: BTreeMap<usize, (i64, usize)> = BTreeMap::new();
        let mut equiv_edges: Vec<(usize, usize, usize)> = Vec::new();

        for (eid, (lhs, rhs)) in eq_rows.iter().enumerate() {
            if lhs.len() == 1 {
                let (v, c) = lhs[0];
                if c == 1 && (*rhs == 0 || *rhs == 1) {
                    if let Some(&(prev_val, prev_eid)) = const_eq.get(&v) {
                        if prev_val != *rhs {
                            let mut u_full = BTreeMap::new();
                            if prev_val > *rhs {
                                u_full.insert(prev_eid, -1);
                                u_full.insert(eid, 1);
                            } else {
                                u_full.insert(prev_eid, 1);
                                u_full.insert(eid, -1);
                            }
                            return SubstPlan {
                                n_red: 0,
                                orig_to_red: vec![-1; n],
                                rep_sign: vec![0; n],
                                rep_shift: vec![0; n],
                                tree_edges: Vec::new(),
                                fixed_roots: Vec::new(),
                                kept_eq_ids: Vec::new(),
                                red_eq_rows: Vec::new(),
                                trivial_unsat_farkas: Some(IntegerFarkas {
                                    u_full,
                                    y_full: BTreeMap::new(),
                                    d: 1,
                                }),
                            };
                        }
                    } else {
                        const_eq.insert(v, (*rhs, eid));
                    }
                }
            } else if lhs.len() == 2 {
                let (u, cu) = lhs[0];
                let (v, cv) = lhs[1];
                if ((cu, cv) == (1, -1) && *rhs == 0)
                    || ((cu, cv) == (-1, 1) && *rhs == 0)
                    || ((cu, cv) == (1, 1) && *rhs == 1)
                {
                    equiv_edges.push((u, v, eid));
                }
            }
        }

        let mut parent_uf: Vec<usize> = (0..n).collect();
        let find_uf = |uf: &mut [usize], mut x: usize| -> usize {
            while uf[x] != x {
                uf[x] = uf[uf[x]];
                x = uf[x];
            }
            x
        };

        let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
        let mut used_equiv_eids = HashSet::new();
        for &(u, v, eid) in &equiv_edges {
            let ru = find_uf(&mut parent_uf, u);
            let rv = find_uf(&mut parent_uf, v);
            if ru != rv {
                parent_uf[ru] = rv;
                adj[u].push((v, eid));
                adj[v].push((u, eid));
                used_equiv_eids.insert(eid);
            }
        }

        let mut comps: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for i in 0..n {
            let r = find_uf(&mut parent_uf, i);
            comps.entry(r).or_default().push(i);
        }

        let mut rep_var: Vec<usize> = (0..n).collect();
        let mut rep_sign: Vec<i8> = vec![1; n];
        let mut rep_shift: Vec<i64> = vec![0; n];
        let mut tree_edges: Vec<(usize, usize, usize)> = Vec::new();
        let mut fixed_roots: Vec<(usize, usize)> = Vec::new();
        let mut used_const_eids = HashSet::new();
        let mut kept_reps: Vec<usize> = Vec::new();
        let mut visited = vec![false; n];

        for (_cid, nodes) in comps {
            let root = nodes
                .iter()
                .copied()
                .find(|v| const_eq.contains_key(v))
                .unwrap_or_else(|| *nodes.iter().min().unwrap());
            if let Some(&(val, ceid)) = const_eq.get(&root) {
                rep_var[root] = root;
                rep_sign[root] = 0;
                rep_shift[root] = val;
                fixed_roots.push((root, ceid));
                used_const_eids.insert(ceid);
            } else {
                rep_var[root] = root;
                rep_sign[root] = 1;
                rep_shift[root] = 0;
                kept_reps.push(root);
            }

            visited[root] = true;
            let mut q = VecDeque::new();
            q.push_back(root);
            while let Some(p) = q.pop_front() {
                for &(ch, eid) in &adj[p] {
                    if visited[ch] {
                        continue;
                    }
                    visited[ch] = true;
                    q.push_back(ch);
                    tree_edges.push((p, ch, eid));
                    let (ref lhs, rhs) = eq_rows[eid];
                    let mut ap = 0i64;
                    let mut ac = 0i64;
                    for &(v, c) in lhs {
                        if v == p {
                            ap = c;
                        } else if v == ch {
                            ac = c;
                        }
                    }
                    let mult = (-ap * ac) as i8;
                    let const_term = rhs * ac;
                    rep_var[ch] = rep_var[p];
                    rep_sign[ch] = mult * rep_sign[p];
                    rep_shift[ch] = (mult as i64) * rep_shift[p] + const_term;
                }
            }
        }

        for (&v, &(val, ceid)) in &const_eq {
            if used_const_eids.contains(&ceid) {
                continue;
            }
            if rep_sign[v] == 0 && rep_shift[v] != val {
                let mut eq_seed = BTreeMap::new();
                eq_seed.insert(ceid, if val < rep_shift[v] { 1i128 } else { -1i128 });
                let (u_full, y_full) = Self::pullback_duals_i128(
                    n,
                    eq_rows,
                    ineq_rows,
                    &tree_edges,
                    &fixed_roots,
                    &eq_seed,
                    &BTreeMap::new(),
                    None,
                )
                .unwrap();
                return SubstPlan {
                    n_red: 0,
                    orig_to_red: vec![-1; n],
                    rep_sign,
                    rep_shift,
                    tree_edges,
                    fixed_roots,
                    kept_eq_ids: Vec::new(),
                    red_eq_rows: Vec::new(),
                    trivial_unsat_farkas: Some(IntegerFarkas {
                        u_full,
                        y_full,
                        d: 1,
                    }),
                };
            }
        }

        kept_reps.sort_unstable();
        let mut orig_to_red = vec![-1isize; n];
        for (ridx, &v) in kept_reps.iter().enumerate() {
            orig_to_red[v] = ridx as isize;
        }
        for i in 0..n {
            if rep_sign[i] != 0 {
                orig_to_red[i] = orig_to_red[rep_var[i]];
            }
        }

        let mut kept_eq_ids = Vec::new();
        let mut red_eq_rows = Vec::new();
        for (eid, (lhs, rhs)) in eq_rows.iter().enumerate() {
            if used_equiv_eids.contains(&eid) || used_const_eids.contains(&eid) {
                continue;
            }
            let mut rdict: BTreeMap<usize, i64> = BTreeMap::new();
            let mut rrhs = *rhs;
            for &(v, c) in lhs {
                let s = rep_sign[v];
                let t = rep_shift[v];
                rrhs -= c * t;
                if s != 0 {
                    let ri = orig_to_red[v] as usize;
                    let nv = rdict.get(&ri).copied().unwrap_or(0) + c * (s as i64);
                    if nv == 0 {
                        rdict.remove(&ri);
                    } else {
                        rdict.insert(ri, nv);
                    }
                }
            }
            if rdict.is_empty() {
                if rrhs != 0 {
                    let mut eq_seed = BTreeMap::new();
                    eq_seed.insert(eid, if rrhs < 0 { 1i128 } else { -1i128 });
                    let (u_full, y_full) = Self::pullback_duals_i128(
                        n,
                        eq_rows,
                        ineq_rows,
                        &tree_edges,
                        &fixed_roots,
                        &eq_seed,
                        &BTreeMap::new(),
                        None,
                    )
                    .unwrap();
                    return SubstPlan {
                        n_red: 0,
                        orig_to_red,
                        rep_sign,
                        rep_shift,
                        tree_edges,
                        fixed_roots,
                        kept_eq_ids: Vec::new(),
                        red_eq_rows: Vec::new(),
                        trivial_unsat_farkas: Some(IntegerFarkas {
                            u_full,
                            y_full,
                            d: 1,
                        }),
                    };
                }
                continue;
            }
            kept_eq_ids.push(eid);
            red_eq_rows.push((rdict, rrhs));
        }

        SubstPlan {
            n_red: kept_reps.len(),
            orig_to_red,
            rep_sign,
            rep_shift,
            tree_edges,
            fixed_roots,
            kept_eq_ids,
            red_eq_rows,
            trivial_unsat_farkas: None,
        }
    }

    fn reduce_linear_expr(&self, lhs: &[(usize, i64)], rhs: i64) -> (BTreeMap<usize, i64>, i64) {
        let mut rdict = BTreeMap::new();
        let mut rrhs = rhs;
        for &(v, c) in lhs {
            let s = self.plan.rep_sign[v];
            let t = self.plan.rep_shift[v];
            rrhs -= c * t;
            if s != 0 {
                let ri = self.plan.orig_to_red[v] as usize;
                let nv = rdict.get(&ri).copied().unwrap_or(0) + c * (s as i64);
                if nv == 0 {
                    rdict.remove(&ri);
                } else {
                    rdict.insert(ri, nv);
                }
            }
        }
        (rdict, rrhs)
    }

    pub fn add_ineq_from_orig(&mut self, ineq_id: usize, mut eager: bool) -> Option<IntegerFarkas> {
        if self.active_ineq_set.contains(&ineq_id) {
            return None;
        }
        let (ref lhs, rhs) = self.ineq_rows[ineq_id];
        let (rdict, rrhs) = self.reduce_linear_expr(lhs, rhs);
        if rdict.is_empty() {
            if rrhs < 0 {
                let mut ineq_seed = BTreeMap::new();
                ineq_seed.insert(ineq_id, 1);
                let (u_full, y_full) = Self::pullback_duals_i128(
                    self.n_orig,
                    &self.eq_rows,
                    &self.ineq_rows,
                    &self.plan.tree_edges,
                    &self.plan.fixed_roots,
                    &BTreeMap::new(),
                    &ineq_seed,
                    None,
                )?;
                return Some(IntegerFarkas {
                    u_full,
                    y_full,
                    d: 1,
                });
            }
            return None;
        }
        if rdict.len() == 1 {
            eager = true;
        }
        if eager {
            self.activate_reduced_ineq(rdict, rrhs, ineq_id);
        } else {
            self.lazy_ineq_pool.push((ineq_id, rdict, rrhs));
        }
        None
    }

    fn activate_reduced_ineq(
        &mut self,
        rdict: BTreeMap<usize, i64>,
        rrhs: i64,
        orig_ineq_id: usize,
    ) {
        if !self.active_ineq_set.insert(orig_ineq_id) {
            return;
        }
        self.active_ineqs.push((rdict.clone(), rrhs, orig_ineq_id));
        if self.built {
            self.append_slack_row(&rdict, rrhs);
        }
    }

    fn append_slack_row(&mut self, rdict: &BTreeMap<usize, i64>, rrhs: i64) {
        let r_idx = self.m_total;
        let s_var = self.n_vars_full;
        self.m_total += 1;
        self.n_vars_full += 1;

        for (&ri, &c) in rdict {
            self.col_dicts[ri].insert(r_idx, c as f64);
            self.col_dicts_exact[ri].insert(r_idx, c);
        }
        let mut s_flt = BTreeMap::new();
        s_flt.insert(r_idx, 1.0);
        let mut s_ex = BTreeMap::new();
        s_ex.insert(r_idx, 1);
        self.col_dicts.push(s_flt);
        self.col_dicts_exact.push(s_ex);
        self.rhs_vec.push(rrhs as f64);
        self.basis.push(s_var);
        self.is_basic.push(true);
        self.nb_state.push(0);
        self.c_full.push(0.0);
        self.red_cost.push(0.0);
        self.pi.push(0.0);

        let mut val = rrhs as f64;
        if self.lu.is_some() && self.x_b.len() == r_idx {
            let x_cur = self.current_red_primal();
            for (&ri, &c) in rdict {
                val -= (c as f64) * x_cur[ri];
            }
        }
        self.x_b.push(val);
        self.lu = None;
    }

    fn current_red_primal(&self) -> Vec<f64> {
        let mut x = vec![0.0f64; self.n_red];
        for j in 0..self.n_red {
            if !self.is_basic[j] && self.nb_state[j] == 1 {
                x[j] = 1.0;
            }
        }
        for (r, &bvar) in self.basis.iter().enumerate() {
            if bvar < self.n_red {
                x[bvar] = self.x_b[r];
            }
        }
        x
    }

    fn build_initial_basis(&mut self) -> Result<(), Option<IntegerFarkas>> {
        let n_red = self.n_red;
        let m_raw = self.plan.red_eq_rows.len();
        if m_raw == 0 {
            self.kept_eq_active_ids.clear();
            self.chosen_red_eqs.clear();
            self.m_eq = 0;
            self.init_tableau_from_basis(&[]);
            return Ok(());
        }

        let mut rows_work: Vec<BTreeMap<usize, f64>> = Vec::with_capacity(m_raw);
        let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n_red];
        for (r, (rdict, _)) in self.plan.red_eq_rows.iter().enumerate() {
            let mut d = BTreeMap::new();
            for (&c, &v) in rdict {
                d.insert(c, v as f64);
                col_rows[c].insert(r);
            }
            rows_work.push(d);
        }

        let mut active_rows = vec![true; m_raw];
        let mut active_cols = vec![true; n_red];
        let mut row_singletons: VecDeque<usize> =
            (0..m_raw).filter(|&r| rows_work[r].len() == 1).collect();
        let mut col_singletons: VecDeque<usize> =
            (0..n_red).filter(|&c| col_rows[c].len() == 1).collect();

        let mut chosen_rows = Vec::new();
        let mut chosen_cols = Vec::new();
        let mut dependent_rows = Vec::new();

        loop {
            for r in 0..m_raw {
                if active_rows[r] && rows_work[r].is_empty() {
                    active_rows[r] = false;
                    dependent_rows.push(r);
                }
            }
            if !active_rows.iter().any(|&a| a) {
                break;
            }

            let mut pr: Option<usize> = None;
            let mut pc: Option<usize> = None;
            while let Some(rc) = row_singletons.pop_front() {
                if active_rows[rc] && rows_work[rc].len() == 1 {
                    let (&cc, &val) = rows_work[rc].iter().next().unwrap();
                    if active_cols[cc] && val.abs() > 1e-10 {
                        pr = Some(rc);
                        pc = Some(cc);
                        break;
                    }
                }
            }
            if pr.is_none() {
                while let Some(cc) = col_singletons.pop_front() {
                    if active_cols[cc] && col_rows[cc].len() == 1 {
                        let &rc = col_rows[cc].iter().next().unwrap();
                        if active_rows[rc]
                            && rows_work[rc].get(&cc).is_some_and(|v| v.abs() > 1e-10)
                        {
                            pr = Some(rc);
                            pc = Some(cc);
                            break;
                        }
                    }
                }
            }
            if pr.is_none() {
                let mut best_score = usize::MAX;
                let mut best_abs = 0.0f64;
                let mut rem: Vec<usize> = (0..m_raw).filter(|&r| active_rows[r]).collect();
                rem.sort_by_key(|&r| (rows_work[r].len(), r));
                rem.truncate(48);
                for r in rem {
                    if rows_work[r].is_empty() {
                        continue;
                    }
                    let rlen_m1 = rows_work[r].len() - 1;
                    for (&c, &val) in &rows_work[r] {
                        let aval = val.abs();
                        if aval < 1e-10 {
                            continue;
                        }
                        let score = rlen_m1 * col_rows[c].len().saturating_sub(1);
                        if score < best_score || (score == best_score && aval > best_abs) {
                            best_score = score;
                            best_abs = aval;
                            pr = Some(r);
                            pc = Some(c);
                            if score == 0 {
                                break;
                            }
                        }
                    }
                    if best_score == 0 {
                        break;
                    }
                }
            }

            let (Some(pr), Some(pc)) = (pr, pc) else {
                for r in 0..m_raw {
                    if active_rows[r] {
                        dependent_rows.push(r);
                        active_rows[r] = false;
                    }
                }
                break;
            };

            let piv_val = rows_work[pr][&pc];
            chosen_rows.push(pr);
            chosen_cols.push(pc);
            active_rows[pr] = false;
            active_cols[pc] = false;

            let piv_terms: Vec<(usize, f64)> =
                rows_work[pr].iter().map(|(&c, &v)| (c, v)).collect();
            for &(c, _) in &piv_terms {
                if c != pc {
                    col_rows[c].remove(&pr);
                    if col_rows[c].len() == 1 && active_cols[c] {
                        col_singletons.push_back(c);
                    }
                }
            }

            let elim_rows: Vec<usize> = col_rows[pc].iter().copied().collect();
            col_rows[pc].clear();
            for r in elim_rows {
                if r == pr || !active_rows[r] {
                    continue;
                }
                let entry = rows_work[r].remove(&pc).unwrap_or(0.0);
                if entry.abs() <= EPS_ZERO {
                    continue;
                }
                let mult = entry / piv_val;
                for &(c, pv) in &piv_terms {
                    if c == pc {
                        continue;
                    }
                    let nv = *rows_work[r].get(&c).unwrap_or(&0.0) - mult * pv;
                    if nv.abs() <= EPS_ZERO {
                        if rows_work[r].remove(&c).is_some() {
                            col_rows[c].remove(&r);
                            if col_rows[c].len() == 1 && active_cols[c] {
                                col_singletons.push_back(c);
                            }
                        }
                    } else {
                        if !rows_work[r].contains_key(&c) {
                            col_rows[c].insert(r);
                        }
                        rows_work[r].insert(c, nv);
                    }
                }
                if rows_work[r].len() == 1 {
                    row_singletons.push_back(r);
                }
            }
        }

        if !dependent_rows.is_empty() {
            let mut k_eq = chosen_rows.len();
            let mut b_eq_cols: Vec<BTreeMap<usize, BigRat>> = vec![BTreeMap::new(); k_eq];
            for (b_c, &col_var) in chosen_cols.iter().enumerate() {
                for (b_r, &orig_r) in chosen_rows.iter().enumerate() {
                    let val = self.plan.red_eq_rows[orig_r]
                        .0
                        .get(&col_var)
                        .copied()
                        .unwrap_or(0);
                    if val != 0 {
                        b_eq_cols[b_c].insert(b_r, BigRat::from_i64(val));
                    }
                }
            }

            for dep_r in dependent_rows {
                let (ref dep_dict, dep_rhs) = self.plan.red_eq_rows[dep_r];
                let rhs_vec: Vec<BigRat> = chosen_cols
                    .iter()
                    .map(|cv| BigRat::from_i64(dep_dict.get(cv).copied().unwrap_or(0)))
                    .collect();
                let Some(u_sol) = solve_exact_rat_transpose(k_eq, &b_eq_cols, &rhs_vec) else {
                    continue;
                };
                let mut comb_col: BTreeMap<usize, BigRat> = BTreeMap::new();
                let mut comb_rhs = BigRat::zero();
                for (b_r, &orig_r) in chosen_rows.iter().enumerate() {
                    let ui = &u_sol[b_r];
                    if !ui.is_zero() {
                        let (ref rd, rr) = self.plan.red_eq_rows[orig_r];
                        comb_rhs = comb_rhs.add(&ui.mul(&BigRat::from_i64(rr)));
                        for (&v, &c) in rd {
                            let cur = comb_col.get(&v).cloned().unwrap_or_else(BigRat::zero);
                            comb_col.insert(v, cur.add(&ui.mul(&BigRat::from_i64(c))));
                        }
                    }
                }
                let mut all_keys: BTreeSet<usize> = comb_col.keys().copied().collect();
                all_keys.extend(dep_dict.keys().copied());
                let mut matches_all = true;
                for &v in &all_keys {
                    let cv = comb_col.get(&v).cloned().unwrap_or_else(BigRat::zero);
                    let dv = BigRat::from_i64(dep_dict.get(&v).copied().unwrap_or(0));
                    if cv != dv {
                        matches_all = false;
                        break;
                    }
                }
                if matches_all {
                    let diff = BigRat::from_i64(dep_rhs).sub(&comb_rhs);
                    if !diff.is_zero() {
                        let sign_pos = !diff.is_pos(); // diff < 0 -> +1, diff > 0 -> -1
                        let mut rat_seed: BTreeMap<usize, BigRat> = BTreeMap::new();
                        let s_rat = if sign_pos {
                            BigRat::one()
                        } else {
                            BigRat::from_i64(-1)
                        };
                        rat_seed.insert(self.plan.kept_eq_ids[dep_r], s_rat.clone());
                        for (b_r, &orig_r) in chosen_rows.iter().enumerate() {
                            if !u_sol[b_r].is_zero() {
                                let eid = self.plan.kept_eq_ids[orig_r];
                                let prev = rat_seed.get(&eid).cloned().unwrap_or_else(BigRat::zero);
                                rat_seed.insert(eid, prev.sub(&s_rat.mul(&u_sol[b_r])));
                            }
                        }
                        if let Some(f) = self.quantize_and_pullback(&rat_seed, &BTreeMap::new(), None, None) {
                            return Err(Some(f));
                        }
                        return Err(None);
                    }
                } else {
                    let chosen_set: HashSet<usize> = chosen_cols.iter().copied().collect();
                    let mut extra_col = None;
                    for &v in &all_keys {
                        if !chosen_set.contains(&v) {
                            let cv = comb_col.get(&v).cloned().unwrap_or_else(BigRat::zero);
                            let dv = BigRat::from_i64(dep_dict.get(&v).copied().unwrap_or(0));
                            if cv != dv {
                                extra_col = Some(v);
                                break;
                            }
                        }
                    }
                    if let Some(ec) = extra_col {
                        chosen_rows.push(dep_r);
                        chosen_cols.push(ec);
                        k_eq += 1;
                        b_eq_cols = vec![BTreeMap::new(); k_eq];
                        for (bc, &cv) in chosen_cols.iter().enumerate() {
                            for (br, &orow) in chosen_rows.iter().enumerate() {
                                let val = self.plan.red_eq_rows[orow].0.get(&cv).copied().unwrap_or(0);
                                if val != 0 {
                                    b_eq_cols[bc].insert(br, BigRat::from_i64(val));
                                }
                            }
                        }
                    }
                }
            }
        }

        self.kept_eq_active_ids = chosen_rows
            .iter()
            .map(|&r| self.plan.kept_eq_ids[r])
            .collect();
        self.chosen_red_eqs = chosen_rows
            .iter()
            .map(|&r| self.plan.red_eq_rows[r].clone())
            .collect();
        self.m_eq = chosen_rows.len();
        self.init_tableau_from_basis(&chosen_cols);
        Ok(())
    }

    fn init_tableau_from_basis(&mut self, eq_basis_cols: &[usize]) {
        let n_red = self.n_red;
        let m_eq = self.m_eq;
        let r_ineq = self.active_ineqs.len();
        self.m_total = m_eq + r_ineq;
        self.n_vars_full = n_red + r_ineq;
        self.base_eq_basis_cols = eq_basis_cols.to_vec();

        self.col_dicts = vec![BTreeMap::new(); self.n_vars_full];
        self.col_dicts_exact = vec![BTreeMap::new(); self.n_vars_full];
        self.rhs_vec = vec![0.0; self.m_total];

        for (r, (rdict, rrhs)) in self.chosen_red_eqs.iter().enumerate() {
            self.rhs_vec[r] = *rrhs as f64;
            for (&ri, &c) in rdict {
                self.col_dicts[ri].insert(r, c as f64);
                self.col_dicts_exact[ri].insert(r, c);
            }
        }
        for (k, (rdict, rrhs, _)) in self.active_ineqs.iter().enumerate() {
            let r = m_eq + k;
            let s_var = n_red + k;
            self.rhs_vec[r] = *rrhs as f64;
            for (&ri, &c) in rdict {
                self.col_dicts[ri].insert(r, c as f64);
                self.col_dicts_exact[ri].insert(r, c);
            }
            self.col_dicts[s_var].insert(r, 1.0);
            self.col_dicts_exact[s_var].insert(r, 1);
        }

        self.basis = Vec::with_capacity(self.m_total);
        self.basis.extend_from_slice(eq_basis_cols);
        for k in 0..r_ineq {
            self.basis.push(n_red + k);
        }
        self.is_basic = vec![false; self.n_vars_full];
        for &bvar in &self.basis {
            self.is_basic[bvar] = true;
        }
        self.nb_state = vec![0; self.n_vars_full];
        self.c_full = vec![0.0; self.n_vars_full];
        self.pi = vec![0.0; self.m_total];
        self.red_cost = vec![0.0; self.n_vars_full];
        self.x_b = vec![0.0; self.m_total];
        self.lu = None;
        self.built = true;
    }

    fn reset_to_all_slacks_basis(&mut self) {
        let n_red = self.n_red;
        let r_ineq = self.active_ineqs.len();
        self.basis.clear();
        self.basis.extend_from_slice(&self.base_eq_basis_cols);
        for k in 0..r_ineq {
            self.basis.push(n_red + k);
        }
        self.is_basic.fill(false);
        for &bvar in &self.basis {
            self.is_basic[bvar] = true;
        }
        self.nb_state.fill(0);
        self.lu = None;
    }

    fn refactorize(&mut self) -> bool {
        let mut lu = SparseMarkowitzLU::new(self.m_total);
        let b_cols: Vec<BTreeMap<usize, f64>> =
            self.basis.iter().map(|&bv| self.col_dicts[bv].clone()).collect();
        if !lu.factorize(&b_cols) {
            return false;
        }
        self.lu = Some(lu);
        self.recompute_x_b();
        true
    }

    fn recompute_x_b(&mut self) {
        let lu = self.lu.as_ref().unwrap();
        let mut rhs = self.rhs_vec.clone();
        for j in 0..self.n_red {
            if !self.is_basic[j] && self.nb_state[j] == 1 {
                for (&r, &v) in &self.col_dicts[j] {
                    rhs[r] -= v;
                }
            }
        }
        self.x_b = lu.ftran(&rhs);
    }

    fn recompute_dual(&mut self, c_full: &[f64]) -> bool {
        let lu = self.lu.as_ref().unwrap();
        let c_b: Vec<f64> = self.basis.iter().map(|&bv| c_full[bv]).collect();
        self.pi = lu.btran(&c_b);
        for j in 0..self.n_vars_full {
            if self.is_basic[j] {
                self.red_cost[j] = 0.0;
                continue;
            }
            let mut dot = 0.0f64;
            for (&r, &v) in &self.col_dicts[j] {
                dot += self.pi[r] * v;
            }
            let dj = c_full[j] - dot;
            self.red_cost[j] = dj;
            if j >= self.n_red {
                if self.nb_state[j] != 0 || dj < -1e-6 {
                    return false;
                }
            } else if dj >= 0.0 {
                self.nb_state[j] = 0;
            } else {
                self.nb_state[j] = 1;
            }
        }
        true
    }

    fn store_x_orig(&mut self, x_red: &[f64], ledger: &mut BitLedger) {
        let n = self.n_orig;
        let mut x_orig = vec![0.0f64; n];
        for i in 0..n {
            let s = self.plan.rep_sign[i];
            let v = if s == 0 {
                self.plan.rep_shift[i] as f64
            } else {
                (self.plan.rep_shift[i] as f64)
                    + (s as f64) * x_red[self.plan.orig_to_red[i] as usize]
            };
            ledger.record_float(v);
            x_orig[i] = v;
        }
        self.last_x_orig = Some(x_orig);
    }

    /// Quantize exact `BigRat` reduced duals using exact LCM (if small) or dyadic `D = 2^k`
    /// and pull back in checked `i128` (`d` = common denominator).
    fn quantize_and_pullback(
        &self,
        u_rat: &BTreeMap<usize, BigRat>,
        y_rat: &BTreeMap<usize, BigRat>,
        a_terms: Option<&[(usize, i64)]>,
        u_int_target: Option<i64>,
    ) -> Option<IntegerFarkas> {
        // Stage 2a: try exact LCM if all denominators fit cleanly within 48 bits
        let mut exact_lcm: u128 = 1;
        let mut lcm_ok = true;
        for r in u_rat.values().chain(y_rat.values()) {
            if r.is_zero() {
                continue;
            }
            let Some(den) = r.den.to_u128() else {
                lcm_ok = false;
                break;
            };
            let g = gcd_u128(exact_lcm, den);
            let Some(next) = (exact_lcm / g).checked_mul(den) else {
                lcm_ok = false;
                break;
            };
            if next > (1u128 << 48) {
                lcm_ok = false;
                break;
            }
            exact_lcm = next;
        }

        let try_scale = |d_u128: u128, dyadic_k: Option<u32>| -> Option<IntegerFarkas> {
            let d = d_u128 as i128;
            let mut u_seed = BTreeMap::new();
            let mut y_seed = BTreeMap::new();
            for (&eid, val) in u_rat {
                let q = match dyadic_k {
                    Some(k) => val.round_scaled_pow2(k)?,
                    None => {
                        let den = val.den.to_u128()? as i128;
                        let num = val.num.to_i128()?;
                        num.checked_mul(d / den)?
                    }
                };
                if q != 0 {
                    u_seed.insert(eid, q);
                }
            }
            for (&iid, val) in y_rat {
                let q = match dyadic_k {
                    Some(k) => val.round_scaled_pow2(k)?.max(0),
                    None => {
                        let den = val.den.to_u128()? as i128;
                        let num = val.num.to_i128()?;
                        num.checked_mul(d / den)?.max(0)
                    }
                };
                if q > 0 {
                    y_seed.insert(iid, q);
                }
            }
            let grad_off: Option<Vec<(usize, i128)>> = if let Some(at) = a_terms {
                let mut v = Vec::with_capacity(at.len());
                for &(var, c) in at {
                    v.push((var, d.checked_mul(-(c as i128))?));
                }
                Some(v)
            } else {
                None
            };
            let (u_full, y_full) = Self::pullback_duals_i128(
                self.n_orig,
                &self.eq_rows,
                &self.ineq_rows,
                &self.plan.tree_edges,
                &self.plan.fixed_roots,
                &u_seed,
                &y_seed,
                grad_off.as_deref(),
            )?;
            let cand = IntegerFarkas { u_full, y_full, d };
            let valid = match (a_terms, u_int_target) {
                (Some(at), Some(ut)) => self.verify_farkas_bound_i128(at, ut, &cand),
                _ => self.verify_farkas_delta_i128(&cand),
            };
            if valid {
                Some(cand)
            } else {
                None
            }
        };

        if lcm_ok {
            if let Some(f) = try_scale(exact_lcm, None) {
                return Some(f);
            }
        }
        for k in [12u32, 16, 20, 24, 30, 36, 42, 48] {
            if let Some(f) = try_scale(1u128 << k, Some(k)) {
                return Some(f);
            }
        }
        None
    }

    fn extract_infeasible_farkas(
        &self,
        leave_r: usize,
        leave_dir: i8,
        rho_flt: &[f64],
    ) -> Option<IntegerFarkas> {
        let m_eq = self.m_eq;
        let dir = leave_dir as f64;

        // Stage 1: Fast dyadic float quantization D = 2^k
        for k in [0u32, 4, 8, 12, 16, 20, 24, 30] {
            let scale = (1u64 << k) as f64;
            let mut u_seed = BTreeMap::new();
            let mut y_seed = BTreeMap::new();
            let mut ok = true;
            for r in 0..m_eq {
                let val = dir * rho_flt[r];
                if val.abs() > 1e-10 {
                    let q_f = (val * scale).round();
                    if !q_f.is_finite() || q_f.abs() > (i64::MAX as f64) {
                        ok = false;
                        break;
                    }
                    let q = q_f as i128;
                    if q != 0 {
                        u_seed.insert(self.kept_eq_active_ids[r], q);
                    }
                }
            }
            if !ok {
                continue;
            }
            for (idx_a, &(_, _, orig_iid)) in self.active_ineqs.iter().enumerate() {
                let val = dir * rho_flt[m_eq + idx_a];
                if val > 1e-10 {
                    let q_f = (val * scale).round();
                    if !q_f.is_finite() || q_f.abs() > (i64::MAX as f64) {
                        ok = false;
                        break;
                    }
                    let q = (q_f as i128).max(0);
                    if q > 0 {
                        y_seed.insert(orig_iid, q);
                    }
                }
            }
            if !ok {
                continue;
            }
            if let Some((u_full, y_full)) = Self::pullback_duals_i128(
                self.n_orig,
                &self.eq_rows,
                &self.ineq_rows,
                &self.plan.tree_edges,
                &self.plan.fixed_roots,
                &u_seed,
                &y_seed,
                None,
            ) {
                let cand = IntegerFarkas {
                    u_full,
                    y_full,
                    d: 1i128 << k,
                };
                if self.verify_farkas_delta_i128(&cand) {
                    return Some(cand);
                }
            }
        }

        // Stage 2: Exact BigRat basis solve B^T rho_exact = e_{leave_r}
        let m_tot = self.m_total;
        let b_cols_exact: Vec<BTreeMap<usize, BigRat>> = self
            .basis
            .iter()
            .map(|&bv| {
                self.col_dicts_exact[bv]
                    .iter()
                    .map(|(&r, &c)| (r, BigRat::from_i64(c)))
                    .collect()
            })
            .collect();
        let rhs_e: Vec<BigRat> = (0..m_tot)
            .map(|r| {
                if r == leave_r {
                    BigRat::one()
                } else {
                    BigRat::zero()
                }
            })
            .collect();
        let rho_exact = solve_exact_rat_transpose(m_tot, &b_cols_exact, &rhs_e)?;
        let mut u_rat = BTreeMap::new();
        let mut y_rat = BTreeMap::new();
        for r in 0..m_eq {
            let val = if leave_dir >= 0 {
                rho_exact[r].clone()
            } else {
                rho_exact[r].neg()
            };
            if !val.is_zero() {
                u_rat.insert(self.kept_eq_active_ids[r], val);
            }
        }
        for (idx_a, &(_, _, orig_iid)) in self.active_ineqs.iter().enumerate() {
            let val = if leave_dir >= 0 {
                rho_exact[m_eq + idx_a].clone()
            } else {
                rho_exact[m_eq + idx_a].neg()
            };
            if val.is_pos() {
                y_rat.insert(orig_iid, val);
            }
        }
        self.quantize_and_pullback(&u_rat, &y_rat, None, None)
    }

    fn extract_upper_bound_farkas(
        &self,
        a_orig: &BTreeMap<usize, i64>,
        u_int_target: i64,
    ) -> Option<IntegerFarkas> {
        let m_eq = self.m_eq;
        let a_terms: Vec<(usize, i64)> = a_orig.iter().map(|(&v, &c)| (v, c)).collect();

        // Stage 1: Fast dyadic float quantization from -pi
        for k in [0u32, 4, 8, 12, 16, 20, 24, 30] {
            let d = 1i128 << k;
            let scale = (1u64 << k) as f64;
            let mut u_seed = BTreeMap::new();
            let mut y_seed = BTreeMap::new();
            let mut ok = true;
            for r in 0..m_eq {
                let val = -self.pi[r];
                if val.abs() > 1e-10 {
                    let q_f = (val * scale).round();
                    if !q_f.is_finite() || q_f.abs() > (i64::MAX as f64) {
                        ok = false;
                        break;
                    }
                    let q = q_f as i128;
                    if q != 0 {
                        u_seed.insert(self.kept_eq_active_ids[r], q);
                    }
                }
            }
            if !ok {
                continue;
            }
            for (idx_a, &(_, _, orig_iid)) in self.active_ineqs.iter().enumerate() {
                let val = -self.pi[m_eq + idx_a];
                if val > 1e-10 {
                    let q_f = (val * scale).round();
                    if !q_f.is_finite() || q_f.abs() > (i64::MAX as f64) {
                        ok = false;
                        break;
                    }
                    let q = (q_f as i128).max(0);
                    if q > 0 {
                        y_seed.insert(orig_iid, q);
                    }
                }
            }
            if !ok {
                continue;
            }
            let grad_off: Vec<(usize, i128)> = a_terms
                .iter()
                .map(|&(v, c)| (v, d * (-(c as i128))))
                .collect();
            if let Some((u_full, y_full)) = Self::pullback_duals_i128(
                self.n_orig,
                &self.eq_rows,
                &self.ineq_rows,
                &self.plan.tree_edges,
                &self.plan.fixed_roots,
                &u_seed,
                &y_seed,
                Some(&grad_off),
            ) {
                let cand = IntegerFarkas { u_full, y_full, d };
                if self.verify_farkas_bound_i128(&a_terms, u_int_target, &cand) {
                    return Some(cand);
                }
            }
        }

        // Stage 2: Exact BigRat basis solve B^T pi_exact = c_B
        let m_tot = self.m_total;
        let mut c_red_exact: BTreeMap<usize, i64> = BTreeMap::new();
        for &(v, coeff) in &a_terms {
            let s = self.plan.rep_sign[v];
            if s != 0 {
                let ri = self.plan.orig_to_red[v] as usize;
                *c_red_exact.entry(ri).or_insert(0) -= coeff * (s as i64);
            }
        }
        let b_cols_exact: Vec<BTreeMap<usize, BigRat>> = self
            .basis
            .iter()
            .map(|&bv| {
                self.col_dicts_exact[bv]
                    .iter()
                    .map(|(&r, &c)| (r, BigRat::from_i64(c)))
                    .collect()
            })
            .collect();
        let c_b_exact: Vec<BigRat> = self
            .basis
            .iter()
            .map(|&bv| {
                if bv < self.n_red {
                    BigRat::from_i64(c_red_exact.get(&bv).copied().unwrap_or(0))
                } else {
                    BigRat::zero()
                }
            })
            .collect();
        let pi_exact = solve_exact_rat_transpose(m_tot, &b_cols_exact, &c_b_exact)?;
        let mut u_rat = BTreeMap::new();
        let mut y_rat = BTreeMap::new();
        for r in 0..m_eq {
            let val = pi_exact[r].neg();
            if !val.is_zero() {
                u_rat.insert(self.kept_eq_active_ids[r], val);
            }
        }
        for (idx_a, &(_, _, orig_iid)) in self.active_ineqs.iter().enumerate() {
            let val = pi_exact[m_eq + idx_a].neg();
            if val.is_pos() {
                y_rat.insert(orig_iid, val);
            }
        }
        self.quantize_and_pullback(&u_rat, &y_rat, Some(&a_terms), Some(u_int_target))
    }

    pub fn solve_dual_simplex(
        &mut self,
        c_orig: Option<&BTreeMap<usize, i64>>,
        max_pivots: usize,
        ledger: &mut BitLedger,
    ) -> (LpStatus, f64, Option<IntegerFarkas>) {
        if self.trivial_unsat {
            return (
                LpStatus::Infeasible,
                0.0,
                self.plan.trivial_unsat_farkas.clone(),
            );
        }
        if !self.built {
            if let Err(f_opt) = self.build_initial_basis() {
                self.last_lp_feasible = false;
                if f_opt.is_some() {
                    return (LpStatus::Infeasible, 0.0, f_opt);
                }
                return (LpStatus::Limit, 0.0, None);
            }
        }

        let n_red = self.n_red;
        let mut c_full = vec![0.0f64; self.n_vars_full];
        let mut c_true = vec![0.0f64; n_red];
        let mut const_obj = 0.0f64;

        if let Some(c_map) = c_orig {
            for (&v, &coeff) in c_map {
                const_obj += (coeff as f64) * (self.plan.rep_shift[v] as f64);
                let s = self.plan.rep_sign[v];
                if s != 0 {
                    let ri = self.plan.orig_to_red[v] as usize;
                    let term = (coeff * (s as i64)) as f64;
                    c_true[ri] += term;
                    c_full[ri] += term;
                }
            }
            for j in 0..n_red {
                c_full[j] += 1e-7 * ((((7 * j + 3) % 31) as f64) - 15.0);
            }
        } else {
            for j in 0..n_red {
                c_full[j] = 1.0 + 1e-4 * (((7 * j + 3) % 31) as f64);
            }
        }
        self.c_full = c_full.clone();

        if self.m_total == 0 {
            let mut x_red = vec![0.0f64; n_red];
            let mut obj = const_obj;
            for j in 0..n_red {
                if c_full[j] >= 0.0 {
                    x_red[j] = 0.0;
                    self.nb_state[j] = 0;
                } else {
                    x_red[j] = 1.0;
                    self.nb_state[j] = 1;
                    obj += c_true[j];
                }
            }
            self.store_x_orig(&x_red, ledger);
            self.last_lp_feasible = true;
            return (LpStatus::Optimal, obj, None);
        }

        if self.lu.is_none() && !self.refactorize() {
            self.reset_to_all_slacks_basis();
            if !self.refactorize() {
                return (LpStatus::Limit, 0.0, None);
            }
        }
        if !self.recompute_dual(&c_full) {
            self.reset_to_all_slacks_basis();
            if !self.refactorize() {
                return (LpStatus::Limit, 0.0, None);
            }
            self.recompute_dual(&c_full);
        }
        self.recompute_x_b();

        let mut row_nb_cols: Vec<Vec<(usize, f64)>> = vec![Vec::new(); self.m_total];
        for j in 0..self.n_vars_full {
            for (&r, &v) in &self.col_dicts[j] {
                row_nb_cols[r].push((j, v));
            }
        }

        let mut piv_count = 0usize;
        let mut degen_streak = 0usize;
        let mut refac_needed = false;

        while piv_count < max_pivots {
            if refac_needed
                || self
                    .lu
                    .as_ref()
                    .is_some_and(|lu| lu.etas.len() >= REFACTOR_FREQ)
            {
                if !self.refactorize() {
                    self.reset_to_all_slacks_basis();
                    if !self.refactorize() {
                        return (LpStatus::Limit, 0.0, None);
                    }
                    self.recompute_dual(&c_full);
                    self.recompute_x_b();
                }
                refac_needed = false;
            }

            let use_bland = degen_streak >= 16;
            let mut leave_r: Option<usize> = None;
            let mut leave_dir: i8 = 0;
            let mut best_viol = EPS_PRIMAL;
            for r in 0..self.m_total {
                let bvar = self.basis[r];
                let val = self.x_b[r];
                if val < -EPS_PRIMAL {
                    let viol = -val;
                    if use_bland {
                        leave_r = Some(r);
                        leave_dir = 1;
                        best_viol = viol;
                        break;
                    }
                    if viol > best_viol {
                        best_viol = viol;
                        leave_r = Some(r);
                        leave_dir = 1;
                    }
                } else if bvar < n_red && val > 1.0 + EPS_PRIMAL {
                    let viol = val - 1.0;
                    if use_bland {
                        leave_r = Some(r);
                        leave_dir = -1;
                        best_viol = viol;
                        break;
                    }
                    if viol > best_viol {
                        best_viol = viol;
                        leave_r = Some(r);
                        leave_dir = -1;
                    }
                }
            }

            let Some(leave_r) = leave_r else {
                let x_red = self.current_red_primal();
                let mut obj = const_obj;
                for j in 0..n_red {
                    obj += c_true[j] * x_red[j];
                }
                self.store_x_orig(&x_red, ledger);
                self.last_lp_feasible = true;
                return (LpStatus::Optimal, obj, None);
            };

            let mut rhs_e = vec![0.0f64; self.m_total];
            rhs_e[leave_r] = 1.0;
            let rho = self.lu.as_ref().unwrap().btran(&rhs_e);
            ledger.ldlt_ops += (self.m_total as u64).max(1);

            let mut alphas: BTreeMap<usize, f64> = BTreeMap::new();
            for r in 0..self.m_total {
                let rr = rho[r];
                if rr.abs() > 1e-13 {
                    for &(j, v) in &row_nb_cols[r] {
                        if !self.is_basic[j] {
                            *alphas.entry(j).or_insert(0.0) += rr * v;
                        }
                    }
                }
            }

            // (ratio, abs_at, j, atilde)
            let mut cands: Vec<(f64, f64, usize, f64)> = Vec::new();
            for (&j, &dot) in &alphas {
                if dot.abs() <= EPS_PIV {
                    continue;
                }
                let atilde = if leave_dir == 1 { dot } else { -dot };
                let st = self.nb_state[j];
                if st == 0 {
                    if atilde < -EPS_PIV {
                        let dj = self.red_cost[j];
                        let ratio = if dj > 0.0 { dj } else { 0.0 } / (-atilde);
                        cands.push((ratio, -atilde, j, atilde));
                    }
                } else if atilde > EPS_PIV {
                    let dj = self.red_cost[j];
                    let ratio = if dj < 0.0 { -dj } else { 0.0 } / atilde;
                    cands.push((ratio, atilde, j, atilde));
                }
            }

            if cands.is_empty() {
                if let Some(farkas) = self.extract_infeasible_farkas(leave_r, leave_dir, &rho) {
                    self.last_lp_feasible = false;
                    return (LpStatus::Infeasible, 0.0, Some(farkas));
                }
                if !self.lu.as_ref().unwrap().etas.is_empty() {
                    refac_needed = true;
                    continue;
                }
                return (LpStatus::Limit, 0.0, None);
            }

            let enter_q: usize;
            let t_step: f64;
            let mut flipped: Vec<(usize, f64)> = Vec::new();
            if use_bland {
                cands.sort_by(|a, b| {
                    a.0.partial_cmp(&b.0)
                        .unwrap_or(Ordering::Equal)
                        .then_with(|| a.2.cmp(&b.2))
                });
                enter_q = cands[0].2;
                t_step = cands[0].0;
            } else {
                cands.sort_by(|a, b| {
                    a.0.partial_cmp(&b.0)
                        .unwrap_or(Ordering::Equal)
                        .then_with(|| b.1.partial_cmp(&a.1).unwrap_or(Ordering::Equal))
                        .then_with(|| a.2.cmp(&b.2))
                });
                let mut rem_viol = best_viol;
                let mut enter_idx = cands.len() - 1;
                for (idx_c, &(_ratio_c, abs_at, jc, _at)) in cands.iter().enumerate() {
                    if idx_c == cands.len() - 1 {
                        enter_idx = idx_c;
                        break;
                    }
                    if jc < n_red && abs_at < rem_viol - 1e-5 && flipped.len() < 16 {
                        rem_viol -= abs_at;
                        flipped.push((jc, if self.nb_state[jc] == 0 { 1.0 } else { -1.0 }));
                    } else {
                        enter_idx = idx_c;
                        break;
                    }
                }
                enter_q = cands[enter_idx].2;
                t_step = cands[enter_idx].0;
            }

            if !flipped.is_empty() {
                let mut rhs_delta: BTreeMap<usize, f64> = BTreeMap::new();
                for (jf, dx) in flipped {
                    self.nb_state[jf] ^= 1;
                    for (&r, &v) in &self.col_dicts[jf] {
                        *rhs_delta.entry(r).or_insert(0.0) -= dx * v;
                    }
                }
                let dx_b = self.lu.as_ref().unwrap().ftran_map(&rhs_delta);
                for r in 0..self.m_total {
                    if dx_b[r] != 0.0 {
                        self.x_b[r] += dx_b[r];
                    }
                }
            }

            let v_col = self
                .lu
                .as_ref()
                .unwrap()
                .ftran_map(&self.col_dicts[enter_q]);
            let piv_elem = v_col[leave_r];
            if piv_elem.abs() < 1e-7 {
                if !self.refactorize() {
                    return (LpStatus::Limit, 0.0, None);
                }
                self.recompute_dual(&c_full);
                self.recompute_x_b();
                continue;
            }

            if t_step < 1e-12 {
                degen_streak += 1;
            } else {
                degen_streak = 0;
            }

            for (&j, &a_j) in &alphas {
                let atilde = if leave_dir == 1 { a_j } else { -a_j };
                self.red_cost[j] += t_step * atilde;
            }
            let leave_var = self.basis[leave_r];
            self.red_cost[leave_var] = if leave_dir == 1 { t_step } else { -t_step };
            self.red_cost[enter_q] = 0.0;

            let x_enter_old = if enter_q < n_red && self.nb_state[enter_q] == 1 {
                1.0
            } else {
                0.0
            };
            let x_leave_new = if leave_dir == 1 { 0.0 } else { 1.0 };
            let theta = (self.x_b[leave_r] - x_leave_new) / piv_elem;
            for r in 0..self.m_total {
                if r == leave_r {
                    self.x_b[r] = x_enter_old + theta;
                } else if v_col[r] != 0.0 {
                    self.x_b[r] -= theta * v_col[r];
                }
            }

            self.is_basic[leave_var] = false;
            self.is_basic[enter_q] = true;
            self.nb_state[leave_var] = if leave_dir == 1 { 0 } else { 1 };
            self.nb_state[enter_q] = 0;
            self.basis[leave_r] = enter_q;

            if !self.lu.as_mut().unwrap().append_eta(leave_r, &v_col) {
                refac_needed = true;
            }
            piv_count += 1;
        }

        (LpStatus::Limit, 0.0, None)
    }

    pub fn solve_feasibility_with_lazy_cuts(
        &mut self,
        max_lazy_rounds: usize,
        max_cuts_per_round: usize,
        ledger: &mut BitLedger,
    ) -> (bool, Option<IntegerFarkas>) {
        for _round in 0..=max_lazy_rounds {
            let (st, _obj, farkas) = self.solve_dual_simplex(None, 2000, ledger);
            if st == LpStatus::Infeasible {
                return (false, farkas);
            }
            if st != LpStatus::Optimal || self.last_x_orig.is_none() || self.lazy_ineq_pool.is_empty()
            {
                return (true, None);
            }
            let x_red = self.current_red_primal();
            let mut violated: Vec<(f64, usize, BTreeMap<usize, i64>, i64)> = Vec::new();
            let mut still_pool = Vec::new();
            for item in self.lazy_ineq_pool.drain(..) {
                let (orig_iid, ref rdict, rrhs) = item;
                let mut lhs_val = 0.0f64;
                for (&ri, &c) in rdict {
                    lhs_val += (c as f64) * x_red[ri];
                }
                let viol = lhs_val - (rrhs as f64);
                if viol > EPS_CUT {
                    violated.push((viol, orig_iid, rdict.clone(), rrhs));
                } else {
                    still_pool.push(item);
                }
            }
            if violated.is_empty() {
                self.lazy_ineq_pool = still_pool;
                return (true, None);
            }
            violated.sort_by(|a, b| {
                b.0.partial_cmp(&a.0)
                    .unwrap_or(Ordering::Equal)
                    .then_with(|| a.1.cmp(&b.1))
            });
            let split_idx = violated.len().min(max_cuts_per_round);
            for &(_, orig_iid, ref rdict, rrhs) in &violated[split_idx..] {
                still_pool.push((orig_iid, rdict.clone(), rrhs));
            }
            self.lazy_ineq_pool = still_pool;
            for (_, orig_iid, rdict, rrhs) in violated.into_iter().take(split_idx) {
                self.activate_reduced_ineq(rdict, rrhs, orig_iid);
            }
        }
        (true, None)
    }

    pub fn certify_linear_upper(
        &mut self,
        a_orig: &BTreeMap<usize, i64>,
        u_int_limit: Option<i64>,
        max_pivots: usize,
        ledger: &mut BitLedger,
    ) -> (LpStatus, f64, Option<IntegerFarkas>) {
        let neg_c: BTreeMap<usize, i64> = a_orig
            .iter()
            .filter_map(|(&v, &c)| if c != 0 { Some((v, -c)) } else { None })
            .collect();
        let (st, neg_opt, farkas) = self.solve_dual_simplex(Some(&neg_c), max_pivots, ledger);
        if st == LpStatus::Infeasible {
            return (LpStatus::Infeasible, 0.0, farkas);
        }
        if st != LpStatus::Optimal {
            return (st, 0.0, None);
        }
        let max_val = -neg_opt;
        let target_u = u_int_limit.unwrap_or_else(|| (max_val + 1e-6).floor() as i64);
        if max_val < ((target_u + 1) as f64) - 1e-5 {
            if let Some(cert) = self.extract_upper_bound_farkas(a_orig, target_u) {
                return (LpStatus::Bounded, max_val, Some(cert));
            }
        }
        (LpStatus::Optimal, max_val, None)
    }

    pub fn certify_linear_lower(
        &mut self,
        a_orig: &BTreeMap<usize, i64>,
        l_int_limit: Option<i64>,
        max_pivots: usize,
        ledger: &mut BitLedger,
    ) -> (LpStatus, f64, Option<IntegerFarkas>) {
        let neg_a: BTreeMap<usize, i64> = a_orig
            .iter()
            .filter_map(|(&v, &c)| if c != 0 { Some((v, -c)) } else { None })
            .collect();
        let (st, min_val, farkas) = self.solve_dual_simplex(Some(a_orig), max_pivots, ledger);
        if st == LpStatus::Infeasible {
            return (LpStatus::Infeasible, 0.0, farkas);
        }
        if st != LpStatus::Optimal {
            return (st, 0.0, None);
        }
        let target_l = l_int_limit.unwrap_or_else(|| (min_val - 1e-6).ceil() as i64);
        if min_val > ((target_l - 1) as f64) + 1e-5 {
            if let Some(cert) = self.extract_upper_bound_farkas(&neg_a, -target_l) {
                return (LpStatus::Bounded, min_val, Some(cert));
            }
        }
        (LpStatus::Optimal, min_val, None)
    }

    pub fn extract_lp_basis_hyperplanes(&self, max_rows: usize) -> Vec<(Vec<(usize, i64)>, i64, f64)> {
        let Some(ref x_orig) = self.last_x_orig else {
            return Vec::new();
        };
        let Some(ref lu) = self.lu else {
            return Vec::new();
        };
        if !self.built {
            return Vec::new();
        }
        let mut frac_rows: Vec<(f64, usize)> = Vec::new();
        for (r, &bvar) in self.basis.iter().enumerate() {
            if bvar < self.n_red {
                let xv = self.x_b[r];
                let f = xv - xv.floor();
                if (0.08..=0.92).contains(&f) {
                    frac_rows.push(((f - 0.5).abs(), r));
                }
            }
        }
        if frac_rows.is_empty() {
            return Vec::new();
        }
        frac_rows.sort_by(|a, b| {
            a.0.partial_cmp(&b.0)
                .unwrap_or(Ordering::Equal)
                .then_with(|| a.1.cmp(&b.1))
        });

        let mut out = Vec::new();
        let mut seen_sigs: HashSet<Vec<(usize, i64)>> = HashSet::new();
        for &(_, r) in frac_rows.iter().take(max_rows) {
            let mut rhs_e = vec![0.0f64; self.m_total];
            rhs_e[r] = 1.0;
            let rho = lu.btran(&rhs_e);
            for scale in [1.0f64, 2.0, 3.0] {
                let mut a_orig: BTreeMap<usize, i64> = BTreeMap::new();
                for er in 0..self.m_eq {
                    let mult = (scale * rho[er]).round() as i64;
                    if mult != 0 {
                        for &(v, c) in &self.eq_rows[self.kept_eq_active_ids[er]].0 {
                            *a_orig.entry(v).or_insert(0) += mult * c;
                        }
                    }
                }
                for (k, &(_, _, orig_iid)) in self.active_ineqs.iter().enumerate() {
                    let mult = (scale * rho[self.m_eq + k]).round() as i64;
                    if mult != 0 {
                        for &(v, c) in &self.ineq_rows[orig_iid].0 {
                            *a_orig.entry(v).or_insert(0) += mult * c;
                        }
                    }
                }
                a_orig.retain(|_, c| *c != 0);
                if a_orig.len() < 2 || a_orig.len() > 24 || a_orig.values().any(|&c| c.abs() > 8) {
                    continue;
                }
                let mut g = 0i64;
                for &c in a_orig.values() {
                    g = gcd_i64(g, c.abs());
                }
                if g > 1 {
                    for c in a_orig.values_mut() {
                        *c /= g;
                    }
                }
                let mut val_lp = 0.0f64;
                for (&v, &c) in &a_orig {
                    val_lp += (c as f64) * x_orig[v];
                }
                let frac_part = val_lp - val_lp.floor();
                if !(0.12..=0.88).contains(&frac_part) {
                    continue;
                }
                let b = val_lp.floor() as i64;
                let sig: Vec<(usize, i64)> = a_orig.into_iter().collect();
                if !seen_sigs.insert(sig.clone()) {
                    continue;
                }
                let tension = 1.0 / (0.2 + (frac_part - 0.5).abs() + 0.05 * (sig.len() as f64));
                out.push((sig, b, tension));
                break;
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------
// 3. Dual-Phi Cut Finder
// ---------------------------------------------------------------------------

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

pub struct DualPhiCutFinder<'a> {
    pub inst: &'a Instance,
    pub inc: &'a Incidence,
}

impl<'a> DualPhiCutFinder<'a> {
    pub fn new(inst: &'a Instance, inc: &'a Incidence) -> Self {
        Self { inst, inc }
    }

    fn eval_dual_phi(&self, u: &[f64]) -> (f64, Vec<i64>) {
        let n = self.inst.n_vars;
        let mut r = vec![0.0f64; n];
        for (c_idx, &[va, vb, vc]) in self.inst.clauses.iter().enumerate() {
            let uc = u[c_idx];
            if uc != 0.0 {
                r[va] += uc;
                r[vb] += uc;
                r[vc] += uc;
            }
        }
        let mut a = vec![0i64; n];
        let mut g_sum = 0.0f64;
        let mut sum_a = 0i64;
        let mut flip_costs: Vec<(f64, usize, i64)> = Vec::new();
        for i in 0..n {
            let ri = r[i];
            let fl = ri.floor();
            let f = ri - fl;
            let fl_i = fl as i64;
            let c_down = f / 3.0;
            let c_up = 2.0 * (1.0 - f) / 3.0;
            if c_down <= c_up {
                a[i] = fl_i;
                g_sum += c_down;
                sum_a += fl_i;
                if f > 1e-9 {
                    flip_costs.push((c_up - c_down, i, fl_i + 1));
                }
            } else {
                a[i] = fl_i + 1;
                g_sum += c_up;
                sum_a += fl_i + 1;
                flip_costs.push((c_down - c_up, i, fl_i));
            }
        }
        let mut rem = sum_a.rem_euclid(3);
        if rem == 0 && !flip_costs.is_empty() {
            flip_costs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap_or(Ordering::Equal));
            let (delta_g, idx_f, new_ai) = flip_costs[0];
            a[idx_f] = new_ai;
            g_sum += delta_g;
            sum_a = a.iter().sum();
            rem = sum_a.rem_euclid(3);
        }
        let thresh = if rem == 1 {
            2.0 / 3.0
        } else if rem == 2 {
            1.0 / 3.0
        } else {
            1e-9
        };
        let tension = if rem != 0 {
            thresh / g_sum.max(1e-6)
        } else {
            0.0
        };
        (tension, a)
    }

    pub fn run_dual_phi_cd(
        &self,
        x_lp: &[f64],
        fixed: &[Option<u8>],
        seed: u64,
        n_starts: usize,
        max_sweeps: usize,
    ) -> (f64, Vec<(Vec<(usize, i64)>, i64, f64)>) {
        let m = self.inst.clauses.len();
        let n = self.inst.n_vars;
        let active_clauses: Vec<usize> = self
            .inst
            .clauses
            .iter()
            .enumerate()
            .filter_map(|(c_idx, &[a, b, c])| {
                if fixed[a].is_none() || fixed[b].is_none() || fixed[c].is_none() {
                    Some(c_idx)
                } else {
                    None
                }
            })
            .collect();
        if active_clauses.is_empty() {
            return (0.0, Vec::new());
        }

        let mut rng = SplitMix64(seed ^ 0x517c_c1b7_2722_0a95);
        let mut best_tension = 0.0f64;
        let mut candidates: Vec<(Vec<(usize, i64)>, i64, f64)> = Vec::new();
        let _ = self.inc;

        for _st in 0..n_starts {
            let mut u = vec![0.0f64; m];
            let mut r = vec![0.0f64; n];
            let start_c = active_clauses[rng.gen_range(active_clauses.len())];
            let n_samp = active_clauses.len().min(12);
            let mut init_list = vec![start_c];
            for _ in 0..n_samp {
                init_list.push(active_clauses[rng.gen_range(active_clauses.len())]);
            }
            for step_c in init_list {
                let val = if rng.next_f64() < 0.5 { 0.5 } else { -0.25 };
                let diff = val - u[step_c];
                u[step_c] = val;
                let [va, vb, vc] = self.inst.clauses[step_c];
                r[va] += diff;
                r[vb] += diff;
                r[vc] += diff;
            }

            let sweep_limit = active_clauses.len().min(80);
            for _sweep in 0..max_sweeps {
                for &c_idx in &active_clauses[..sweep_limit] {
                    let [va, vb, vc] = self.inst.clauses[c_idx];
                    let old_u = u[c_idx];
                    let mut cur_cost = 0.0f64;
                    for &v in &[va, vb, vc] {
                        let fv = r[v] - r[v].floor();
                        let xv = x_lp[v];
                        cur_cost += (fv * xv).min((1.0 - fv) * (1.0 - xv));
                    }
                    let mut best_u = old_u;
                    let mut best_c = cur_cost;
                    let mut props = Vec::with_capacity(9);
                    props.extend_from_slice(&[0.0, 0.5, -0.5]);
                    for &v in &[va, vb, vc] {
                        let base = r[v] - old_u;
                        let cand_u = base.round() - base;
                        if cand_u > -0.5 && cand_u <= 0.5 {
                            props.push(cand_u);
                        }
                        let cand_h = (base + 0.5).round() - 0.5 - base;
                        if cand_h > -0.5 && cand_h <= 0.5 {
                            props.push(cand_h);
                        }
                    }
                    for cand in props {
                        if cand <= -0.5 || cand > 0.5 {
                            continue;
                        }
                        let du = cand - old_u;
                        let mut cost = 0.0f64;
                        for &v in &[va, vb, vc] {
                            let rv = r[v] + du;
                            let fv = rv - rv.floor();
                            let xv = x_lp[v];
                            cost += (fv * xv).min((1.0 - fv) * (1.0 - xv));
                        }
                        if cost < best_c - 1e-9 {
                            best_c = cost;
                            best_u = cand;
                        }
                    }
                    if best_u != old_u {
                        let du = best_u - old_u;
                        u[c_idx] = best_u;
                        r[va] += du;
                        r[vb] += du;
                        r[vc] += du;
                    }
                }
            }

            let (tension, a_vec) = self.eval_dual_phi(&u);
            if tension > best_tension {
                best_tension = tension;
            }
            let a_terms: Vec<(usize, i64)> = (0..n)
                .filter_map(|i| {
                    if a_vec[i] != 0 && fixed[i].is_none() {
                        Some((i, a_vec[i]))
                    } else {
                        None
                    }
                })
                .collect();
            if (2..=20).contains(&a_terms.len()) && a_terms.iter().all(|&(_, c)| c.abs() <= 4) {
                let mut val_lp = 0.0f64;
                for &(v, c) in &a_terms {
                    val_lp += (c as f64) * x_lp[v];
                }
                let frac_part = val_lp - val_lp.floor();
                if (0.12..=0.88).contains(&frac_part) {
                    candidates.push((a_terms, val_lp.floor() as i64, tension));
                }
            }
        }
        (best_tension, candidates)
    }
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
pub fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
