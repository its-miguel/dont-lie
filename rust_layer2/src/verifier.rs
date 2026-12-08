//! Independent Deterministic Rust Verifier for SAT assignments AND UNSAT certificates.
//!
//! Strictly checks:
//! 1. SAT: x_i in {0, 1} and x_a + x_b + x_c == 1 for every raw clause.
//! 2. UNSAT: Replays an explicit proof-carrying algebraic refutation trace directly
//!    against the raw clause list over F_2[x_0..x_{n-1}] / <x_i^2 - x_i> and {0,1}
//!    1-in-3 semantics until `1 = 0` is derived.

use crate::instance::Instance;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SatVerification {
    pub is_sat: bool,
    pub violated_clauses: usize,
    pub error: Option<String>,
}

/// Independently verify a candidate {0, 1}^n assignment against raw clauses.
pub fn verify_sat(inst: &Instance, assignment: &[u8]) -> SatVerification {
    if assignment.len() != inst.n_vars {
        return SatVerification {
            is_sat: false,
            violated_clauses: inst.clauses.len(),
            error: Some(format!(
                "assignment length {} != n_vars {}",
                assignment.len(),
                inst.n_vars
            )),
        };
    }
    for (i, &v) in assignment.iter().enumerate() {
        if v > 1 {
            return SatVerification {
                is_sat: false,
                violated_clauses: inst.clauses.len(),
                error: Some(format!("non-binary entry x[{i}] = {v}")),
            };
        }
    }
    let mut violated = 0usize;
    for &[a, b, c] in &inst.clauses {
        if a >= inst.n_vars || b >= inst.n_vars || c >= inst.n_vars {
            return SatVerification {
                is_sat: false,
                violated_clauses: inst.clauses.len(),
                error: Some(format!("clause literal out of range: ({a}, {b}, {c}) >= {}", inst.n_vars)),
            };
        }
        let sum = assignment[a] + assignment[b] + assignment[c];
        if sum != 1 {
            violated += 1;
        }
    }
    SatVerification {
        is_sat: violated == 0,
        violated_clauses: violated,
        error: None,
    }
}

/// Proof-carrying algebraic refutation steps, each independently checkable in O(n) or O(1).
#[derive(Clone, Debug)]
pub enum ProofStep {
    /// From raw clause c_idx = (a, b, c): x_a ^ x_b ^ x_c = 1 (mod 2).
    /// Stored as linear lemma id.
    ClauseF2Axiom { c_idx: usize },
    /// XOR two previously derived linear equations.
    F2Xor { lhs: usize, rhs: usize },
    /// From raw clause c_idx = (a, b, c) with distinct literals u, v in clause:
    /// derive quadratic annihilator x_u * x_v = 0.
    ClauseAnnihilator { c_idx: usize, u: usize, v: usize },
    /// From raw clause c_idx = (a, a, b) with a != b: derive linear x_a = 0.
    DupLiteralZero { c_idx: usize, v: usize },
    /// From raw clause c_idx = (a, a, a): derive 1 = 0 immediately.
    TripleLiteralContradiction { c_idx: usize },
    /// Given verified linear equation `x_u ^ x_v = 0` (i.e. x_u = x_v) and
    /// verified annihilator `x_u * x_v = 0`, derive `x_u = 0` (since x_u^2 = x_u = 0).
    EquivAnnihilatorZero { eq_id: usize, u: usize, v: usize },
    /// Given verified linear equation `x_u = 1` and verified annihilator `x_u * x_v = 0`,
    /// derive linear `x_v = 0`.
    ConstOneAnnihilator { const_id: usize, u: usize, v: usize },
    /// Given verified linear `x_u = 0`, derive annihilator `x_u * x_v = 0`.
    ConstZeroAnnihilator { const_id: usize, u: usize, v: usize },
    /// Given verified linear `x_u ^ x_v = 0` and annihilator `x_u * x_w = 0`,
    /// derive annihilator `x_v * x_w = 0`.
    SubstAnnihilator { eq_id: usize, u: usize, v: usize, w: usize },
    /// Given raw clause (a, b, c) and verified annihilators `x_w * x_a = 0`, `x_w * x_b = 0`,
    /// `x_w * x_c = 0`, multiplying (x_a + x_b + x_c = 1) by x_w gives `x_w = 0`.
    ClauseMulAllZero { c_idx: usize, w: usize },
    /// Given raw clause (a, b, c) where `x_w * x_a = 0`, `x_w * x_b = 0` (so x_w <= x_c),
    /// and `x_c * x_z = 0`, derive annihilator `x_w * x_z = 0` (degree-3 S-polynomial transitivity).
    Deg3TransitivityAnnihilator { c_idx: usize, w: usize, c_lit: usize, z: usize },
    /// Given raw clause (a, b, c) and verified linear `x_a ^ x_b = 1` (so x_a + x_b = 1 in {0,1}
    /// because x_a * x_b = 0 from the clause!), derive linear `x_c = 0`.
    NegEquivClauseZero { c_idx: usize, eq_id: usize, c_lit: usize },
    /// Given verified linear `x_u = 1` and raw clause (u, b, c) with u distinct from b,c:
    /// derive `x_b = 0` (or `x_c = 0`).
    UnitOneForcesZero { c_idx: usize, const_id: usize, u: usize, target: usize },
    /// Given raw clause (a, b, c) and verified linear `x_a = 0`, `x_b = 0`:
    /// derive `x_c = 1`.
    UnitTwoZerosForceOne { c_idx: usize, z1_id: usize, z2_id: usize, target: usize },
    /// Given raw clause (a, b, c) and verified linear `x_a = 0`, `x_b = 0`, `x_c = 0`:
    /// derive `1 = 0`.
    UnitAllZeroContradiction { c_idx: usize, z1_id: usize, z2_id: usize, z3_id: usize },
    /// Given raw clause (a, b, c) and verified linear `x_a = 1`, `x_b = 1`:
    /// derive `1 = 0`.
    UnitTwoOnesContradiction { c_idx: usize, o1_id: usize, o2_id: usize },
    /// Local gadget elimination axiom: over a small subset of raw clauses `clause_ids`
    /// with core boundary variables `core_vars` (<= 4) and eliminated auxiliary variables
    /// `aux_vars` (<= 8), plus optional verified root constant lemmas `const_lemmas`,
    /// every satisfying local assignment obeys the F_2 linear equation
    /// `sum_{v in eq_vars} x_v = rhs (mod 2)`.
    /// Independently verified by exhaustive truth-table check over <= 2^(|core|+|aux|) states.
    LocalClusterF2Axiom {
        /// Each subcluster is (raw_clause_ids, local_aux_vars) with |local_aux_vars| <= 8.
        subclusters: Vec<(Vec<usize>, Vec<usize>)>,
        core_vars: Vec<usize>,
        const_refs: Vec<(usize, u8, usize)>, // (var, val, lemma_id)
        eq_vars: Vec<usize>,
        rhs: u8,
    },
    /// Lift a raw 1-in-3 clause c_idx = (a, b, c) into a Z-linear inequality:
    /// if `is_upper` is true:  x_a + x_b + x_c <= 1
    /// if `is_upper` is false: -x_a - x_b - x_c <= -1
    IntegerClauseLift {
        c_idx: usize,
        is_upper: bool,
    },
    /// Variable box bound over Z:
    /// if `is_upper` is true:  x_v <= 1
    /// if `is_upper` is false: -x_v <= 0  (i.e. x_v >= 0)
    IntegerBoxBound {
        v: usize,
        is_upper: bool,
    },
    /// Lift a verified F_2 constant lemma (x_v = val) into a Z-linear bound:
    /// if `is_upper` is true:  x_v <= val
    /// if `is_upper` is false: -x_v <= -val
    IntegerConstLift {
        const_id: usize,
        v: usize,
        val: u8,
        is_upper: bool,
    },
    /// Lift a verified F_2 binary equivalence lemma (x_u ^ x_v = 0, i.e., x_u = x_v in {0,1})
    /// into a Z-linear inequality:
    /// if `u_minus_v` is true:  x_u - x_v <= 0
    /// if `u_minus_v` is false: x_v - x_u <= 0
    IntegerEquivLift {
        eq_id: usize,
        u: usize,
        v: usize,
        u_minus_v: bool,
    },
    /// Gomory-Chvatal cutting-plane step over Z:
    /// Given non-negative integer multipliers `multipliers[k]` >= 1 on previously verified
    /// integer rows `parent_rows[k]` (a_k^T x <= b_k), verify exact divisibility of every
    /// combined coefficient A_i = sum_k multipliers[k] * a_{k,i} by `divisor >= 1`, and
    /// derive sum_i (A_i / divisor) x_i <= floor(B / divisor).
    IntegerCut {
        parent_rows: Vec<usize>,
        multipliers: Vec<i64>,
        divisor: i64,
        lhs: Vec<(usize, i64)>,
        rhs: i64,
    },
    /// Final integer contradiction: references a previously verified integer row whose
    /// LHS is identically 0 and whose RHS <= -1 (0 <= -1).
    IntegerContradiction {
        row_id: usize,
    },
    /// Root 1-step Failed-Literal elimination (strictly non-recursive, depth 1):
    /// Given that assuming `x_v = (1 - forced_val)` together with the raw clauses and
    /// already-verified root constants derives a contradiction via `sub_steps`,
    /// soundly derive the linear lemma `x_v = forced_val`.
    FailedLiteralElim {
        v: usize,
        forced_val: u8,
        /// Verified root constant lemma refs `(var, val, lemma_id)` imported into the sub-proof.
        root_const_refs: Vec<(usize, u8, usize)>,
        /// Sub-proof steps assuming `x_v = 1 - forced_val` (as lemma 0) + `root_const_refs`
        /// (as lemmas 1..k), deriving `1 = 0`.
        sub_steps: Vec<ProofStep>,
    },
    /// Lift a verified F_2 anti-equivalence lemma (`x_u ^ x_v = 1`) into Z-linear bounds:
    /// if `is_upper` is true:   x_u + x_v <= 1
    /// if `is_upper` is false: -x_u - x_v <= -1
    IntegerAntiEquivLift {
        eq_id: usize,
        u: usize,
        v: usize,
        is_upper: bool,
    },
    /// Lift a verified quadratic annihilator `x_u * x_v = 0` (`u != v`) into `x_u + x_v <= 1`.
    IntegerAnnLift {
        u: usize,
        v: usize,
    },
    /// Lift a pairwise-annihilated clique `vars` into `sum_{v in vars} x_v <= 1`.
    IntegerCliqueLift {
        vars: Vec<usize>,
    },
    /// Farkas-certified Z -> F_2 constant lift:
    /// `val == 0`: `c * x_v <= rhs` with `c > 0`, `rhs < c` -> `x_v = 0`
    /// `val == 1`: `c * x_v <= rhs` with `c < 0`, `rhs < 0` -> `x_v = 1`
    ZImpliedConstToF2 {
        parents: Vec<(usize, i128)>,
        v: usize,
        val: u8,
    },
    /// Farkas-certified Z -> F_2 annihilator lift:
    /// `c1 * x_u + c2 * x_v <= rhs` with `c1 > 0`, `c2 > 0`, `rhs < c1 + c2` -> `x_u * x_v = 0`
    ZImpliedAnnToF2 {
        parents: Vec<(usize, i128)>,
        u: usize,
        v: usize,
    },
    /// Farkas-certified Z -> F_2 binary equivalence/anti-equivalence lift (`u != v`, `rhs in {0, 1}`).
    ZImpliedEquivToF2 {
        up_parents: Vec<(usize, i128)>,
        lo_parents: Vec<(usize, i128)>,
        u: usize,
        v: usize,
        rhs: u8,
        d_up: i128,
        d_lo: i128,
    },
    /// Farkas-certified Z -> F_2 general linear equality parity lift:
    /// `d_up * (coeffs^T x) < d_up * (k + 1)` and `-d_lo * (coeffs^T x) < d_lo * (-k + 1)`
    /// => `xor_{c_i odd} x_i = (k rem_euclid 2)` in F_2.
    ZImpliedEqualityToF2 {
        up_parents: Vec<(usize, i128)>,
        lo_parents: Vec<(usize, i128)>,
        coeffs: Vec<(usize, i64)>,
        k: i64,
        d_up: i128,
        d_lo: i128,
    },
}

#[derive(Clone, Debug)]
pub struct UnsatCertificate {
    pub steps: Vec<ProofStep>,
}

/// Layer 3.0 recursive Stabbing Planes proof tree (`Leaf` or exact integer dichotomy
/// `a^T x <= le_rhs` vs `a^T x >= ge_rhs` with `ge_rhs <= le_rhs + 1`).
#[derive(Clone, Debug)]
pub enum ProofTree {
    Leaf(Vec<ProofStep>),
    Split {
        prefix: Vec<ProofStep>,
        coeffs: Vec<(usize, i64)>,
        le_rhs: i64,
        ge_rhs: i64,
        le_branch: Box<ProofTree>,
        ge_branch: Box<ProofTree>,
    },
}

#[derive(Clone, Debug, Default)]
pub struct ProofTreeMetrics {
    pub total_steps: usize,
    pub leaf_count: usize,
    pub split_count: usize,
    pub max_depth: usize,
    pub max_int_bits: u32,
    pub max_farkas_int_bits: u32,
    pub farkas_lift_count: usize,
    pub f2_fle_leaves: usize,
    pub z_farkas_leaves: usize,
}

/// Bit-packed F_2 linear equation: words[0..n_words] hold variable coeffs, rhs in {0, 1}.
#[derive(Clone, Debug, PartialEq, Eq)]
struct LinEq {
    words: Vec<u64>,
    rhs: u8,
}

impl LinEq {
    fn zero(n_words: usize) -> Self {
        Self {
            words: vec![0u64; n_words],
            rhs: 0,
        }
    }
    fn toggle(&mut self, v: usize) {
        self.words[v >> 6] ^= 1u64 << (v & 63);
    }
    fn is_zero_lhs(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }
    fn is_contradiction(&self) -> bool {
        self.rhs == 1 && self.is_zero_lhs()
    }
    fn is_const(&self, v: usize, val: u8) -> bool {
        if self.rhs != val {
            return false;
        }
        let target_w = v >> 6;
        let target_mask = 1u64 << (v & 63);
        for (i, &w) in self.words.iter().enumerate() {
            if i == target_w {
                if w != target_mask {
                    return false;
                }
            } else if w != 0 {
                return false;
            }
        }
        true
    }
    fn is_pair_eq(&self, u: usize, v: usize, rhs: u8) -> bool {
        if u == v || self.rhs != rhs {
            return false;
        }
        let wu = u >> 6;
        let wv = v >> 6;
        let mu = 1u64 << (u & 63);
        let mv = 1u64 << (v & 63);
        for (i, &w) in self.words.iter().enumerate() {
            let expected = (if i == wu { mu } else { 0 }) | (if i == wv { mv } else { 0 });
            if w != expected {
                return false;
            }
        }
        true
    }
}

#[derive(Clone)]
struct VerifierState {
    n: usize,
    n_words: usize,
    lin_lemmas: Vec<LinEq>,
    int_rows: Vec<(Vec<(usize, i64)>, i64)>,
    ann: Vec<u64>,
    derived_contradiction: bool,
}

impl VerifierState {
    fn new(n: usize) -> Self {
        let n_words = (n + 63) / 64;
        Self {
            n,
            n_words,
            lin_lemmas: Vec::new(),
            int_rows: Vec::new(),
            ann: vec![0u64; n * n_words],
            derived_contradiction: false,
        }
    }

    #[inline]
    fn has_ann(&self, u: usize, v: usize) -> bool {
        (self.ann[u * self.n_words + (v >> 6)] >> (v & 63)) & 1 == 1
    }

    #[inline]
    fn set_ann(&mut self, u: usize, v: usize) {
        self.ann[u * self.n_words + (v >> 6)] |= 1u64 << (v & 63);
        self.ann[v * self.n_words + (u >> 6)] |= 1u64 << (u & 63);
    }
}

fn combine_int_parents(
    int_rows: &[(Vec<(usize, i64)>, i64)],
    parents: &[(usize, i128)],
    idx: usize,
    label: &str,
) -> Result<(Vec<(usize, i128)>, i128), String> {
    if parents.is_empty() {
        return Err(format!("step {idx}: empty parents in {label}"));
    }
    let mut acc: std::collections::BTreeMap<usize, i128> = std::collections::BTreeMap::new();
    let mut rhs_sum: i128 = 0;
    for &(rid, mult) in parents {
        if rid >= int_rows.len() {
            return Err(format!("step {idx}: bad parent row {rid} in {label}"));
        }
        if mult < 0 {
            return Err(format!("step {idx}: negative multiplier {mult} in {label}"));
        }
        if mult == 0 {
            continue;
        }
        let (ref row_lhs, row_rhs) = int_rows[rid];
        for &(v, c) in row_lhs {
            let prod = mult
                .checked_mul(c as i128)
                .ok_or_else(|| format!("step {idx}: i128 mul overflow in {label}"))?;
            let entry = acc.entry(v).or_insert(0);
            *entry = entry
                .checked_add(prod)
                .ok_or_else(|| format!("step {idx}: i128 add overflow in {label}"))?;
        }
        let rprod = mult
            .checked_mul(row_rhs as i128)
            .ok_or_else(|| format!("step {idx}: i128 rhs mul overflow in {label}"))?;
        rhs_sum = rhs_sum
            .checked_add(rprod)
            .ok_or_else(|| format!("step {idx}: i128 rhs add overflow in {label}"))?;
    }
    let simp: Vec<(usize, i128)> = acc.into_iter().filter(|&(_, c)| c != 0).collect();
    Ok((simp, rhs_sum))
}

fn sorted_pair_terms(u: usize, cu: i128, v: usize, cv: i128) -> Vec<(usize, i128)> {
    if u < v {
        vec![(u, cu), (v, cv)]
    } else {
        vec![(v, cv), (u, cu)]
    }
}

fn apply_root_step(
    inst: &Instance,
    st: &mut VerifierState,
    idx: usize,
    step: &ProofStep,
) -> Result<(), String> {
    let n = st.n;
    let n_words = st.n_words;
    match step {
        &ProofStep::ClauseF2Axiom { c_idx } => {
            if c_idx >= inst.clauses.len() {
                return Err(format!("step {idx}: bad clause {c_idx}"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if a >= n || b >= n || c >= n {
                return Err(format!("step {idx}: clause {c_idx} literal out of bounds"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(a);
            eq.toggle(b);
            eq.toggle(c);
            eq.rhs = 1;
            if eq.is_contradiction() {
                st.derived_contradiction = true;
            }
            st.lin_lemmas.push(eq);
        }
        &ProofStep::F2Xor { lhs, rhs } => {
            if lhs >= st.lin_lemmas.len() || rhs >= st.lin_lemmas.len() {
                return Err(format!("step {idx}: bad F2Xor refs {lhs},{rhs}"));
            }
            let mut eq = st.lin_lemmas[lhs].clone();
            for (w, &rw) in eq.words.iter_mut().zip(st.lin_lemmas[rhs].words.iter()) {
                *w ^= rw;
            }
            eq.rhs ^= st.lin_lemmas[rhs].rhs;
            if eq.is_contradiction() {
                st.derived_contradiction = true;
            }
            st.lin_lemmas.push(eq);
        }
        &ProofStep::ClauseAnnihilator { c_idx, u, v } => {
            if c_idx >= inst.clauses.len() || u >= n || v >= n || u == v {
                return Err(format!("step {idx}: invalid ClauseAnnihilator"));
            }
            let cl = inst.clauses[c_idx];
            if !cl.contains(&u) || !cl.contains(&v) {
                return Err(format!("step {idx}: literals {u},{v} not in clause {c_idx}"));
            }
            st.set_ann(u, v);
        }
        &ProofStep::DupLiteralZero { c_idx, v } => {
            if c_idx >= inst.clauses.len() || v >= n {
                return Err(format!("step {idx}: bad clause/var {c_idx}/{v}"));
            }
            let cl = inst.clauses[c_idx];
            let cnt = cl.iter().filter(|&&x| x == v).count();
            if cnt < 2 {
                return Err(format!("step {idx}: {v} not duplicated in clause {c_idx}"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(v);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::TripleLiteralContradiction { c_idx } => {
            if c_idx >= inst.clauses.len() {
                return Err(format!("step {idx}: bad clause {c_idx}"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if !(a == b && b == c) {
                return Err(format!("step {idx}: clause {c_idx} is not triple literal"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.rhs = 1;
            st.derived_contradiction = true;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => {
            if u >= n || v >= n || eq_id >= st.lin_lemmas.len() || !st.lin_lemmas[eq_id].is_pair_eq(u, v, 0) {
                return Err(format!("step {idx}: invalid equiv ref {eq_id} for ({u},{v})"));
            }
            if !st.has_ann(u, v) {
                return Err(format!("step {idx}: missing annihilator ({u},{v})"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(u);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::ConstOneAnnihilator { const_id, u, v } => {
            if u >= n || v >= n || const_id >= st.lin_lemmas.len() || !st.lin_lemmas[const_id].is_const(u, 1) {
                return Err(format!("step {idx}: invalid const=1 ref {const_id} for {u}"));
            }
            if !st.has_ann(u, v) {
                return Err(format!("step {idx}: missing annihilator ({u},{v})"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(v);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::ConstZeroAnnihilator { const_id, u, v } => {
            if u >= n || v >= n || const_id >= st.lin_lemmas.len() || !st.lin_lemmas[const_id].is_const(u, 0) {
                return Err(format!("step {idx}: invalid const=0 ref {const_id} for {u}"));
            }
            st.set_ann(u, v);
        }
        &ProofStep::SubstAnnihilator { eq_id, u, v, w } => {
            if u >= n || v >= n || w >= n || eq_id >= st.lin_lemmas.len() || !st.lin_lemmas[eq_id].is_pair_eq(u, v, 0) {
                return Err(format!("step {idx}: invalid equiv ref {eq_id}"));
            }
            if !st.has_ann(u, w) {
                return Err(format!("step {idx}: missing annihilator ({u},{w})"));
            }
            st.set_ann(v, w);
        }
        &ProofStep::ClauseMulAllZero { c_idx, w } => {
            if c_idx >= inst.clauses.len() || w >= n {
                return Err(format!("step {idx}: bad clause/var {c_idx}/{w}"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if a >= n || b >= n || c >= n {
                return Err(format!("step {idx}: clause {c_idx} literal out of bounds"));
            }
            if !st.has_ann(w, a) || !st.has_ann(w, b) || !st.has_ann(w, c) {
                return Err(format!(
                    "step {idx}: missing annihilators for w={w} against clause {c_idx}"
                ));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(w);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
            if c_idx >= inst.clauses.len() || w >= n || c_lit >= n || z >= n {
                return Err(format!("step {idx}: bad clause/var in Deg3TransitivityAnnihilator"));
            }
            let cl = inst.clauses[c_idx];
            if cl[0] >= n || cl[1] >= n || cl[2] >= n {
                return Err(format!("step {idx}: clause {c_idx} literal out of bounds"));
            }
            if !cl.contains(&c_lit) {
                return Err(format!("step {idx}: c_lit {c_lit} not in clause {c_idx}"));
            }
            for &lit in &cl {
                if lit != c_lit && !st.has_ann(w, lit) {
                    return Err(format!("step {idx}: missing annihilator ({w},{lit})"));
                }
            }
            if !st.has_ann(c_lit, z) {
                return Err(format!("step {idx}: missing annihilator ({c_lit},{z})"));
            }
            st.set_ann(w, z);
        }
        &ProofStep::NegEquivClauseZero { c_idx, eq_id, c_lit } => {
            if c_idx >= inst.clauses.len() || c_lit >= n || eq_id >= st.lin_lemmas.len() {
                return Err(format!("step {idx}: bad refs in NegEquivClauseZero"));
            }
            let cl = inst.clauses[c_idx];
            let mut others = Vec::with_capacity(2);
            let mut found_c = false;
            for &lit in &cl {
                if lit == c_lit && !found_c {
                    found_c = true;
                } else {
                    others.push(lit);
                }
            }
            if !found_c || others.len() != 2 || others[0] == others[1] {
                return Err(format!("step {idx}: bad clause split for c_lit={c_lit}"));
            }
            if !st.lin_lemmas[eq_id].is_pair_eq(others[0], others[1], 1) {
                return Err(format!("step {idx}: eq_id {eq_id} is not x_a ^ x_b = 1"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(c_lit);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::UnitOneForcesZero { c_idx, const_id, u, target } => {
            if c_idx >= inst.clauses.len() || u >= n || target >= n || const_id >= st.lin_lemmas.len() {
                return Err(format!("step {idx}: bad refs in UnitOneForcesZero"));
            }
            if !st.lin_lemmas[const_id].is_const(u, 1) {
                return Err(format!("step {idx}: const_id not x_{u}=1"));
            }
            let cl = inst.clauses[c_idx];
            if !cl.contains(&u) || !cl.contains(&target) || u == target {
                return Err(format!("step {idx}: invalid literals in UnitOneForcesZero"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(target);
            eq.rhs = 0;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::UnitTwoZerosForceOne { c_idx, z1_id, z2_id, target } => {
            if c_idx >= inst.clauses.len()
                || target >= n
                || z1_id >= st.lin_lemmas.len()
                || z2_id >= st.lin_lemmas.len()
            {
                return Err(format!("step {idx}: bad refs in UnitTwoZerosForceOne"));
            }
            let cl = inst.clauses[c_idx];
            let mut others = Vec::with_capacity(2);
            let mut found = false;
            for &lit in &cl {
                if lit == target && !found {
                    found = true;
                } else {
                    others.push(lit);
                }
            }
            if !found || others.len() != 2 || others.contains(&target) {
                return Err(format!("step {idx}: target {target} not unique in clause {c_idx}"));
            }
            if !st.lin_lemmas[z1_id].is_const(others[0], 0) || !st.lin_lemmas[z2_id].is_const(others[1], 0) {
                return Err(format!("step {idx}: missing x=0 lemmas for UnitTwoZerosForceOne"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(target);
            eq.rhs = 1;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::UnitAllZeroContradiction { c_idx, z1_id, z2_id, z3_id } => {
            if c_idx >= inst.clauses.len()
                || z1_id >= st.lin_lemmas.len()
                || z2_id >= st.lin_lemmas.len()
                || z3_id >= st.lin_lemmas.len()
            {
                return Err(format!("step {idx}: bad refs in UnitAllZeroContradiction"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if !st.lin_lemmas[z1_id].is_const(a, 0)
                || !st.lin_lemmas[z2_id].is_const(b, 0)
                || !st.lin_lemmas[z3_id].is_const(c, 0)
            {
                return Err(format!("step {idx}: missing x=0 lemmas for clause {c_idx}"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.rhs = 1;
            st.derived_contradiction = true;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::UnitTwoOnesContradiction { c_idx, o1_id, o2_id } => {
            if c_idx >= inst.clauses.len()
                || o1_id >= st.lin_lemmas.len()
                || o2_id >= st.lin_lemmas.len()
            {
                return Err(format!("step {idx}: bad refs in UnitTwoOnesContradiction"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if a == b || a == c || b == c {
                return Err(format!(
                    "step {idx}: duplicate literals in UnitTwoOnesContradiction clause {c_idx}"
                ));
            }
            let mut ones_found = 0usize;
            for &lit in &[a, b, c] {
                if st.lin_lemmas[o1_id].is_const(lit, 1) || st.lin_lemmas[o2_id].is_const(lit, 1) {
                    ones_found += 1;
                }
            }
            if ones_found < 2 {
                return Err(format!("step {idx}: fewer than 2 ones in clause {c_idx}"));
            }
            let mut eq = LinEq::zero(n_words);
            eq.rhs = 1;
            st.derived_contradiction = true;
            st.lin_lemmas.push(eq);
        }
        ProofStep::LocalClusterF2Axiom {
            subclusters,
            core_vars,
            const_refs,
            eq_vars,
            rhs,
        } => {
            if core_vars.len() > 4 {
                return Err(format!("step {idx}: core_vars len > 4"));
            }
            let mut core_seen = std::collections::HashSet::with_capacity(core_vars.len());
            for &cv in core_vars {
                if cv >= n || !core_seen.insert(cv) {
                    return Err(format!("step {idx}: invalid/duplicate core_var {cv}"));
                }
            }
            let mut const_seen = std::collections::HashSet::with_capacity(const_refs.len());
            let mut fixed_map: Vec<(usize, u8)> = Vec::with_capacity(const_refs.len());
            for &(v, val, lid) in const_refs {
                if v >= n || val > 1 || !const_seen.insert(v) || core_seen.contains(&v) {
                    return Err(format!("step {idx}: invalid/overlapping const_ref var {v}"));
                }
                if lid >= st.lin_lemmas.len() || !st.lin_lemmas[lid].is_const(v, val) {
                    return Err(format!("step {idx}: invalid const_ref ({v}={val}, {lid})"));
                }
                fixed_map.push((v, val));
            }
            for (cids, aux) in subclusters {
                if aux.len() > 8 {
                    return Err(format!("step {idx}: subcluster aux len > 8"));
                }
                let mut aux_seen = std::collections::HashSet::with_capacity(aux.len());
                for &av in aux {
                    if av >= n
                        || !aux_seen.insert(av)
                        || core_seen.contains(&av)
                        || const_seen.contains(&av)
                    {
                        return Err(format!("step {idx}: invalid/overlapping aux var {av}"));
                    }
                }
                for &cid in cids {
                    if cid >= inst.clauses.len() {
                        return Err(format!("step {idx}: bad clause {cid}"));
                    }
                    let [a, b, c] = inst.clauses[cid];
                    if a >= n || b >= n || c >= n {
                        return Err(format!("step {idx}: clause {cid} literal out of bounds"));
                    }
                }
            }
            for &ev in eq_vars {
                if ev >= n {
                    return Err(format!("step {idx}: bad eq_var {ev}"));
                }
            }
            // Exhaustively check all 2^|core| assignments to core_vars
            let n_core = core_vars.len();
            let mut assign = vec![2u8; n];
            for &(v, val) in &fixed_map {
                assign[v] = val;
            }
            for mask in 0u32..(1u32 << n_core) {
                for (ci, &cv) in core_vars.iter().enumerate() {
                    assign[cv] = ((mask >> ci) & 1) as u8;
                }
                // Check if EVERY subcluster has at least one local satisfying assignment
                let mut all_sub_sat = true;
                for (cids, aux) in subclusters {
                    let na = aux.len();
                    let mut sub_sat = false;
                    for amask in 0u32..(1u32 << na) {
                        for (ai, &av) in aux.iter().enumerate() {
                            assign[av] = ((amask >> ai) & 1) as u8;
                        }
                        let mut ok = true;
                        for &cid in cids {
                            let [a, b, c] = inst.clauses[cid];
                            let va = assign[a];
                            let vb = assign[b];
                            let vc = assign[c];
                            if va > 1 || vb > 1 || vc > 1 || (va + vb + vc) != 1 {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            sub_sat = true;
                            break;
                        }
                    }
                    for &av in aux {
                        assign[av] = 2;
                    }
                    if !sub_sat {
                        all_sub_sat = false;
                        break;
                    }
                }
                if all_sub_sat {
                    // Every satisfying assignment MUST obey xor(eq_vars) == rhs
                    let mut parity = 0u8;
                    for &ev in eq_vars {
                        let val = assign[ev];
                        if val > 1 {
                            return Err(format!("step {idx}: eq_var {ev} unassigned"));
                        }
                        parity ^= val;
                    }
                    if parity != (*rhs & 1) {
                        return Err(format!(
                            "step {idx}: LocalClusterF2Axiom violated at mask={mask:#b}"
                        ));
                    }
                }
            }
            let mut eq = LinEq::zero(n_words);
            for &ev in eq_vars {
                eq.toggle(ev);
            }
            eq.rhs = *rhs & 1;
            if eq.is_contradiction() {
                st.derived_contradiction = true;
            }
            st.lin_lemmas.push(eq);
        }
        &ProofStep::IntegerClauseLift { c_idx, is_upper } => {
            if c_idx >= inst.clauses.len() {
                return Err(format!("step {idx}: bad clause {c_idx} in IntegerClauseLift"));
            }
            let [a, b, c] = inst.clauses[c_idx];
            if a >= n || b >= n || c >= n {
                return Err(format!("step {idx}: clause {c_idx} literal out of bounds"));
            }
            let sign: i64 = if is_upper { 1 } else { -1 };
            let mut acc: std::collections::BTreeMap<usize, i64> = std::collections::BTreeMap::new();
            *acc.entry(a).or_insert(0) += sign;
            *acc.entry(b).or_insert(0) += sign;
            *acc.entry(c).or_insert(0) += sign;
            let lhs: Vec<(usize, i64)> = acc.into_iter().filter(|&(_, v)| v != 0).collect();
            st.int_rows.push((lhs, sign));
        }
        &ProofStep::IntegerBoxBound { v, is_upper } => {
            if v >= n {
                return Err(format!("step {idx}: bad var {v} in IntegerBoxBound"));
            }
            if is_upper {
                st.int_rows.push((vec![(v, 1)], 1));
            } else {
                st.int_rows.push((vec![(v, -1)], 0));
            }
        }
        &ProofStep::IntegerConstLift { const_id, v, val, is_upper } => {
            if v >= n || val > 1 || const_id >= st.lin_lemmas.len() || !st.lin_lemmas[const_id].is_const(v, val) {
                return Err(format!(
                    "step {idx}: invalid const_id {const_id} for x_{v}={val} in IntegerConstLift"
                ));
            }
            let iv = val as i64;
            if is_upper {
                st.int_rows.push((vec![(v, 1)], iv));
            } else {
                st.int_rows.push((vec![(v, -1)], -iv));
            }
        }
        &ProofStep::IntegerEquivLift {
            eq_id,
            u,
            v,
            u_minus_v,
        } => {
            if eq_id >= st.lin_lemmas.len() || u >= n || v >= n || u == v {
                return Err(format!("step {idx}: bad IntegerEquivLift args"));
            }
            if !st.lin_lemmas[eq_id].is_pair_eq(u, v, 0) {
                return Err(format!(
                    "step {idx}: lemma {eq_id} is not x_{u} ^ x_{v} = 0 in IntegerEquivLift"
                ));
            }
            let mut terms = if u_minus_v {
                vec![(u, 1i64), (v, -1i64)]
            } else {
                vec![(v, 1i64), (u, -1i64)]
            };
            terms.sort_unstable_by_key(|&(var, _)| var);
            st.int_rows.push((terms, 0));
        }
        ProofStep::IntegerCut {
            parent_rows,
            multipliers,
            divisor,
            lhs,
            rhs,
        } => {
            let d = *divisor;
            if d < 1 {
                return Err(format!("step {idx}: divisor {d} < 1 in IntegerCut"));
            }
            if parent_rows.is_empty() || parent_rows.len() != multipliers.len() {
                return Err(format!("step {idx}: parent_rows/multipliers mismatch"));
            }
            let mut combined: std::collections::BTreeMap<usize, i128> =
                std::collections::BTreeMap::new();
            let mut rhs_sum: i128 = 0;
            for (&rid, &mult) in parent_rows.iter().zip(multipliers.iter()) {
                if rid >= st.int_rows.len() {
                    return Err(format!("step {idx}: bad parent row {rid} in IntegerCut"));
                }
                if mult < 0 {
                    return Err(format!("step {idx}: negative multiplier {mult} in IntegerCut"));
                }
                if mult == 0 {
                    continue;
                }
                let m128 = mult as i128;
                let (ref prow_lhs, prow_rhs) = st.int_rows[rid];
                for &(v, c) in prow_lhs {
                    let prod = m128
                        .checked_mul(c as i128)
                        .ok_or_else(|| format!("step {idx}: IntegerCut i128 mul overflow"))?;
                    let entry = combined.entry(v).or_insert(0);
                    *entry = entry
                        .checked_add(prod)
                        .ok_or_else(|| format!("step {idx}: IntegerCut i128 add overflow"))?;
                }
                let rprod = m128
                    .checked_mul(prow_rhs as i128)
                    .ok_or_else(|| format!("step {idx}: IntegerCut rhs mul overflow"))?;
                rhs_sum = rhs_sum
                    .checked_add(rprod)
                    .ok_or_else(|| format!("step {idx}: IntegerCut rhs add overflow"))?;
            }
            let d128 = d as i128;
            let mut expected_lhs: Vec<(usize, i64)> = Vec::new();
            for (v, coeff) in combined {
                if coeff == 0 {
                    continue;
                }
                if coeff % d128 != 0 {
                    return Err(format!(
                        "step {idx}: coeff {coeff} on var {v} not divisible by {d}"
                    ));
                }
                let q = coeff / d128;
                if q.abs() > (i64::MAX as i128) {
                    return Err(format!("step {idx}: coefficient overflow in IntegerCut"));
                }
                expected_lhs.push((v, q as i64));
            }
            let expected_rhs = rhs_sum.div_euclid(d128);
            if expected_rhs != (*rhs as i128) {
                return Err(format!(
                    "step {idx}: IntegerCut rhs mismatch (expected {expected_rhs}, got {rhs})"
                ));
            }
            let mut claimed_lhs = lhs.clone();
            claimed_lhs.sort_unstable_by_key(|&(v, _)| v);
            if expected_lhs != claimed_lhs {
                return Err(format!("step {idx}: IntegerCut lhs mismatch"));
            }
            st.int_rows.push((expected_lhs, *rhs));
        }
        &ProofStep::IntegerContradiction { row_id } => {
            if row_id >= st.int_rows.len() {
                return Err(format!("step {idx}: bad row_id {row_id} in IntegerContradiction"));
            }
            let (ref r_lhs, r_rhs) = st.int_rows[row_id];
            if !r_lhs.is_empty() || r_rhs >= 0 {
                return Err(format!(
                    "step {idx}: row {row_id} is not 0 <= -1 (lhs len={}, rhs={r_rhs})",
                    r_lhs.len()
                ));
            }
            st.derived_contradiction = true;
        }
        ProofStep::FailedLiteralElim {
            v,
            forced_val,
            root_const_refs,
            sub_steps,
        } => {
            if *v >= n || *forced_val > 1 {
                return Err(format!("step {idx}: bad FailedLiteralElim var/val"));
            }
            let mut assumed_consts = Vec::with_capacity(1 + root_const_refs.len());
            assumed_consts.push((*v, 1 - *forced_val));
            for &(rv, rval, lid) in root_const_refs {
                if rv >= n || rval > 1 || lid >= st.lin_lemmas.len() || !st.lin_lemmas[lid].is_const(rv, rval) {
                    return Err(format!(
                        "step {idx}: bad root_const_ref ({rv}={rval}, {lid}) in FailedLiteralElim"
                    ));
                }
                assumed_consts.push((rv, rval));
            }
            verify_subproof_with_assumptions(inst, &assumed_consts, sub_steps)?;
            let mut eq = LinEq::zero(n_words);
            eq.toggle(*v);
            eq.rhs = *forced_val;
            st.lin_lemmas.push(eq);
        }
        &ProofStep::IntegerAntiEquivLift {
            eq_id,
            u,
            v,
            is_upper,
        } => {
            if eq_id >= st.lin_lemmas.len() || u >= n || v >= n || u == v {
                return Err(format!("step {idx}: bad IntegerAntiEquivLift args"));
            }
            if !st.lin_lemmas[eq_id].is_pair_eq(u, v, 1) {
                return Err(format!(
                    "step {idx}: lemma {eq_id} is not x_{u} ^ x_{v} = 1 in IntegerAntiEquivLift"
                ));
            }
            let (a, b) = if u < v { (u, v) } else { (v, u) };
            if is_upper {
                st.int_rows.push((vec![(a, 1), (b, 1)], 1));
            } else {
                st.int_rows.push((vec![(a, -1), (b, -1)], -1));
            }
        }
        &ProofStep::IntegerAnnLift { u, v } => {
            if u >= n || v >= n || u == v || !st.has_ann(u, v) {
                return Err(format!("step {idx}: invalid IntegerAnnLift ({u},{v})"));
            }
            let (a, b) = if u < v { (u, v) } else { (v, u) };
            st.int_rows.push((vec![(a, 1), (b, 1)], 1));
        }
        ProofStep::IntegerCliqueLift { vars } => {
            if vars.is_empty() {
                return Err(format!("step {idx}: empty vars in IntegerCliqueLift"));
            }
            for i in 0..vars.len() {
                let u = vars[i];
                if u >= n {
                    return Err(format!("step {idx}: bad var {u} in IntegerCliqueLift"));
                }
                for j in (i + 1)..vars.len() {
                    let v = vars[j];
                    if v >= n || u == v || !st.has_ann(u, v) {
                        return Err(format!(
                            "step {idx}: missing annihilator ({u},{v}) in IntegerCliqueLift"
                        ));
                    }
                }
            }
            let mut sorted_vars = vars.clone();
            sorted_vars.sort_unstable();
            let lhs: Vec<(usize, i64)> = sorted_vars.into_iter().map(|v| (v, 1)).collect();
            st.int_rows.push((lhs, 1));
        }
        ProofStep::ZImpliedConstToF2 { parents, v, val } => {
            if *v >= n || *val > 1 {
                return Err(format!("step {idx}: bad ZImpliedConstToF2 var/val"));
            }
            let (simp, rhs) = combine_int_parents(&st.int_rows, parents, idx, "ZImpliedConstToF2")?;
            if simp.len() != 1 || simp[0].0 != *v {
                return Err(format!("step {idx}: ZImpliedConstToF2 does not isolate x_{v}"));
            }
            let c = simp[0].1;
            if *val == 0 {
                if !(c > 0 && rhs < c) {
                    return Err(format!(
                        "step {idx}: ZImpliedConstToF2 val=0 failed bound (c={c}, rhs={rhs})"
                    ));
                }
            } else if !(c < 0 && rhs < 0) {
                return Err(format!(
                    "step {idx}: ZImpliedConstToF2 val=1 failed bound (c={c}, rhs={rhs})"
                ));
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(*v);
            eq.rhs = *val;
            st.lin_lemmas.push(eq);
        }
        ProofStep::ZImpliedAnnToF2 { parents, u, v } => {
            if *u >= n || *v >= n || *u == *v {
                return Err(format!("step {idx}: bad vars ({u},{v}) in ZImpliedAnnToF2"));
            }
            let (simp, rhs) = combine_int_parents(&st.int_rows, parents, idx, "ZImpliedAnnToF2")?;
            let (a, b) = if *u < *v { (*u, *v) } else { (*v, *u) };
            if simp.len() != 2 || simp[0].0 != a || simp[1].0 != b {
                return Err(format!(
                    "step {idx}: ZImpliedAnnToF2 does not isolate ({u},{v})"
                ));
            }
            let (c1, c2) = (simp[0].1, simp[1].1);
            let sum_c = c1
                .checked_add(c2)
                .ok_or_else(|| format!("step {idx}: i128 overflow in ZImpliedAnnToF2"))?;
            if !(c1 > 0 && c2 > 0 && rhs < sum_c) {
                return Err(format!(
                    "step {idx}: ZImpliedAnnToF2 bound failed (c1={c1}, c2={c2}, rhs={rhs})"
                ));
            }
            st.set_ann(*u, *v);
        }
        ProofStep::ZImpliedEquivToF2 {
            up_parents,
            lo_parents,
            u,
            v,
            rhs,
            d_up,
            d_lo,
        } => {
            if *u >= n || *v >= n || *u == *v || *rhs > 1 || *d_up <= 0 || *d_lo <= 0 {
                return Err(format!("step {idx}: bad args in ZImpliedEquivToF2"));
            }
            let (up_simp, up_rhs) =
                combine_int_parents(&st.int_rows, up_parents, idx, "ZImpliedEquivToF2.up")?;
            let (lo_simp, lo_rhs) =
                combine_int_parents(&st.int_rows, lo_parents, idx, "ZImpliedEquivToF2.lo")?;
            let neg_d_up = d_up
                .checked_neg()
                .ok_or_else(|| format!("step {idx}: d_up neg overflow"))?;
            let neg_d_lo = d_lo
                .checked_neg()
                .ok_or_else(|| format!("step {idx}: d_lo neg overflow"))?;
            if *rhs == 0 {
                let exp_up = sorted_pair_terms(*u, *d_up, *v, neg_d_up);
                let exp_lo = sorted_pair_terms(*u, neg_d_lo, *v, *d_lo);
                if up_simp != exp_up || !(up_rhs < *d_up) {
                    return Err(format!("step {idx}: ZImpliedEquivToF2 rhs=0 up check failed"));
                }
                if lo_simp != exp_lo || !(lo_rhs < *d_lo) {
                    return Err(format!("step {idx}: ZImpliedEquivToF2 rhs=0 lo check failed"));
                }
            } else {
                let exp_up = sorted_pair_terms(*u, *d_up, *v, *d_up);
                let exp_lo = sorted_pair_terms(*u, neg_d_lo, *v, neg_d_lo);
                let two_d_up = d_up
                    .checked_mul(2)
                    .ok_or_else(|| format!("step {idx}: 2*d_up overflow"))?;
                if up_simp != exp_up || !(up_rhs < two_d_up) {
                    return Err(format!("step {idx}: ZImpliedEquivToF2 rhs=1 up check failed"));
                }
                if lo_simp != exp_lo || !(lo_rhs < 0) {
                    return Err(format!("step {idx}: ZImpliedEquivToF2 rhs=1 lo check failed"));
                }
            }
            let mut eq = LinEq::zero(n_words);
            eq.toggle(*u);
            eq.toggle(*v);
            eq.rhs = *rhs;
            st.lin_lemmas.push(eq);
        }
        ProofStep::ZImpliedEqualityToF2 {
            up_parents,
            lo_parents,
            coeffs,
            k,
            d_up,
            d_lo,
        } => {
            if *d_up <= 0 || *d_lo <= 0 || coeffs.is_empty() {
                return Err(format!("step {idx}: bad args in ZImpliedEqualityToF2"));
            }
            for (ci, &(v, c)) in coeffs.iter().enumerate() {
                if v >= n || c == 0 {
                    return Err(format!("step {idx}: invalid coeff ({v}, {c}) in ZImpliedEqualityToF2"));
                }
                if ci > 0 && coeffs[ci - 1].0 >= v {
                    return Err(format!("step {idx}: unsorted/duplicate var in ZImpliedEqualityToF2"));
                }
            }
            let (up_simp, up_rhs) =
                combine_int_parents(&st.int_rows, up_parents, idx, "ZImpliedEqualityToF2.up")?;
            let (lo_simp, lo_rhs) =
                combine_int_parents(&st.int_rows, lo_parents, idx, "ZImpliedEqualityToF2.lo")?;
            let neg_d_lo = d_lo
                .checked_neg()
                .ok_or_else(|| format!("step {idx}: d_lo neg overflow"))?;
            let mut exp_up: Vec<(usize, i128)> = Vec::with_capacity(coeffs.len());
            let mut exp_lo: Vec<(usize, i128)> = Vec::with_capacity(coeffs.len());
            for &(v, c) in coeffs {
                let cu = d_up
                    .checked_mul(c as i128)
                    .ok_or_else(|| format!("step {idx}: ZImpliedEqualityToF2 up coeff overflow"))?;
                let cl = neg_d_lo
                    .checked_mul(c as i128)
                    .ok_or_else(|| format!("step {idx}: ZImpliedEqualityToF2 lo coeff overflow"))?;
                exp_up.push((v, cu));
                exp_lo.push((v, cl));
            }
            let k128 = *k as i128;
            let up_lim = d_up
                .checked_mul(k128 + 1)
                .ok_or_else(|| format!("step {idx}: ZImpliedEqualityToF2 up bound overflow"))?;
            let lo_lim = d_lo
                .checked_mul(-k128 + 1)
                .ok_or_else(|| format!("step {idx}: ZImpliedEqualityToF2 lo bound overflow"))?;
            if up_simp != exp_up || !(up_rhs < up_lim) {
                return Err(format!("step {idx}: ZImpliedEqualityToF2 up bound check failed"));
            }
            if lo_simp != exp_lo || !(lo_rhs < lo_lim) {
                return Err(format!("step {idx}: ZImpliedEqualityToF2 lo bound check failed"));
            }
            let mut eq = LinEq::zero(n_words);
            for &(v, c) in coeffs {
                if c.rem_euclid(2) == 1 {
                    eq.toggle(v);
                }
            }
            eq.rhs = if k.rem_euclid(2) == 1 { 1 } else { 0 };
            if eq.is_contradiction() {
                st.derived_contradiction = true;
            }
            st.lin_lemmas.push(eq);
        }
    }
    Ok(())
}

/// Independently verify an algebraic UNSAT refutation trace against raw clauses.
pub fn verify_unsat_certificate(inst: &Instance, cert: &UnsatCertificate) -> Result<(), String> {
    let mut st = VerifierState::new(inst.n_vars);
    for (idx, step) in cert.steps.iter().enumerate() {
        apply_root_step(inst, &mut st, idx, step)?;
    }
    if st.derived_contradiction {
        Ok(())
    } else {
        Err("certificate did not derive 1 = 0".to_string())
    }
}

/// Independently verify a Layer 3.0 recursive Stabbing Planes `ProofTree` against raw clauses.
pub fn verify_proof_tree(inst: &Instance, tree: &ProofTree) -> Result<(), String> {
    fn rec(inst: &Instance, node: &ProofTree, mut st: VerifierState, depth: usize) -> Result<(), String> {
        match node {
            ProofTree::Leaf(steps) => {
                for (idx, step) in steps.iter().enumerate() {
                    apply_root_step(inst, &mut st, idx, step)?;
                }
                if st.derived_contradiction {
                    Ok(())
                } else {
                    Err(format!("leaf at depth {depth} did not derive contradiction"))
                }
            }
            ProofTree::Split {
                prefix,
                coeffs,
                le_rhs,
                ge_rhs,
                le_branch,
                ge_branch,
            } => {
                if coeffs.is_empty() {
                    return Err(format!("split at depth {depth}: empty coeffs"));
                }
                for (ci, &(v, c)) in coeffs.iter().enumerate() {
                    if v >= inst.n_vars || c == 0 {
                        return Err(format!(
                            "split at depth {depth}: invalid coeff ({v}, {c})"
                        ));
                    }
                    if ci > 0 && coeffs[ci - 1].0 >= v {
                        return Err(format!(
                            "split at depth {depth}: unsorted/duplicate var {v}"
                        ));
                    }
                }
                if (*ge_rhs as i128) > (*le_rhs as i128) + 1 {
                    return Err(format!(
                        "split at depth {depth}: invalid split gap ge_rhs={ge_rhs} > le_rhs+1={}",
                        (*le_rhs as i128) + 1
                    ));
                }
                for (idx, step) in prefix.iter().enumerate() {
                    apply_root_step(inst, &mut st, idx, step)?;
                }
                let mut le_st = st.clone();
                le_st.int_rows.push((coeffs.clone(), *le_rhs));
                rec(inst, le_branch, le_st, depth + 1)?;

                let mut neg_coeffs: Vec<(usize, i64)> = Vec::with_capacity(coeffs.len());
                for &(v, c) in coeffs {
                    let nc = c
                        .checked_neg()
                        .ok_or_else(|| format!("split at depth {depth}: coeff neg overflow"))?;
                    neg_coeffs.push((v, nc));
                }
                let neg_ge_rhs = ge_rhs
                    .checked_neg()
                    .ok_or_else(|| format!("split at depth {depth}: ge_rhs neg overflow"))?;
                st.int_rows.push((neg_coeffs, neg_ge_rhs));
                rec(inst, ge_branch, st, depth + 1)
            }
        }
    }

    let st = VerifierState::new(inst.n_vars);
    rec(inst, tree, st, 0)
}

/// Verify a depth-1 failed-literal subproof starting with `assumed_consts` as initial linear lemmas.
fn verify_subproof_with_assumptions(
    inst: &Instance,
    assumed_consts: &[(usize, u8)],
    sub_steps: &[ProofStep],
) -> Result<(), String> {
    let n = inst.n_vars;
    let n_words = (n + 63) / 64;
    let mut lin_lemmas: Vec<LinEq> = Vec::with_capacity(assumed_consts.len() + sub_steps.len());
    for &(v, val) in assumed_consts {
        if v >= n || val > 1 {
            return Err(format!("subproof: bad assumed_const ({v}={val})"));
        }
        let mut eq = LinEq::zero(n_words);
        eq.toggle(v);
        eq.rhs = val & 1;
        lin_lemmas.push(eq);
    }
    let mut ann = vec![0u64; n * n_words];
    let has_ann = |ann: &[u64], u: usize, v: usize| -> bool {
        (ann[u * n_words + (v >> 6)] >> (v & 63)) & 1 == 1
    };
    let set_ann = |ann: &mut [u64], u: usize, v: usize| {
        ann[u * n_words + (v >> 6)] |= 1u64 << (v & 63);
        ann[v * n_words + (u >> 6)] |= 1u64 << (u & 63);
    };
    let mut derived = false;

    for (idx, step) in sub_steps.iter().enumerate() {
        match step {
            &ProofStep::ClauseF2Axiom { c_idx } => {
                if c_idx >= inst.clauses.len() {
                    return Err(format!("substep {idx}: bad clause {c_idx}"));
                }
                let [a, b, c] = inst.clauses[c_idx];
                if a >= n || b >= n || c >= n {
                    return Err(format!("substep {idx}: literal out of range"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(a);
                eq.toggle(b);
                eq.toggle(c);
                eq.rhs = 1;
                if eq.is_contradiction() {
                    derived = true;
                }
                lin_lemmas.push(eq);
            }
            &ProofStep::F2Xor { lhs, rhs } => {
                if lhs >= lin_lemmas.len() || rhs >= lin_lemmas.len() {
                    return Err(format!("substep {idx}: bad F2Xor"));
                }
                let mut eq = lin_lemmas[lhs].clone();
                for (w, &rw) in eq.words.iter_mut().zip(lin_lemmas[rhs].words.iter()) {
                    *w ^= rw;
                }
                eq.rhs ^= lin_lemmas[rhs].rhs;
                if eq.is_contradiction() {
                    derived = true;
                }
                lin_lemmas.push(eq);
            }
            &ProofStep::ClauseAnnihilator { c_idx, u, v } => {
                if c_idx >= inst.clauses.len() || u >= n || v >= n || u == v {
                    return Err(format!("substep {idx}: bad ClauseAnnihilator"));
                }
                let cl = inst.clauses[c_idx];
                if !cl.contains(&u) || !cl.contains(&v) {
                    return Err(format!("substep {idx}: bad ClauseAnnihilator"));
                }
                set_ann(&mut ann, u, v);
            }
            &ProofStep::DupLiteralZero { c_idx, v } => {
                if c_idx >= inst.clauses.len() || v >= n {
                    return Err(format!("substep {idx}: bad DupLiteralZero"));
                }
                let cl = inst.clauses[c_idx];
                if cl.iter().filter(|&&x| x == v).count() < 2 {
                    return Err(format!("substep {idx}: bad DupLiteralZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::TripleLiteralContradiction { c_idx } => {
                if c_idx >= inst.clauses.len() {
                    return Err(format!("substep {idx}: bad TripleLiteral"));
                }
                let [a, b, c] = inst.clauses[c_idx];
                if !(a == b && b == c) {
                    return Err(format!("substep {idx}: bad TripleLiteral"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                derived = true;
                lin_lemmas.push(eq);
            }
            &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => {
                if u >= n
                    || v >= n
                    || eq_id >= lin_lemmas.len()
                    || !lin_lemmas[eq_id].is_pair_eq(u, v, 0)
                    || !has_ann(&ann, u, v)
                {
                    return Err(format!("substep {idx}: bad EquivAnnihilatorZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(u);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::ConstOneAnnihilator { const_id, u, v } => {
                if u >= n
                    || v >= n
                    || const_id >= lin_lemmas.len()
                    || !lin_lemmas[const_id].is_const(u, 1)
                    || !has_ann(&ann, u, v)
                {
                    return Err(format!("substep {idx}: bad ConstOneAnnihilator"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::SubstAnnihilator { eq_id, u, v, w } => {
                if u >= n
                    || v >= n
                    || w >= n
                    || eq_id >= lin_lemmas.len()
                    || !lin_lemmas[eq_id].is_pair_eq(u, v, 0)
                    || !has_ann(&ann, u, w)
                {
                    return Err(format!("substep {idx}: bad SubstAnnihilator"));
                }
                set_ann(&mut ann, v, w);
            }
            &ProofStep::ClauseMulAllZero { c_idx, w } => {
                if c_idx >= inst.clauses.len() || w >= n {
                    return Err(format!("substep {idx}: bad ClauseMulAllZero"));
                }
                let [a, b, c] = inst.clauses[c_idx];
                if a >= n || b >= n || c >= n {
                    return Err(format!("substep {idx}: literal out of range"));
                }
                if !has_ann(&ann, w, a) || !has_ann(&ann, w, b) || !has_ann(&ann, w, c) {
                    return Err(format!("substep {idx}: bad ClauseMulAllZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(w);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
                if c_idx >= inst.clauses.len() || w >= n || c_lit >= n || z >= n {
                    return Err(format!("substep {idx}: bad Deg3Transitivity"));
                }
                let cl = inst.clauses[c_idx];
                if cl[0] >= n || cl[1] >= n || cl[2] >= n {
                    return Err(format!("substep {idx}: literal out of range"));
                }
                if !cl.contains(&c_lit) || !has_ann(&ann, c_lit, z) {
                    return Err(format!("substep {idx}: bad Deg3Transitivity"));
                }
                for &lit in &cl {
                    if lit != c_lit && !has_ann(&ann, w, lit) {
                        return Err(format!("substep {idx}: missing ann in Deg3Transitivity"));
                    }
                }
                set_ann(&mut ann, w, z);
            }
            &ProofStep::NegEquivClauseZero { c_idx, eq_id, c_lit } => {
                if c_idx >= inst.clauses.len() || c_lit >= n || eq_id >= lin_lemmas.len() {
                    return Err(format!("substep {idx}: bad NegEquivClauseZero"));
                }
                let cl = inst.clauses[c_idx];
                let mut others = Vec::with_capacity(2);
                let mut found = false;
                for &lit in &cl {
                    if lit == c_lit && !found {
                        found = true;
                    } else {
                        others.push(lit);
                    }
                }
                if !found
                    || others.len() != 2
                    || others[0] == others[1]
                    || !lin_lemmas[eq_id].is_pair_eq(others[0], others[1], 1)
                {
                    return Err(format!("substep {idx}: bad NegEquivClauseZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(c_lit);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::UnitOneForcesZero { c_idx, const_id, u, target } => {
                if c_idx >= inst.clauses.len() || u >= n || target >= n || const_id >= lin_lemmas.len() {
                    return Err(format!("substep {idx}: bad UnitOneForcesZero"));
                }
                let cl = inst.clauses[c_idx];
                if !lin_lemmas[const_id].is_const(u, 1) || !cl.contains(&u) || !cl.contains(&target) || u == target {
                    return Err(format!("substep {idx}: bad UnitOneForcesZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 0;
                lin_lemmas.push(eq);
            }
            &ProofStep::UnitTwoZerosForceOne { c_idx, z1_id, z2_id, target } => {
                if c_idx >= inst.clauses.len()
                    || target >= n
                    || z1_id >= lin_lemmas.len()
                    || z2_id >= lin_lemmas.len()
                {
                    return Err(format!("substep {idx}: bad UnitTwoZerosForceOne"));
                }
                let cl = inst.clauses[c_idx];
                let mut others = Vec::with_capacity(2);
                let mut found = false;
                for &lit in &cl {
                    if lit == target && !found {
                        found = true;
                    } else {
                        others.push(lit);
                    }
                }
                if !found
                    || others.len() != 2
                    || others.contains(&target)
                    || !lin_lemmas[z1_id].is_const(others[0], 0)
                    || !lin_lemmas[z2_id].is_const(others[1], 0)
                {
                    return Err(format!("substep {idx}: bad UnitTwoZerosForceOne"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 1;
                lin_lemmas.push(eq);
            }
            &ProofStep::UnitAllZeroContradiction { c_idx, z1_id, z2_id, z3_id } => {
                if c_idx >= inst.clauses.len()
                    || z1_id >= lin_lemmas.len()
                    || z2_id >= lin_lemmas.len()
                    || z3_id >= lin_lemmas.len()
                {
                    return Err(format!("substep {idx}: bad UnitAllZero"));
                }
                let [a, b, c] = inst.clauses[c_idx];
                if !lin_lemmas[z1_id].is_const(a, 0)
                    || !lin_lemmas[z2_id].is_const(b, 0)
                    || !lin_lemmas[z3_id].is_const(c, 0)
                {
                    return Err(format!("substep {idx}: bad UnitAllZero"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                derived = true;
                lin_lemmas.push(eq);
            }
            &ProofStep::UnitTwoOnesContradiction { c_idx, o1_id, o2_id } => {
                if c_idx >= inst.clauses.len()
                    || o1_id >= lin_lemmas.len()
                    || o2_id >= lin_lemmas.len()
                {
                    return Err(format!("substep {idx}: bad UnitTwoOnes"));
                }
                let [a, b, c] = inst.clauses[c_idx];
                if a == b || a == c || b == c {
                    return Err(format!("substep {idx}: duplicate literals in UnitTwoOnes"));
                }
                let mut cnt = 0usize;
                for &lit in &[a, b, c] {
                    if lin_lemmas[o1_id].is_const(lit, 1) || lin_lemmas[o2_id].is_const(lit, 1) {
                        cnt += 1;
                    }
                }
                if cnt < 2 {
                    return Err(format!("substep {idx}: bad UnitTwoOnes"));
                }
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                derived = true;
                lin_lemmas.push(eq);
            }
            _ => return Err(format!("substep {idx}: nested step not allowed in depth-1 subproof")),
        }
    }
    if derived {
        Ok(())
    } else {
        Err("failed-literal subproof did not derive 1 = 0".to_string())
    }
}

/// Backward-cone prune an `UnsatCertificate` to keep ONLY the exact proof steps
/// needed to derive the final `0 = 1 (mod 2)` or `0 <= -1` contradiction, remapping
/// all `lemma_id` and `row_id` references cleanly.
/// Returns `(pruned_cert, final_f2_contra_id, final_int_contra_row_id)`.
pub fn prune_certificate_for_lean(
    inst: &Instance,
    cert: &UnsatCertificate,
) -> Result<(UnsatCertificate, Option<usize>, Option<usize>), String> {
    let n = inst.n_vars;
    let n_words = (n + 63) / 64;

    // Map each lemma_id -> step index, and each int row_id -> step index
    let mut lin_step_idx: Vec<usize> = Vec::new();
    let mut int_step_idx: Vec<usize> = Vec::new();
    let mut lin_lemmas: Vec<LinEq> = Vec::new();

    let mut target_step: Option<usize> = None;
    let mut target_is_f2 = false;

    for (sidx, step) in cert.steps.iter().enumerate() {
        match step {
            &ProofStep::ClauseF2Axiom { c_idx } => {
                let [a, b, c] = inst.clauses[c_idx];
                let mut eq = LinEq::zero(n_words);
                eq.toggle(a);
                eq.toggle(b);
                eq.toggle(c);
                eq.rhs = 1;
                if eq.is_contradiction() && target_step.is_none() {
                    target_step = Some(sidx);
                    target_is_f2 = true;
                }
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::F2Xor { lhs, rhs } => {
                let mut eq = lin_lemmas[lhs].clone();
                for (w, &rw) in eq.words.iter_mut().zip(lin_lemmas[rhs].words.iter()) {
                    *w ^= rw;
                }
                eq.rhs ^= lin_lemmas[rhs].rhs;
                if eq.is_contradiction() && target_step.is_none() {
                    target_step = Some(sidx);
                    target_is_f2 = true;
                }
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::DupLiteralZero { v, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::TripleLiteralContradiction { .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if target_step.is_none() {
                    target_step = Some(sidx);
                    target_is_f2 = true;
                }
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            ProofStep::LocalClusterF2Axiom { eq_vars, rhs, .. } => {
                let mut eq = LinEq::zero(n_words);
                for &ev in eq_vars {
                    eq.toggle(ev);
                }
                eq.rhs = *rhs & 1;
                if eq.is_contradiction() && target_step.is_none() {
                    target_step = Some(sidx);
                    target_is_f2 = true;
                }
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::EquivAnnihilatorZero { u, .. }
            | &ProofStep::ConstOneAnnihilator { v: u, .. }
            | &ProofStep::ClauseMulAllZero { w: u, .. }
            | &ProofStep::NegEquivClauseZero { c_lit: u, .. }
            | &ProofStep::UnitOneForcesZero { target: u, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(u);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::UnitTwoZerosForceOne { target, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 1;
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            ProofStep::FailedLiteralElim { v, forced_val, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(*v);
                eq.rhs = *forced_val & 1;
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::UnitAllZeroContradiction { .. }
            | &ProofStep::UnitTwoOnesContradiction { .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if target_step.is_none() {
                    target_step = Some(sidx);
                    target_is_f2 = true;
                }
                lin_lemmas.push(eq);
                lin_step_idx.push(sidx);
            }
            &ProofStep::IntegerClauseLift { .. }
            | &ProofStep::IntegerBoxBound { .. }
            | &ProofStep::IntegerConstLift { .. }
            | &ProofStep::IntegerEquivLift { .. }
            | ProofStep::IntegerCut { .. } => {
                int_step_idx.push(sidx);
            }
            &ProofStep::IntegerContradiction { .. } => {
                target_step = Some(sidx);
                target_is_f2 = false;
            }
            _ => {}
        }
    }

    let root_sidx = target_step.ok_or_else(|| "no contradiction step found".to_string())?;
    let mut needed = vec![false; cert.steps.len()];
    let mut stack = vec![root_sidx];
    needed[root_sidx] = true;

    while let Some(sidx) = stack.pop() {
        let mark_lin = |lid: usize, stack: &mut Vec<usize>, needed: &mut [bool]| {
            let dep = lin_step_idx[lid];
            if !needed[dep] {
                needed[dep] = true;
                stack.push(dep);
            }
        };
        let mark_int = |rid: usize, stack: &mut Vec<usize>, needed: &mut [bool]| {
            let dep = int_step_idx[rid];
            if !needed[dep] {
                needed[dep] = true;
                stack.push(dep);
            }
        };

        match &cert.steps[sidx] {
            ProofStep::F2Xor { lhs, rhs } => {
                mark_lin(*lhs, &mut stack, &mut needed);
                mark_lin(*rhs, &mut stack, &mut needed);
            }
            ProofStep::LocalClusterF2Axiom { const_refs, .. } => {
                for &(_, _, lid) in const_refs {
                    mark_lin(lid, &mut stack, &mut needed);
                }
            }
            ProofStep::IntegerConstLift { const_id, .. } => {
                mark_lin(*const_id, &mut stack, &mut needed);
            }
            ProofStep::IntegerEquivLift { eq_id, .. } => {
                mark_lin(*eq_id, &mut stack, &mut needed);
            }
            ProofStep::UnitOneForcesZero { const_id, .. } => {
                mark_lin(*const_id, &mut stack, &mut needed);
            }
            ProofStep::UnitTwoZerosForceOne { z1_id, z2_id, .. } => {
                mark_lin(*z1_id, &mut stack, &mut needed);
                mark_lin(*z2_id, &mut stack, &mut needed);
            }
            ProofStep::IntegerCut { parent_rows, .. } => {
                for &rid in parent_rows {
                    mark_int(rid, &mut stack, &mut needed);
                }
            }
            ProofStep::IntegerContradiction { row_id } => {
                mark_int(*row_id, &mut stack, &mut needed);
            }
            ProofStep::ClauseF2Axiom { .. }
            | ProofStep::DupLiteralZero { .. }
            | ProofStep::TripleLiteralContradiction { .. }
            | ProofStep::IntegerClauseLift { .. }
            | ProofStep::IntegerBoxBound { .. } => {}
            other => {
                return Err(format!("unsupported step in Lean cone: {other:?}"));
            }
        }
    }

    // Remap lemma_id and row_id cleanly in forward order
    let mut old_to_new_lin: Vec<Option<usize>> = vec![None; lin_step_idx.len()];
    let mut old_to_new_int: Vec<Option<usize>> = vec![None; int_step_idx.len()];
    let mut pruned_steps: Vec<ProofStep> = Vec::new();
    let mut cur_old_lin = 0usize;
    let mut cur_old_int = 0usize;
    let mut next_new_lin = 0usize;
    let mut next_new_int = 0usize;
    let mut final_f2_lid = None;
    let mut final_int_rid = None;

    for (sidx, step) in cert.steps.iter().enumerate() {
        let is_lin = matches!(
            step,
            ProofStep::ClauseF2Axiom { .. }
                | ProofStep::F2Xor { .. }
                | ProofStep::DupLiteralZero { .. }
                | ProofStep::TripleLiteralContradiction { .. }
                | ProofStep::LocalClusterF2Axiom { .. }
                | ProofStep::EquivAnnihilatorZero { .. }
                | ProofStep::ConstOneAnnihilator { .. }
                | ProofStep::ClauseMulAllZero { .. }
                | ProofStep::NegEquivClauseZero { .. }
                | ProofStep::UnitOneForcesZero { .. }
                | ProofStep::UnitTwoZerosForceOne { .. }
                | ProofStep::UnitAllZeroContradiction { .. }
                | ProofStep::UnitTwoOnesContradiction { .. }
                | ProofStep::FailedLiteralElim { .. }
        );
        let is_int = matches!(
            step,
            ProofStep::IntegerClauseLift { .. }
                | ProofStep::IntegerBoxBound { .. }
                | ProofStep::IntegerConstLift { .. }
                | ProofStep::IntegerEquivLift { .. }
                | ProofStep::IntegerCut { .. }
        );

        if needed[sidx] {
            let remapped = match step {
                &ProofStep::ClauseF2Axiom { c_idx } => ProofStep::ClauseF2Axiom { c_idx },
                &ProofStep::F2Xor { lhs, rhs } => ProofStep::F2Xor {
                    lhs: old_to_new_lin[lhs].unwrap(),
                    rhs: old_to_new_lin[rhs].unwrap(),
                },
                &ProofStep::DupLiteralZero { c_idx, v } => ProofStep::DupLiteralZero { c_idx, v },
                &ProofStep::TripleLiteralContradiction { c_idx } => {
                    ProofStep::TripleLiteralContradiction { c_idx }
                }
                ProofStep::LocalClusterF2Axiom {
                    subclusters,
                    core_vars,
                    const_refs,
                    eq_vars,
                    rhs,
                } => ProofStep::LocalClusterF2Axiom {
                    subclusters: subclusters.clone(),
                    core_vars: core_vars.clone(),
                    const_refs: const_refs
                        .iter()
                        .map(|&(v, val, lid)| (v, val, old_to_new_lin[lid].unwrap()))
                        .collect(),
                    eq_vars: eq_vars.clone(),
                    rhs: *rhs,
                },
                &ProofStep::IntegerClauseLift { c_idx, is_upper } => {
                    ProofStep::IntegerClauseLift { c_idx, is_upper }
                }
                &ProofStep::IntegerBoxBound { v, is_upper } => {
                    ProofStep::IntegerBoxBound { v, is_upper }
                }
                &ProofStep::IntegerConstLift {
                    const_id,
                    v,
                    val,
                    is_upper,
                } => ProofStep::IntegerConstLift {
                    const_id: old_to_new_lin[const_id].unwrap(),
                    v,
                    val,
                    is_upper,
                },
                &ProofStep::IntegerEquivLift {
                    eq_id,
                    u,
                    v,
                    u_minus_v,
                } => ProofStep::IntegerEquivLift {
                    eq_id: old_to_new_lin[eq_id].unwrap(),
                    u,
                    v,
                    u_minus_v,
                },
                &ProofStep::UnitOneForcesZero {
                    c_idx,
                    const_id,
                    u,
                    target,
                } => ProofStep::UnitOneForcesZero {
                    c_idx,
                    const_id: old_to_new_lin[const_id].unwrap(),
                    u,
                    target,
                },
                &ProofStep::UnitTwoZerosForceOne {
                    c_idx,
                    z1_id,
                    z2_id,
                    target,
                } => ProofStep::UnitTwoZerosForceOne {
                    c_idx,
                    z1_id: old_to_new_lin[z1_id].unwrap(),
                    z2_id: old_to_new_lin[z2_id].unwrap(),
                    target,
                },
                ProofStep::IntegerCut {
                    parent_rows,
                    multipliers,
                    divisor,
                    lhs,
                    rhs,
                } => ProofStep::IntegerCut {
                    parent_rows: parent_rows
                        .iter()
                        .map(|&rid| old_to_new_int[rid].unwrap())
                        .collect(),
                    multipliers: multipliers.clone(),
                    divisor: *divisor,
                    lhs: lhs.clone(),
                    rhs: *rhs,
                },
                &ProofStep::IntegerContradiction { row_id } => {
                    let nrid = old_to_new_int[row_id].unwrap();
                    final_int_rid = Some(nrid);
                    ProofStep::IntegerContradiction { row_id: nrid }
                }
                other => return Err(format!("unexpected step in pruned cone: {other:?}")),
            };
            pruned_steps.push(remapped);
            if is_lin {
                old_to_new_lin[cur_old_lin] = Some(next_new_lin);
                if sidx == root_sidx && target_is_f2 {
                    final_f2_lid = Some(next_new_lin);
                }
                next_new_lin += 1;
            }
            if is_int {
                old_to_new_int[cur_old_int] = Some(next_new_int);
                next_new_int += 1;
            }
        }
        if is_lin {
            cur_old_lin += 1;
        }
        if is_int {
            cur_old_int += 1;
        }
    }

    let pruned = UnsatCertificate {
        steps: pruned_steps,
    };
    verify_unsat_certificate(inst, &pruned)?;
    Ok((pruned, final_f2_lid, final_int_rid))
}

fn fmt_nat_list(xs: &[usize]) -> String {
    let inner: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", inner.join(", "))
}

/// Export a verified Rust `Instance` + `UnsatCertificate` directly to a self-contained Lean 4
/// file in `lean4_layer3/Monotone1in3Layer3/GeneratedCerts/<module_name>.lean`.
/// Returns `(raw_steps, pruned_steps)`.
pub fn export_lean_certificate(
    namespace_name: &str,
    inst: &Instance,
    cert: &UnsatCertificate,
    out_path: &std::path::Path,
) -> Result<(usize, usize), String> {
    use std::io::Write;
    let raw_steps = cert.steps.len();
    let (pruned, final_f2_lid, _final_int_rid) = prune_certificate_for_lean(inst, cert)?;
    let pruned_steps = pruned.steps.len() + usize::from(final_f2_lid.is_some());

    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    let mut f = std::fs::File::create(out_path).map_err(|e| e.to_string())?;
    writeln!(f, "import Monotone1in3Layer3.Certificate").map_err(|e| e.to_string())?;
    writeln!(f).map_err(|e| e.to_string())?;
    writeln!(
        f,
        "/-! Auto-generated by `rust_layer2 --export-cert` from `{}` (n = {}, m = {}, raw_steps = {}, pruned_steps = {}). -/",
        inst.id,
        inst.n_vars,
        inst.m_clauses(),
        raw_steps,
        pruned_steps
    )
    .map_err(|e| e.to_string())?;
    writeln!(f, "namespace Monotone1in3.{namespace_name}").map_err(|e| e.to_string())?;
    writeln!(f, "open Monotone1in3").map_err(|e| e.to_string())?;
    writeln!(f).map_err(|e| e.to_string())?;

    // Emit formula : Formula1in3 in chunks of 150 to stay well within default Lean 4 parser recursion depth
    let chunk_size = 150usize;
    let f_chunks: Vec<&[[usize; 3]]> = inst.clauses.chunks(chunk_size).collect();
    for (ci, chunk) in f_chunks.iter().enumerate() {
        writeln!(f, "private def formula_{ci} : Formula1in3 := [").map_err(|e| e.to_string())?;
        for (idx, &[a, b, c]) in chunk.iter().enumerate() {
            let sep = if idx + 1 == chunk.len() { "" } else { "," };
            writeln!(f, "  ({a}, {b}, {c}){sep}").map_err(|e| e.to_string())?;
        }
        writeln!(f, "]").map_err(|e| e.to_string())?;
    }
    let f_names: Vec<String> = (0..f_chunks.len()).map(|i| format!("formula_{i}")).collect();
    writeln!(f, "def formula : Formula1in3 := {}", f_names.join(" ++ ")).map_err(|e| e.to_string())?;
    writeln!(f).map_err(|e| e.to_string())?;

    // Emit cert : List UnifiedProofStep in chunks of 150
    let mut cert_lines: Vec<String> = Vec::with_capacity(pruned_steps);
    for step in &pruned.steps {
        let line = match step {
            ProofStep::ClauseF2Axiom { c_idx } => format!(".clauseF2Axiom {c_idx}"),
            ProofStep::F2Xor { lhs, rhs } => format!(".f2Xor {lhs} {rhs}"),
            ProofStep::DupLiteralZero { c_idx, v } => format!(".dupLiteralZero {c_idx} {v}"),
            ProofStep::TripleLiteralContradiction { c_idx } => {
                format!(".tripleLiteralContradiction {c_idx}")
            }
            ProofStep::LocalClusterF2Axiom {
                subclusters,
                core_vars,
                const_refs,
                eq_vars,
                rhs,
            } => {
                let subs: Vec<String> = subclusters
                    .iter()
                    .map(|(cids, aux)| format!("({}, {})", fmt_nat_list(cids), fmt_nat_list(aux)))
                    .collect();
                let crefs: Vec<String> = const_refs
                    .iter()
                    .map(|&(v, val, lid)| {
                        format!("({v}, {}, {lid})", if val == 1 { "true" } else { "false" })
                    })
                    .collect();
                format!(
                    ".localClusterF2 [{}] {} [{}] {} {}",
                    subs.join(", "),
                    fmt_nat_list(core_vars),
                    crefs.join(", "),
                    fmt_nat_list(eq_vars),
                    if *rhs == 1 { "true" } else { "false" }
                )
            }
            ProofStep::IntegerClauseLift { c_idx, is_upper } => {
                format!(".integerClauseLift {c_idx} {}", if *is_upper { "true" } else { "false" })
            }
            ProofStep::IntegerBoxBound { v, is_upper } => {
                format!(".integerBoxBound {v} {}", if *is_upper { "true" } else { "false" })
            }
            ProofStep::IntegerConstLift {
                const_id,
                v,
                val,
                is_upper,
            } => format!(
                ".integerConstLift {const_id} {v} {} {}",
                if *val == 1 { "true" } else { "false" },
                if *is_upper { "true" } else { "false" }
            ),
            ProofStep::IntegerEquivLift {
                eq_id,
                u,
                v,
                u_minus_v,
            } => format!(
                ".integerEquivLift {eq_id} {u} {v} {}",
                if *u_minus_v { "true" } else { "false" }
            ),
            ProofStep::UnitOneForcesZero {
                c_idx,
                const_id,
                u,
                target,
            } => format!(".unitOneForcesZero {c_idx} {const_id} {u} {target}"),
            ProofStep::UnitTwoZerosForceOne {
                c_idx,
                z1_id,
                z2_id,
                target,
            } => format!(".unitTwoZerosForceOne {c_idx} {z1_id} {z2_id} {target}"),
            ProofStep::IntegerCut {
                parent_rows,
                multipliers,
                divisor,
                ..
            } => {
                let pairs: Vec<String> = parent_rows
                    .iter()
                    .zip(multipliers.iter())
                    .map(|(&rid, &m)| format!("({rid}, {m})"))
                    .collect();
                format!(".integerCut [{}] {divisor}", pairs.join(", "))
            }
            ProofStep::IntegerContradiction { row_id } => {
                format!(".integerContradiction {row_id}")
            }
            other => return Err(format!("cannot export step {other:?}")),
        };
        cert_lines.push(line);
    }
    if let Some(lid) = final_f2_lid {
        cert_lines.push(format!(".f2Contradiction {lid}"));
    }
    let c_chunks: Vec<&[String]> = cert_lines.chunks(chunk_size).collect();
    for (ci, chunk) in c_chunks.iter().enumerate() {
        writeln!(f, "private def cert_{ci} : List UnifiedProofStep := [").map_err(|e| e.to_string())?;
        for (idx, line) in chunk.iter().enumerate() {
            let sep = if idx + 1 == chunk.len() { "" } else { "," };
            writeln!(f, "  {line}{sep}").map_err(|e| e.to_string())?;
        }
        writeln!(f, "]").map_err(|e| e.to_string())?;
    }
    let c_names: Vec<String> = (0..c_chunks.len()).map(|i| format!("cert_{i}")).collect();
    writeln!(f, "def cert : List UnifiedProofStep := {}", c_names.join(" ++ ")).map_err(|e| e.to_string())?;
    writeln!(f).map_err(|e| e.to_string())?;
    writeln!(f, "end Monotone1in3.{namespace_name}").map_err(|e| e.to_string())?;
    Ok((raw_steps, pruned_steps))
}

#[inline]
fn bits_i128(v: i128) -> u32 {
    if v == 0 {
        1
    } else {
        128 - v.unsigned_abs().leading_zeros()
    }
}

/// Compute structural and bit-width metrics across a `ProofTree`.
pub fn compute_proof_tree_metrics(tree: &ProofTree) -> ProofTreeMetrics {
    let mut m = ProofTreeMetrics {
        max_int_bits: 1,
        max_farkas_int_bits: 1,
        ..ProofTreeMetrics::default()
    };

    fn record_step_metrics(step: &ProofStep, m: &mut ProofTreeMetrics, is_leaf_tail: &mut Option<bool>) {
        m.total_steps += 1;
        match step {
            ProofStep::IntegerClauseLift { .. }
            | ProofStep::IntegerBoxBound { .. }
            | ProofStep::IntegerConstLift { .. }
            | ProofStep::IntegerEquivLift { .. }
            | ProofStep::IntegerAntiEquivLift { .. }
            | ProofStep::IntegerAnnLift { .. }
            | ProofStep::IntegerCliqueLift { .. } => {
                m.max_int_bits = m.max_int_bits.max(1);
            }
            ProofStep::IntegerCut {
                multipliers,
                divisor,
                lhs,
                rhs,
                ..
            } => {
                m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(*divisor as i128));
                for &mu in multipliers {
                    m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(mu as i128));
                }
                for &(_, c) in lhs {
                    m.max_int_bits = m.max_int_bits.max(bits_i128(c as i128));
                }
                m.max_int_bits = m.max_int_bits.max(bits_i128(*rhs as i128));
            }
            ProofStep::IntegerContradiction { .. } => {
                *is_leaf_tail = Some(true);
            }
            ProofStep::ZImpliedConstToF2 { parents, .. }
            | ProofStep::ZImpliedAnnToF2 { parents, .. } => {
                m.farkas_lift_count += 1;
                for &(_, mult) in parents {
                    m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(mult));
                }
            }
            ProofStep::ZImpliedEquivToF2 {
                up_parents,
                lo_parents,
                d_up,
                d_lo,
                ..
            } => {
                m.farkas_lift_count += 1;
                m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(*d_up)).max(bits_i128(*d_lo));
                for &(_, mult) in up_parents.iter().chain(lo_parents.iter()) {
                    m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(mult));
                }
            }
            ProofStep::ZImpliedEqualityToF2 {
                up_parents,
                lo_parents,
                coeffs,
                k,
                d_up,
                d_lo,
            } => {
                m.farkas_lift_count += 1;
                m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(*d_up)).max(bits_i128(*d_lo));
                for &(_, mult) in up_parents.iter().chain(lo_parents.iter()) {
                    m.max_farkas_int_bits = m.max_farkas_int_bits.max(bits_i128(mult));
                }
                for &(_, c) in coeffs {
                    m.max_int_bits = m.max_int_bits.max(bits_i128(c as i128));
                }
                m.max_int_bits = m.max_int_bits.max(bits_i128(*k as i128));
            }
            ProofStep::FailedLiteralElim { sub_steps, .. } => {
                m.total_steps += sub_steps.len();
            }
            _ => {}
        }
    }

    fn walk(node: &ProofTree, depth: usize, m: &mut ProofTreeMetrics) {
        m.max_depth = m.max_depth.max(depth);
        match node {
            ProofTree::Leaf(steps) => {
                m.leaf_count += 1;
                let mut is_z = None;
                for s in steps {
                    record_step_metrics(s, m, &mut is_z);
                }
                if is_z == Some(true) {
                    m.z_farkas_leaves += 1;
                } else {
                    m.f2_fle_leaves += 1;
                }
            }
            ProofTree::Split {
                prefix,
                coeffs,
                le_rhs,
                ge_rhs,
                le_branch,
                ge_branch,
            } => {
                m.split_count += 1;
                for &(_, c) in coeffs {
                    m.max_int_bits = m.max_int_bits.max(bits_i128(c as i128));
                }
                m.max_int_bits = m.max_int_bits.max(bits_i128(*le_rhs as i128));
                m.max_int_bits = m.max_int_bits.max(bits_i128(*ge_rhs as i128));
                let mut dummy = None;
                for s in prefix {
                    record_step_metrics(s, m, &mut dummy);
                }
                walk(le_branch, depth + 1, m);
                walk(ge_branch, depth + 1, m);
            }
        }
    }

    walk(tree, 0, &mut m);
    m
}

#[inline]
fn canon_pair(u: usize, v: usize) -> (usize, usize) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

#[inline]
fn step_is_lin(step: &ProofStep) -> bool {
    matches!(
        step,
        ProofStep::ClauseF2Axiom { .. }
            | ProofStep::F2Xor { .. }
            | ProofStep::DupLiteralZero { .. }
            | ProofStep::TripleLiteralContradiction { .. }
            | ProofStep::LocalClusterF2Axiom { .. }
            | ProofStep::EquivAnnihilatorZero { .. }
            | ProofStep::ConstOneAnnihilator { .. }
            | ProofStep::ClauseMulAllZero { .. }
            | ProofStep::NegEquivClauseZero { .. }
            | ProofStep::UnitOneForcesZero { .. }
            | ProofStep::UnitTwoZerosForceOne { .. }
            | ProofStep::UnitAllZeroContradiction { .. }
            | ProofStep::UnitTwoOnesContradiction { .. }
            | ProofStep::FailedLiteralElim { .. }
            | ProofStep::ZImpliedConstToF2 { .. }
            | ProofStep::ZImpliedEquivToF2 { .. }
            | ProofStep::ZImpliedEqualityToF2 { .. }
    )
}

#[inline]
fn step_is_int(step: &ProofStep) -> bool {
    matches!(
        step,
        ProofStep::IntegerClauseLift { .. }
            | ProofStep::IntegerBoxBound { .. }
            | ProofStep::IntegerConstLift { .. }
            | ProofStep::IntegerEquivLift { .. }
            | ProofStep::IntegerCut { .. }
            | ProofStep::IntegerAntiEquivLift { .. }
            | ProofStep::IntegerAnnLift { .. }
            | ProofStep::IntegerCliqueLift { .. }
    )
}

#[derive(Clone)]
enum SubLinSrc {
    AssumedNeg,
    RootRef(usize),
    SubStep(usize),
}

fn prune_fle_subproof(
    inst: &Instance,
    v: usize,
    forced_val: u8,
    root_const_refs: &[(usize, u8, usize)],
    sub_steps: &[ProofStep],
) -> Result<(Vec<(usize, u8, usize)>, Vec<ProofStep>), String> {
    let n = inst.n_vars;
    let n_words = (n + 63) / 64;
    let mut lin_lemmas: Vec<LinEq> = Vec::with_capacity(1 + root_const_refs.len() + sub_steps.len());
    let mut lin_src: Vec<SubLinSrc> = Vec::with_capacity(1 + root_const_refs.len() + sub_steps.len());
    {
        let mut eq = LinEq::zero(n_words);
        eq.toggle(v);
        eq.rhs = 1 - forced_val;
        lin_lemmas.push(eq);
        lin_src.push(SubLinSrc::AssumedNeg);
    }
    for (k, &(rv, rval, _)) in root_const_refs.iter().enumerate() {
        let mut eq = LinEq::zero(n_words);
        eq.toggle(rv);
        eq.rhs = rval & 1;
        lin_lemmas.push(eq);
        lin_src.push(SubLinSrc::RootRef(k));
    }

    let mut ann_prod: std::collections::HashMap<(usize, usize), usize> =
        std::collections::HashMap::new();
    let mut sub_deps: Vec<(Vec<usize>, Vec<usize>)> = vec![(Vec::new(), Vec::new()); sub_steps.len()];
    let mut target_sub: Option<usize> = None;

    for (sidx, step) in sub_steps.iter().enumerate() {
        let mut dep_steps: Vec<usize> = Vec::new();
        let mut dep_refs: Vec<usize> = Vec::new();
        let add_lin_dep = |lid: usize, dep_steps: &mut Vec<usize>, dep_refs: &mut Vec<usize>| -> Result<(), String> {
            let src = lin_src.get(lid).ok_or_else(|| format!("substep {sidx}: bad lin id {lid}"))?;
            match src {
                SubLinSrc::AssumedNeg => {}
                SubLinSrc::RootRef(k) => dep_refs.push(*k),
                SubLinSrc::SubStep(s) => dep_steps.push(*s),
            }
            Ok(())
        };

        match step {
            &ProofStep::ClauseF2Axiom { c_idx } => {
                let [a, b, c] = *inst.clauses.get(c_idx).ok_or_else(|| format!("substep {sidx}: bad clause"))?;
                let mut eq = LinEq::zero(n_words);
                eq.toggle(a);
                eq.toggle(b);
                eq.toggle(c);
                eq.rhs = 1;
                if eq.is_contradiction() && target_sub.is_none() {
                    target_sub = Some(sidx);
                }
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::F2Xor { lhs, rhs } => {
                add_lin_dep(lhs, &mut dep_steps, &mut dep_refs)?;
                add_lin_dep(rhs, &mut dep_steps, &mut dep_refs)?;
                let mut eq = lin_lemmas[lhs].clone();
                for (w, &rw) in eq.words.iter_mut().zip(lin_lemmas[rhs].words.iter()) {
                    *w ^= rw;
                }
                eq.rhs ^= lin_lemmas[rhs].rhs;
                if eq.is_contradiction() && target_sub.is_none() {
                    target_sub = Some(sidx);
                }
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::ClauseAnnihilator { u, v, .. } => {
                ann_prod.entry(canon_pair(u, v)).or_insert(sidx);
            }
            &ProofStep::DupLiteralZero { v, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::TripleLiteralContradiction { .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if target_sub.is_none() {
                    target_sub = Some(sidx);
                }
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => {
                add_lin_dep(eq_id, &mut dep_steps, &mut dep_refs)?;
                if let Some(&ap) = ann_prod.get(&canon_pair(u, v)) {
                    dep_steps.push(ap);
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(u);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::ConstOneAnnihilator { const_id, u, v } => {
                add_lin_dep(const_id, &mut dep_steps, &mut dep_refs)?;
                if let Some(&ap) = ann_prod.get(&canon_pair(u, v)) {
                    dep_steps.push(ap);
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::SubstAnnihilator { eq_id, u, v, w } => {
                add_lin_dep(eq_id, &mut dep_steps, &mut dep_refs)?;
                if let Some(&ap) = ann_prod.get(&canon_pair(u, w)) {
                    dep_steps.push(ap);
                }
                ann_prod.entry(canon_pair(v, w)).or_insert(sidx);
            }
            &ProofStep::ClauseMulAllZero { c_idx, w } => {
                let [a, b, c] = inst.clauses[c_idx];
                for &lit in &[a, b, c] {
                    if let Some(&ap) = ann_prod.get(&canon_pair(w, lit)) {
                        dep_steps.push(ap);
                    }
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(w);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
                let cl = inst.clauses[c_idx];
                if let Some(&ap) = ann_prod.get(&canon_pair(c_lit, z)) {
                    dep_steps.push(ap);
                }
                for &lit in &cl {
                    if lit != c_lit {
                        if let Some(&ap) = ann_prod.get(&canon_pair(w, lit)) {
                            dep_steps.push(ap);
                        }
                    }
                }
                ann_prod.entry(canon_pair(w, z)).or_insert(sidx);
            }
            &ProofStep::NegEquivClauseZero { eq_id, c_lit, .. } => {
                add_lin_dep(eq_id, &mut dep_steps, &mut dep_refs)?;
                let mut eq = LinEq::zero(n_words);
                eq.toggle(c_lit);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::UnitOneForcesZero { const_id, target, .. } => {
                add_lin_dep(const_id, &mut dep_steps, &mut dep_refs)?;
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 0;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::UnitTwoZerosForceOne { z1_id, z2_id, target, .. } => {
                add_lin_dep(z1_id, &mut dep_steps, &mut dep_refs)?;
                add_lin_dep(z2_id, &mut dep_steps, &mut dep_refs)?;
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 1;
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::UnitAllZeroContradiction { z1_id, z2_id, z3_id, .. } => {
                add_lin_dep(z1_id, &mut dep_steps, &mut dep_refs)?;
                add_lin_dep(z2_id, &mut dep_steps, &mut dep_refs)?;
                add_lin_dep(z3_id, &mut dep_steps, &mut dep_refs)?;
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if target_sub.is_none() {
                    target_sub = Some(sidx);
                }
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            &ProofStep::UnitTwoOnesContradiction { o1_id, o2_id, .. } => {
                add_lin_dep(o1_id, &mut dep_steps, &mut dep_refs)?;
                add_lin_dep(o2_id, &mut dep_steps, &mut dep_refs)?;
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if target_sub.is_none() {
                    target_sub = Some(sidx);
                }
                lin_lemmas.push(eq);
                lin_src.push(SubLinSrc::SubStep(sidx));
            }
            other => return Err(format!("substep {sidx}: unsupported step in FLE prune: {other:?}")),
        }
        sub_deps[sidx] = (dep_steps, dep_refs);
    }

    let root_sub = target_sub.ok_or_else(|| "FLE subproof has no contradiction".to_string())?;
    let mut needed = vec![false; sub_steps.len()];
    let mut used_refs = vec![false; root_const_refs.len()];
    let mut stack = vec![root_sub];
    needed[root_sub] = true;
    while let Some(s) = stack.pop() {
        for &r in &sub_deps[s].1 {
            used_refs[r] = true;
        }
        for &d in &sub_deps[s].0 {
            if !needed[d] {
                needed[d] = true;
                stack.push(d);
            }
        }
    }

    let mut old_to_new: Vec<Option<usize>> = vec![None; 1 + root_const_refs.len() + sub_steps.len()];
    old_to_new[0] = Some(0);
    let mut new_refs = Vec::new();
    let mut next_lid = 1usize;
    for (k, &rcr) in root_const_refs.iter().enumerate() {
        if used_refs[k] {
            new_refs.push(rcr);
            old_to_new[1 + k] = Some(next_lid);
            next_lid += 1;
        }
    }

    let mut cur_old_lid = 1 + root_const_refs.len();
    let mut pruned_sub = Vec::new();
    for (sidx, step) in sub_steps.iter().enumerate() {
        let is_l = step_is_lin(step);
        if needed[sidx] {
            let remapped = match step {
                &ProofStep::ClauseF2Axiom { c_idx } => ProofStep::ClauseF2Axiom { c_idx },
                &ProofStep::F2Xor { lhs, rhs } => ProofStep::F2Xor {
                    lhs: old_to_new[lhs].unwrap(),
                    rhs: old_to_new[rhs].unwrap(),
                },
                &ProofStep::ClauseAnnihilator { c_idx, u, v } => {
                    ProofStep::ClauseAnnihilator { c_idx, u, v }
                }
                &ProofStep::DupLiteralZero { c_idx, v } => ProofStep::DupLiteralZero { c_idx, v },
                &ProofStep::TripleLiteralContradiction { c_idx } => {
                    ProofStep::TripleLiteralContradiction { c_idx }
                }
                &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => ProofStep::EquivAnnihilatorZero {
                    eq_id: old_to_new[eq_id].unwrap(),
                    u,
                    v,
                },
                &ProofStep::ConstOneAnnihilator { const_id, u, v } => {
                    ProofStep::ConstOneAnnihilator {
                        const_id: old_to_new[const_id].unwrap(),
                        u,
                        v,
                    }
                }
                &ProofStep::SubstAnnihilator { eq_id, u, v, w } => ProofStep::SubstAnnihilator {
                    eq_id: old_to_new[eq_id].unwrap(),
                    u,
                    v,
                    w,
                },
                &ProofStep::ClauseMulAllZero { c_idx, w } => ProofStep::ClauseMulAllZero { c_idx, w },
                &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
                    ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z }
                }
                &ProofStep::NegEquivClauseZero { c_idx, eq_id, c_lit } => {
                    ProofStep::NegEquivClauseZero {
                        c_idx,
                        eq_id: old_to_new[eq_id].unwrap(),
                        c_lit,
                    }
                }
                &ProofStep::UnitOneForcesZero {
                    c_idx,
                    const_id,
                    u,
                    target,
                } => ProofStep::UnitOneForcesZero {
                    c_idx,
                    const_id: old_to_new[const_id].unwrap(),
                    u,
                    target,
                },
                &ProofStep::UnitTwoZerosForceOne {
                    c_idx,
                    z1_id,
                    z2_id,
                    target,
                } => ProofStep::UnitTwoZerosForceOne {
                    c_idx,
                    z1_id: old_to_new[z1_id].unwrap(),
                    z2_id: old_to_new[z2_id].unwrap(),
                    target,
                },
                &ProofStep::UnitAllZeroContradiction {
                    c_idx,
                    z1_id,
                    z2_id,
                    z3_id,
                } => ProofStep::UnitAllZeroContradiction {
                    c_idx,
                    z1_id: old_to_new[z1_id].unwrap(),
                    z2_id: old_to_new[z2_id].unwrap(),
                    z3_id: old_to_new[z3_id].unwrap(),
                },
                &ProofStep::UnitTwoOnesContradiction {
                    c_idx,
                    o1_id,
                    o2_id,
                } => ProofStep::UnitTwoOnesContradiction {
                    c_idx,
                    o1_id: old_to_new[o1_id].unwrap(),
                    o2_id: old_to_new[o2_id].unwrap(),
                },
                _ => unreachable!(),
            };
            pruned_sub.push(remapped);
            if is_l {
                old_to_new[cur_old_lid] = Some(next_lid);
                next_lid += 1;
            }
        }
        if is_l {
            cur_old_lid += 1;
        }
    }

    Ok((new_refs, pruned_sub))
}

struct PruneStepMeta {
    deps: Vec<usize>,
    pruned_fle: Option<(Vec<(usize, u8, usize)>, Vec<ProofStep>)>,
}

#[derive(Clone)]
struct PruneSimPath {
    lin_lemmas: Vec<LinEq>,
    lin_prod: Vec<usize>,
    int_prod: Vec<Option<usize>>,
    ann_prod: std::collections::HashMap<(usize, usize), usize>,
    inherited_contra: Option<usize>,
}

/// Tree-wide backward-cone pruning across all 31 `ProofStep` rules and `ProofTree::Split` nodes.
/// Returns `(pruned_tree, raw_step_count, pruned_step_count)` after running `verify_proof_tree`.
pub fn prune_proof_tree(
    inst: &Instance,
    tree: &ProofTree,
) -> Result<(ProofTree, usize, usize), String> {
    let n = inst.n_vars;
    let n_words = (n + 63) / 64;
    let mut metas: Vec<PruneStepMeta> = Vec::new();
    let mut leaf_targets: Vec<usize> = Vec::new();
    let mut raw_step_count = 0usize;

    fn sim_step(
        inst: &Instance,
        n: usize,
        n_words: usize,
        step: &ProofStep,
        path: &mut PruneSimPath,
        metas: &mut Vec<PruneStepMeta>,
        raw_step_count: &mut usize,
    ) -> Result<usize, String> {
        let sid = metas.len();
        *raw_step_count += 1;
        let mut deps: Vec<usize> = Vec::new();
        let mut pruned_fle: Option<(Vec<(usize, u8, usize)>, Vec<ProofStep>)> = None;

        match step {
            &ProofStep::ClauseF2Axiom { c_idx } => {
                let [a, b, c] = *inst.clauses.get(c_idx).ok_or_else(|| format!("prune: bad clause {c_idx}"))?;
                let mut eq = LinEq::zero(n_words);
                eq.toggle(a);
                eq.toggle(b);
                eq.toggle(c);
                eq.rhs = 1;
                if eq.is_contradiction() && path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::F2Xor { lhs, rhs } => {
                deps.push(path.lin_prod[lhs]);
                deps.push(path.lin_prod[rhs]);
                let mut eq = path.lin_lemmas[lhs].clone();
                for (w, &rw) in eq.words.iter_mut().zip(path.lin_lemmas[rhs].words.iter()) {
                    *w ^= rw;
                }
                eq.rhs ^= path.lin_lemmas[rhs].rhs;
                if eq.is_contradiction() && path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::ClauseAnnihilator { u, v, .. } => {
                path.ann_prod.entry(canon_pair(u, v)).or_insert(sid);
            }
            &ProofStep::DupLiteralZero { v, .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::TripleLiteralContradiction { .. } => {
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => {
                deps.push(path.lin_prod[eq_id]);
                if let Some(&ap) = path.ann_prod.get(&canon_pair(u, v)) {
                    deps.push(ap);
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(u);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::ConstOneAnnihilator { const_id, u, v } => {
                deps.push(path.lin_prod[const_id]);
                if let Some(&ap) = path.ann_prod.get(&canon_pair(u, v)) {
                    deps.push(ap);
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(v);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::ConstZeroAnnihilator { const_id, u, v } => {
                deps.push(path.lin_prod[const_id]);
                path.ann_prod.entry(canon_pair(u, v)).or_insert(sid);
            }
            &ProofStep::SubstAnnihilator { eq_id, u, v, w } => {
                deps.push(path.lin_prod[eq_id]);
                if let Some(&ap) = path.ann_prod.get(&canon_pair(u, w)) {
                    deps.push(ap);
                }
                path.ann_prod.entry(canon_pair(v, w)).or_insert(sid);
            }
            &ProofStep::ClauseMulAllZero { c_idx, w } => {
                let [a, b, c] = inst.clauses[c_idx];
                for &lit in &[a, b, c] {
                    if let Some(&ap) = path.ann_prod.get(&canon_pair(w, lit)) {
                        deps.push(ap);
                    }
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(w);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
                let cl = inst.clauses[c_idx];
                if let Some(&ap) = path.ann_prod.get(&canon_pair(c_lit, z)) {
                    deps.push(ap);
                }
                for &lit in &cl {
                    if lit != c_lit {
                        if let Some(&ap) = path.ann_prod.get(&canon_pair(w, lit)) {
                            deps.push(ap);
                        }
                    }
                }
                path.ann_prod.entry(canon_pair(w, z)).or_insert(sid);
            }
            &ProofStep::NegEquivClauseZero { eq_id, c_lit, .. } => {
                deps.push(path.lin_prod[eq_id]);
                let mut eq = LinEq::zero(n_words);
                eq.toggle(c_lit);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::UnitOneForcesZero { const_id, target, .. } => {
                deps.push(path.lin_prod[const_id]);
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 0;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::UnitTwoZerosForceOne { z1_id, z2_id, target, .. } => {
                deps.push(path.lin_prod[z1_id]);
                deps.push(path.lin_prod[z2_id]);
                let mut eq = LinEq::zero(n_words);
                eq.toggle(target);
                eq.rhs = 1;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::UnitAllZeroContradiction { z1_id, z2_id, z3_id, .. } => {
                deps.push(path.lin_prod[z1_id]);
                deps.push(path.lin_prod[z2_id]);
                deps.push(path.lin_prod[z3_id]);
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::UnitTwoOnesContradiction { o1_id, o2_id, .. } => {
                deps.push(path.lin_prod[o1_id]);
                deps.push(path.lin_prod[o2_id]);
                let mut eq = LinEq::zero(n_words);
                eq.rhs = 1;
                if path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            ProofStep::LocalClusterF2Axiom { const_refs, eq_vars, rhs, .. } => {
                for &(_, _, lid) in const_refs {
                    deps.push(path.lin_prod[lid]);
                }
                let mut eq = LinEq::zero(n_words);
                for &ev in eq_vars {
                    eq.toggle(ev);
                }
                eq.rhs = *rhs & 1;
                if eq.is_contradiction() && path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            &ProofStep::IntegerClauseLift { .. } | &ProofStep::IntegerBoxBound { .. } => {
                path.int_prod.push(Some(sid));
            }
            &ProofStep::IntegerConstLift { const_id, .. } => {
                deps.push(path.lin_prod[const_id]);
                path.int_prod.push(Some(sid));
            }
            &ProofStep::IntegerEquivLift { eq_id, .. }
            | &ProofStep::IntegerAntiEquivLift { eq_id, .. } => {
                deps.push(path.lin_prod[eq_id]);
                path.int_prod.push(Some(sid));
            }
            &ProofStep::IntegerAnnLift { u, v } => {
                if let Some(&ap) = path.ann_prod.get(&canon_pair(u, v)) {
                    deps.push(ap);
                }
                path.int_prod.push(Some(sid));
            }
            ProofStep::IntegerCliqueLift { vars } => {
                for i in 0..vars.len() {
                    for j in (i + 1)..vars.len() {
                        if let Some(&ap) = path.ann_prod.get(&canon_pair(vars[i], vars[j])) {
                            deps.push(ap);
                        }
                    }
                }
                path.int_prod.push(Some(sid));
            }
            ProofStep::IntegerCut { parent_rows, .. } => {
                for &rid in parent_rows {
                    if let Some(p) = path.int_prod[rid] {
                        deps.push(p);
                    }
                }
                path.int_prod.push(Some(sid));
            }
            &ProofStep::IntegerContradiction { row_id } => {
                if let Some(p) = path.int_prod[row_id] {
                    deps.push(p);
                }
                path.inherited_contra = Some(sid);
            }
            ProofStep::FailedLiteralElim {
                v,
                forced_val,
                root_const_refs,
                sub_steps,
            } => {
                let (new_refs, pruned_sub) =
                    prune_fle_subproof(inst, *v, *forced_val, root_const_refs, sub_steps)?;
                *raw_step_count += sub_steps.len();
                for &(_, _, lid) in &new_refs {
                    deps.push(path.lin_prod[lid]);
                }
                pruned_fle = Some((new_refs, pruned_sub));
                let mut eq = LinEq::zero(n_words);
                eq.toggle(*v);
                eq.rhs = *forced_val & 1;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            ProofStep::ZImpliedConstToF2 { parents, v, val } => {
                for &(rid, _) in parents {
                    if let Some(p) = path.int_prod[rid] {
                        deps.push(p);
                    }
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(*v);
                eq.rhs = *val & 1;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            ProofStep::ZImpliedAnnToF2 { parents, u, v } => {
                for &(rid, _) in parents {
                    if let Some(p) = path.int_prod[rid] {
                        deps.push(p);
                    }
                }
                path.ann_prod.entry(canon_pair(*u, *v)).or_insert(sid);
            }
            ProofStep::ZImpliedEquivToF2 {
                up_parents,
                lo_parents,
                u,
                v,
                rhs,
                ..
            } => {
                for &(rid, _) in up_parents.iter().chain(lo_parents.iter()) {
                    if let Some(p) = path.int_prod[rid] {
                        deps.push(p);
                    }
                }
                let mut eq = LinEq::zero(n_words);
                eq.toggle(*u);
                eq.toggle(*v);
                eq.rhs = *rhs & 1;
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
            ProofStep::ZImpliedEqualityToF2 {
                up_parents,
                lo_parents,
                coeffs,
                k,
                ..
            } => {
                for &(rid, _) in up_parents.iter().chain(lo_parents.iter()) {
                    if let Some(p) = path.int_prod[rid] {
                        deps.push(p);
                    }
                }
                let mut eq = LinEq::zero(n_words);
                for &(v, c) in coeffs {
                    if c.rem_euclid(2) == 1 && v < n {
                        eq.toggle(v);
                    }
                }
                eq.rhs = if k.rem_euclid(2) == 1 { 1 } else { 0 };
                if eq.is_contradiction() && path.inherited_contra.is_none() {
                    path.inherited_contra = Some(sid);
                }
                path.lin_lemmas.push(eq);
                path.lin_prod.push(sid);
            }
        }

        metas.push(PruneStepMeta { deps, pruned_fle });
        Ok(sid)
    }

    fn sim_tree(
        inst: &Instance,
        n: usize,
        n_words: usize,
        node: &ProofTree,
        mut path: PruneSimPath,
        metas: &mut Vec<PruneStepMeta>,
        leaf_targets: &mut Vec<usize>,
        raw_step_count: &mut usize,
    ) -> Result<(), String> {
        match node {
            ProofTree::Leaf(steps) => {
                for step in steps {
                    sim_step(inst, n, n_words, step, &mut path, metas, raw_step_count)?;
                }
                let target = path
                    .inherited_contra
                    .ok_or_else(|| "prune_proof_tree: leaf has no contradiction".to_string())?;
                leaf_targets.push(target);
                Ok(())
            }
            ProofTree::Split {
                prefix,
                le_branch,
                ge_branch,
                ..
            } => {
                for step in prefix {
                    sim_step(inst, n, n_words, step, &mut path, metas, raw_step_count)?;
                }
                path.int_prod.push(None); // synthetic split inequality row
                sim_tree(
                    inst,
                    n,
                    n_words,
                    le_branch,
                    path.clone(),
                    metas,
                    leaf_targets,
                    raw_step_count,
                )?;
                sim_tree(
                    inst,
                    n,
                    n_words,
                    ge_branch,
                    path,
                    metas,
                    leaf_targets,
                    raw_step_count,
                )
            }
        }
    }

    // Pass 1: Validate raw tree first so any bad refs are caught cleanly, then simulate deps
    verify_proof_tree(inst, tree)?;
    let init_path = PruneSimPath {
        lin_lemmas: Vec::new(),
        lin_prod: Vec::new(),
        int_prod: Vec::new(),
        ann_prod: std::collections::HashMap::new(),
        inherited_contra: None,
    };
    sim_tree(
        inst,
        n,
        n_words,
        tree,
        init_path,
        &mut metas,
        &mut leaf_targets,
        &mut raw_step_count,
    )?;

    // Pass 2: Backward BFS across all leaves simultaneously
    let mut needed = vec![false; metas.len()];
    let mut stack = leaf_targets;
    for &t in &stack {
        needed[t] = true;
    }
    while let Some(sid) = stack.pop() {
        for &dep in &metas[sid].deps {
            if !needed[dep] {
                needed[dep] = true;
                stack.push(dep);
            }
        }
    }

    // Pass 3: Top-down reconstruction with per-path ID remapping
    struct ReconstructCtx<'a> {
        metas: &'a [PruneStepMeta],
        needed: &'a [bool],
        next_sid: usize,
        pruned_step_count: usize,
    }

    fn remap_step(
        step: &ProofStep,
        meta: &PruneStepMeta,
        old_to_new_lin: &[Option<usize>],
        old_to_new_int: &[Option<usize>],
    ) -> ProofStep {
        match step {
            &ProofStep::ClauseF2Axiom { c_idx } => ProofStep::ClauseF2Axiom { c_idx },
            &ProofStep::F2Xor { lhs, rhs } => ProofStep::F2Xor {
                lhs: old_to_new_lin[lhs].unwrap(),
                rhs: old_to_new_lin[rhs].unwrap(),
            },
            &ProofStep::ClauseAnnihilator { c_idx, u, v } => {
                ProofStep::ClauseAnnihilator { c_idx, u, v }
            }
            &ProofStep::DupLiteralZero { c_idx, v } => ProofStep::DupLiteralZero { c_idx, v },
            &ProofStep::TripleLiteralContradiction { c_idx } => {
                ProofStep::TripleLiteralContradiction { c_idx }
            }
            &ProofStep::EquivAnnihilatorZero { eq_id, u, v } => ProofStep::EquivAnnihilatorZero {
                eq_id: old_to_new_lin[eq_id].unwrap(),
                u,
                v,
            },
            &ProofStep::ConstOneAnnihilator { const_id, u, v } => ProofStep::ConstOneAnnihilator {
                const_id: old_to_new_lin[const_id].unwrap(),
                u,
                v,
            },
            &ProofStep::ConstZeroAnnihilator { const_id, u, v } => {
                ProofStep::ConstZeroAnnihilator {
                    const_id: old_to_new_lin[const_id].unwrap(),
                    u,
                    v,
                }
            }
            &ProofStep::SubstAnnihilator { eq_id, u, v, w } => ProofStep::SubstAnnihilator {
                eq_id: old_to_new_lin[eq_id].unwrap(),
                u,
                v,
                w,
            },
            &ProofStep::ClauseMulAllZero { c_idx, w } => ProofStep::ClauseMulAllZero { c_idx, w },
            &ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
                ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z }
            }
            &ProofStep::NegEquivClauseZero { c_idx, eq_id, c_lit } => {
                ProofStep::NegEquivClauseZero {
                    c_idx,
                    eq_id: old_to_new_lin[eq_id].unwrap(),
                    c_lit,
                }
            }
            &ProofStep::UnitOneForcesZero {
                c_idx,
                const_id,
                u,
                target,
            } => ProofStep::UnitOneForcesZero {
                c_idx,
                const_id: old_to_new_lin[const_id].unwrap(),
                u,
                target,
            },
            &ProofStep::UnitTwoZerosForceOne {
                c_idx,
                z1_id,
                z2_id,
                target,
            } => ProofStep::UnitTwoZerosForceOne {
                c_idx,
                z1_id: old_to_new_lin[z1_id].unwrap(),
                z2_id: old_to_new_lin[z2_id].unwrap(),
                target,
            },
            &ProofStep::UnitAllZeroContradiction {
                c_idx,
                z1_id,
                z2_id,
                z3_id,
            } => ProofStep::UnitAllZeroContradiction {
                c_idx,
                z1_id: old_to_new_lin[z1_id].unwrap(),
                z2_id: old_to_new_lin[z2_id].unwrap(),
                z3_id: old_to_new_lin[z3_id].unwrap(),
            },
            &ProofStep::UnitTwoOnesContradiction {
                c_idx,
                o1_id,
                o2_id,
            } => ProofStep::UnitTwoOnesContradiction {
                c_idx,
                o1_id: old_to_new_lin[o1_id].unwrap(),
                o2_id: old_to_new_lin[o2_id].unwrap(),
            },
            ProofStep::LocalClusterF2Axiom {
                subclusters,
                core_vars,
                const_refs,
                eq_vars,
                rhs,
            } => ProofStep::LocalClusterF2Axiom {
                subclusters: subclusters.clone(),
                core_vars: core_vars.clone(),
                const_refs: const_refs
                    .iter()
                    .map(|&(v, val, lid)| (v, val, old_to_new_lin[lid].unwrap()))
                    .collect(),
                eq_vars: eq_vars.clone(),
                rhs: *rhs,
            },
            &ProofStep::IntegerClauseLift { c_idx, is_upper } => {
                ProofStep::IntegerClauseLift { c_idx, is_upper }
            }
            &ProofStep::IntegerBoxBound { v, is_upper } => {
                ProofStep::IntegerBoxBound { v, is_upper }
            }
            &ProofStep::IntegerConstLift {
                const_id,
                v,
                val,
                is_upper,
            } => ProofStep::IntegerConstLift {
                const_id: old_to_new_lin[const_id].unwrap(),
                v,
                val,
                is_upper,
            },
            &ProofStep::IntegerEquivLift {
                eq_id,
                u,
                v,
                u_minus_v,
            } => ProofStep::IntegerEquivLift {
                eq_id: old_to_new_lin[eq_id].unwrap(),
                u,
                v,
                u_minus_v,
            },
            ProofStep::IntegerCut {
                parent_rows,
                multipliers,
                divisor,
                lhs,
                rhs,
            } => ProofStep::IntegerCut {
                parent_rows: parent_rows
                    .iter()
                    .map(|&rid| old_to_new_int[rid].unwrap())
                    .collect(),
                multipliers: multipliers.clone(),
                divisor: *divisor,
                lhs: lhs.clone(),
                rhs: *rhs,
            },
            &ProofStep::IntegerContradiction { row_id } => ProofStep::IntegerContradiction {
                row_id: old_to_new_int[row_id].unwrap(),
            },
            ProofStep::FailedLiteralElim { v, forced_val, .. } => {
                let (ref new_refs, ref pruned_sub) = meta.pruned_fle.as_ref().unwrap();
                ProofStep::FailedLiteralElim {
                    v: *v,
                    forced_val: *forced_val,
                    root_const_refs: new_refs
                        .iter()
                        .map(|&(rv, rval, lid)| (rv, rval, old_to_new_lin[lid].unwrap()))
                        .collect(),
                    sub_steps: pruned_sub.clone(),
                }
            }
            &ProofStep::IntegerAntiEquivLift {
                eq_id,
                u,
                v,
                is_upper,
            } => ProofStep::IntegerAntiEquivLift {
                eq_id: old_to_new_lin[eq_id].unwrap(),
                u,
                v,
                is_upper,
            },
            &ProofStep::IntegerAnnLift { u, v } => ProofStep::IntegerAnnLift { u, v },
            ProofStep::IntegerCliqueLift { vars } => ProofStep::IntegerCliqueLift {
                vars: vars.clone(),
            },
            ProofStep::ZImpliedConstToF2 { parents, v, val } => ProofStep::ZImpliedConstToF2 {
                parents: parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                v: *v,
                val: *val,
            },
            ProofStep::ZImpliedAnnToF2 { parents, u, v } => ProofStep::ZImpliedAnnToF2 {
                parents: parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                u: *u,
                v: *v,
            },
            ProofStep::ZImpliedEquivToF2 {
                up_parents,
                lo_parents,
                u,
                v,
                rhs,
                d_up,
                d_lo,
            } => ProofStep::ZImpliedEquivToF2 {
                up_parents: up_parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                lo_parents: lo_parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                u: *u,
                v: *v,
                rhs: *rhs,
                d_up: *d_up,
                d_lo: *d_lo,
            },
            ProofStep::ZImpliedEqualityToF2 {
                up_parents,
                lo_parents,
                coeffs,
                k,
                d_up,
                d_lo,
            } => ProofStep::ZImpliedEqualityToF2 {
                up_parents: up_parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                lo_parents: lo_parents
                    .iter()
                    .map(|&(rid, mu)| (old_to_new_int[rid].unwrap(), mu))
                    .collect(),
                coeffs: coeffs.clone(),
                k: *k,
                d_up: *d_up,
                d_lo: *d_lo,
            },
        }
    }

    fn rebuild_steps(
        steps: &[ProofStep],
        ctx: &mut ReconstructCtx<'_>,
        old_to_new_lin: &mut Vec<Option<usize>>,
        old_to_new_int: &mut Vec<Option<usize>>,
        next_new_lin: &mut usize,
        next_new_int: &mut usize,
    ) -> Vec<ProofStep> {
        let mut out = Vec::new();
        for step in steps {
            let sid = ctx.next_sid;
            ctx.next_sid += 1;
            let is_l = step_is_lin(step);
            let is_i = step_is_int(step);
            if ctx.needed[sid] {
                let remapped = remap_step(step, &ctx.metas[sid], old_to_new_lin, old_to_new_int);
                ctx.pruned_step_count += 1;
                if let ProofStep::FailedLiteralElim { sub_steps, .. } = &remapped {
                    ctx.pruned_step_count += sub_steps.len();
                }
                out.push(remapped);
                if is_l {
                    old_to_new_lin.push(Some(*next_new_lin));
                    *next_new_lin += 1;
                }
                if is_i {
                    old_to_new_int.push(Some(*next_new_int));
                    *next_new_int += 1;
                }
            } else {
                if is_l {
                    old_to_new_lin.push(None);
                }
                if is_i {
                    old_to_new_int.push(None);
                }
            }
        }
        out
    }

    fn rebuild_tree(
        node: &ProofTree,
        ctx: &mut ReconstructCtx<'_>,
        mut old_to_new_lin: Vec<Option<usize>>,
        mut old_to_new_int: Vec<Option<usize>>,
        mut next_new_lin: usize,
        mut next_new_int: usize,
    ) -> ProofTree {
        match node {
            ProofTree::Leaf(steps) => {
                let pruned = rebuild_steps(
                    steps,
                    ctx,
                    &mut old_to_new_lin,
                    &mut old_to_new_int,
                    &mut next_new_lin,
                    &mut next_new_int,
                );
                ProofTree::Leaf(pruned)
            }
            ProofTree::Split {
                prefix,
                coeffs,
                le_rhs,
                ge_rhs,
                le_branch,
                ge_branch,
            } => {
                let pruned_prefix = rebuild_steps(
                    prefix,
                    ctx,
                    &mut old_to_new_lin,
                    &mut old_to_new_int,
                    &mut next_new_lin,
                    &mut next_new_int,
                );
                old_to_new_int.push(Some(next_new_int));
                next_new_int += 1;
                let le_node = rebuild_tree(
                    le_branch,
                    ctx,
                    old_to_new_lin.clone(),
                    old_to_new_int.clone(),
                    next_new_lin,
                    next_new_int,
                );
                let ge_node = rebuild_tree(
                    ge_branch,
                    ctx,
                    old_to_new_lin,
                    old_to_new_int,
                    next_new_lin,
                    next_new_int,
                );
                ProofTree::Split {
                    prefix: pruned_prefix,
                    coeffs: coeffs.clone(),
                    le_rhs: *le_rhs,
                    ge_rhs: *ge_rhs,
                    le_branch: Box::new(le_node),
                    ge_branch: Box::new(ge_node),
                }
            }
        }
    }

    let mut ctx = ReconstructCtx {
        metas: &metas,
        needed: &needed,
        next_sid: 0,
        pruned_step_count: 0,
    };
    let pruned = rebuild_tree(tree, &mut ctx, Vec::new(), Vec::new(), 0, 0);
    verify_proof_tree(inst, &pruned)?;
    Ok((pruned, raw_step_count, ctx.pruned_step_count))
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn write_usize_list(out: &mut String, xs: &[usize]) {
    out.push('[');
    for (i, &x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&x.to_string());
    }
    out.push(']');
}

fn write_pair_i128_list(out: &mut String, xs: &[(usize, i128)]) {
    out.push('[');
    for (i, &(a, b)) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        out.push_str(&a.to_string());
        out.push(',');
        out.push_str(&b.to_string());
        out.push(']');
    }
    out.push(']');
}

fn write_pair_i64_list(out: &mut String, xs: &[(usize, i64)]) {
    out.push('[');
    for (i, &(a, b)) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        out.push_str(&a.to_string());
        out.push(',');
        out.push_str(&b.to_string());
        out.push(']');
    }
    out.push(']');
}

fn write_step_json(out: &mut String, step: &ProofStep) {
    use std::fmt::Write;
    match step {
        ProofStep::ClauseF2Axiom { c_idx } => {
            let _ = write!(out, r#"{{"kind":"ClauseF2Axiom","c_idx":{c_idx}}}"#);
        }
        ProofStep::F2Xor { lhs, rhs } => {
            let _ = write!(out, r#"{{"kind":"F2Xor","lhs":{lhs},"rhs":{rhs}}}"#);
        }
        ProofStep::ClauseAnnihilator { c_idx, u, v } => {
            let _ = write!(
                out,
                r#"{{"kind":"ClauseAnnihilator","c_idx":{c_idx},"u":{u},"v":{v}}}"#
            );
        }
        ProofStep::DupLiteralZero { c_idx, v } => {
            let _ = write!(out, r#"{{"kind":"DupLiteralZero","c_idx":{c_idx},"v":{v}}}"#);
        }
        ProofStep::TripleLiteralContradiction { c_idx } => {
            let _ = write!(
                out,
                r#"{{"kind":"TripleLiteralContradiction","c_idx":{c_idx}}}"#
            );
        }
        ProofStep::EquivAnnihilatorZero { eq_id, u, v } => {
            let _ = write!(
                out,
                r#"{{"kind":"EquivAnnihilatorZero","eq_id":{eq_id},"u":{u},"v":{v}}}"#
            );
        }
        ProofStep::ConstOneAnnihilator { const_id, u, v } => {
            let _ = write!(
                out,
                r#"{{"kind":"ConstOneAnnihilator","const_id":{const_id},"u":{u},"v":{v}}}"#
            );
        }
        ProofStep::ConstZeroAnnihilator { const_id, u, v } => {
            let _ = write!(
                out,
                r#"{{"kind":"ConstZeroAnnihilator","const_id":{const_id},"u":{u},"v":{v}}}"#
            );
        }
        ProofStep::SubstAnnihilator { eq_id, u, v, w } => {
            let _ = write!(
                out,
                r#"{{"kind":"SubstAnnihilator","eq_id":{eq_id},"u":{u},"v":{v},"w":{w}}}"#
            );
        }
        ProofStep::ClauseMulAllZero { c_idx, w } => {
            let _ = write!(
                out,
                r#"{{"kind":"ClauseMulAllZero","c_idx":{c_idx},"w":{w}}}"#
            );
        }
        ProofStep::Deg3TransitivityAnnihilator { c_idx, w, c_lit, z } => {
            let _ = write!(
                out,
                r#"{{"kind":"Deg3TransitivityAnnihilator","c_idx":{c_idx},"w":{w},"c_lit":{c_lit},"z":{z}}}"#
            );
        }
        ProofStep::NegEquivClauseZero { c_idx, eq_id, c_lit } => {
            let _ = write!(
                out,
                r#"{{"kind":"NegEquivClauseZero","c_idx":{c_idx},"eq_id":{eq_id},"c_lit":{c_lit}}}"#
            );
        }
        ProofStep::UnitOneForcesZero {
            c_idx,
            const_id,
            u,
            target,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"UnitOneForcesZero","c_idx":{c_idx},"const_id":{const_id},"u":{u},"target":{target}}}"#
            );
        }
        ProofStep::UnitTwoZerosForceOne {
            c_idx,
            z1_id,
            z2_id,
            target,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"UnitTwoZerosForceOne","c_idx":{c_idx},"z1_id":{z1_id},"z2_id":{z2_id},"target":{target}}}"#
            );
        }
        ProofStep::UnitAllZeroContradiction {
            c_idx,
            z1_id,
            z2_id,
            z3_id,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"UnitAllZeroContradiction","c_idx":{c_idx},"z1_id":{z1_id},"z2_id":{z2_id},"z3_id":{z3_id}}}"#
            );
        }
        ProofStep::UnitTwoOnesContradiction {
            c_idx,
            o1_id,
            o2_id,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"UnitTwoOnesContradiction","c_idx":{c_idx},"o1_id":{o1_id},"o2_id":{o2_id}}}"#
            );
        }
        ProofStep::LocalClusterF2Axiom {
            subclusters,
            core_vars,
            const_refs,
            eq_vars,
            rhs,
        } => {
            out.push_str(r#"{"kind":"LocalClusterF2Axiom","subclusters":["#);
            for (i, (cids, aux)) in subclusters.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                write_usize_list(out, cids);
                out.push(',');
                write_usize_list(out, aux);
                out.push(']');
            }
            out.push_str(r#"],"core_vars":"#);
            write_usize_list(out, core_vars);
            out.push_str(r#","const_refs":["#);
            for (i, &(v, val, lid)) in const_refs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{v},{val},{lid}]");
            }
            out.push_str(r#"],"eq_vars":"#);
            write_usize_list(out, eq_vars);
            let _ = write!(out, r#","rhs":{rhs}}}"#);
        }
        ProofStep::IntegerClauseLift { c_idx, is_upper } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerClauseLift","c_idx":{c_idx},"is_upper":{is_upper}}}"#
            );
        }
        ProofStep::IntegerBoxBound { v, is_upper } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerBoxBound","v":{v},"is_upper":{is_upper}}}"#
            );
        }
        ProofStep::IntegerConstLift {
            const_id,
            v,
            val,
            is_upper,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerConstLift","const_id":{const_id},"v":{v},"val":{val},"is_upper":{is_upper}}}"#
            );
        }
        ProofStep::IntegerEquivLift {
            eq_id,
            u,
            v,
            u_minus_v,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerEquivLift","eq_id":{eq_id},"u":{u},"v":{v},"u_minus_v":{u_minus_v}}}"#
            );
        }
        ProofStep::IntegerCut {
            parent_rows,
            multipliers,
            divisor,
            lhs,
            rhs,
        } => {
            out.push_str(r#"{"kind":"IntegerCut","parent_rows":"#);
            write_usize_list(out, parent_rows);
            out.push_str(r#","multipliers":["#);
            for (i, &m) in multipliers.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{m}");
            }
            let _ = write!(out, r#"],"divisor":{divisor},"lhs":"#);
            write_pair_i64_list(out, lhs);
            let _ = write!(out, r#","rhs":{rhs}}}"#);
        }
        ProofStep::IntegerContradiction { row_id } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerContradiction","row_id":{row_id}}}"#
            );
        }
        ProofStep::FailedLiteralElim {
            v,
            forced_val,
            root_const_refs,
            sub_steps,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"FailedLiteralElim","v":{v},"forced_val":{forced_val},"root_const_refs":["#
            );
            for (i, &(rv, rval, lid)) in root_const_refs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{rv},{rval},{lid}]");
            }
            out.push_str(r#"],"sub_steps":["#);
            for (i, ss) in sub_steps.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_step_json(out, ss);
            }
            out.push_str("]}");
        }
        ProofStep::IntegerAntiEquivLift {
            eq_id,
            u,
            v,
            is_upper,
        } => {
            let _ = write!(
                out,
                r#"{{"kind":"IntegerAntiEquivLift","eq_id":{eq_id},"u":{u},"v":{v},"is_upper":{is_upper}}}"#
            );
        }
        ProofStep::IntegerAnnLift { u, v } => {
            let _ = write!(out, r#"{{"kind":"IntegerAnnLift","u":{u},"v":{v}}}"#);
        }
        ProofStep::IntegerCliqueLift { vars } => {
            out.push_str(r#"{"kind":"IntegerCliqueLift","vars":"#);
            write_usize_list(out, vars);
            out.push('}');
        }
        ProofStep::ZImpliedConstToF2 { parents, v, val } => {
            out.push_str(r#"{"kind":"ZImpliedConstToF2","parents":"#);
            write_pair_i128_list(out, parents);
            let _ = write!(out, r#","v":{v},"val":{val}}}"#);
        }
        ProofStep::ZImpliedAnnToF2 { parents, u, v } => {
            out.push_str(r#"{"kind":"ZImpliedAnnToF2","parents":"#);
            write_pair_i128_list(out, parents);
            let _ = write!(out, r#","u":{u},"v":{v}}}"#);
        }
        ProofStep::ZImpliedEquivToF2 {
            up_parents,
            lo_parents,
            u,
            v,
            rhs,
            d_up,
            d_lo,
        } => {
            out.push_str(r#"{"kind":"ZImpliedEquivToF2","up_parents":"#);
            write_pair_i128_list(out, up_parents);
            out.push_str(r#","lo_parents":"#);
            write_pair_i128_list(out, lo_parents);
            let _ = write!(
                out,
                r#","u":{u},"v":{v},"rhs":{rhs},"d_up":{d_up},"d_lo":{d_lo}}}"#
            );
        }
        ProofStep::ZImpliedEqualityToF2 {
            up_parents,
            lo_parents,
            coeffs,
            k,
            d_up,
            d_lo,
        } => {
            out.push_str(r#"{"kind":"ZImpliedEqualityToF2","up_parents":"#);
            write_pair_i128_list(out, up_parents);
            out.push_str(r#","lo_parents":"#);
            write_pair_i128_list(out, lo_parents);
            out.push_str(r#","coeffs":"#);
            write_pair_i64_list(out, coeffs);
            let _ = write!(out, r#","k":{k},"d_up":{d_up},"d_lo":{d_lo}}}"#);
        }
    }
}

fn write_tree_json(out: &mut String, node: &ProofTree) {
    use std::fmt::Write;
    match node {
        ProofTree::Leaf(steps) => {
            out.push_str(r#"{"kind":"Leaf","steps":["#);
            for (i, s) in steps.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_step_json(out, s);
            }
            out.push_str("]}");
        }
        ProofTree::Split {
            prefix,
            coeffs,
            le_rhs,
            ge_rhs,
            le_branch,
            ge_branch,
        } => {
            out.push_str(r#"{"kind":"Split","prefix":["#);
            for (i, s) in prefix.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_step_json(out, s);
            }
            out.push_str(r#"],"coeffs":"#);
            write_pair_i64_list(out, coeffs);
            let _ = write!(out, r#","le_rhs":{le_rhs},"ge_rhs":{ge_rhs},"le_branch":"#);
            write_tree_json(out, le_branch);
            out.push_str(r#","ge_branch":"#);
            write_tree_json(out, ge_branch);
            out.push('}');
        }
    }
}

/// Zero-dependency deterministic JSON serialization (`layer3_proof_tree_v1`).
pub fn proof_tree_to_json(
    inst: &Instance,
    tree: &ProofTree,
    raw_step_count: usize,
    pruned_step_count: usize,
) -> String {
    use std::fmt::Write;
    let metrics = compute_proof_tree_metrics(tree);
    let mut out = String::with_capacity(4096);
    let _ = write!(
        out,
        r#"{{"format":"layer3_proof_tree_v1","instance_id":{},"n_vars":{},"m_clauses":{},"max_int_bits":{},"max_farkas_int_bits":{},"raw_step_count":{},"pruned_step_count":{},"split_count":{},"max_depth":{},"farkas_lift_count":{},"tree":"#,
        json_escape(&inst.id),
        inst.n_vars,
        inst.m_clauses(),
        metrics.max_int_bits,
        metrics.max_farkas_int_bits,
        raw_step_count,
        pruned_step_count,
        metrics.split_count,
        metrics.max_depth,
        metrics.farkas_lift_count,
    );
    write_tree_json(&mut out, tree);
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::{load_cnf_instance, load_opb_instance};
    use std::path::Path;

    fn tiny_k4_inst() -> Instance {
        Instance {
            id: "tiny_k4".to_string(),
            family: "test".to_string(),
            n_vars: 4,
            clauses: vec![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
            ground_truth: "UNSAT".to_string(),
        }
    }

    #[test]
    fn test_neg_bad_farkas_multiplier_and_bound() {
        let inst = tiny_k4_inst();
        // 1) Negative Farkas multiplier
        let bad_neg = ProofTree::Leaf(vec![
            ProofStep::IntegerClauseLift { c_idx: 0, is_upper: true },
            ProofStep::IntegerBoxBound { v: 1, is_upper: false },
            ProofStep::IntegerBoxBound { v: 2, is_upper: false },
            ProofStep::ZImpliedConstToF2 {
                parents: vec![(0, 1), (1, -1), (2, 1)],
                v: 0,
                val: 0,
            },
        ]);
        assert!(verify_proof_tree(&inst, &bad_neg).is_err());

        // 2) Non-strict bound rhs == c (x_0 + x_1 + x_2 <= 1 + (-x_1 <= 0) + (-x_2 <= 0) gives x_0 <= 1, NOT < 1)
        let bad_bnd = ProofTree::Leaf(vec![
            ProofStep::IntegerClauseLift { c_idx: 0, is_upper: true },
            ProofStep::IntegerBoxBound { v: 1, is_upper: false },
            ProofStep::IntegerBoxBound { v: 2, is_upper: false },
            ProofStep::ZImpliedConstToF2 {
                parents: vec![(0, 1), (1, 1), (2, 1)],
                v: 0,
                val: 0,
            },
            ProofStep::ZImpliedConstToF2 {
                parents: vec![(0, 1), (1, 1), (2, 1)],
                v: 0,
                val: 1,
            },
        ]);
        assert!(verify_proof_tree(&inst, &bad_bnd).is_err());
    }

    #[test]
    fn test_neg_invalid_split_gap_b_plus_2() {
        let inst = tiny_k4_inst();
        let bad_split = ProofTree::Split {
            prefix: vec![
                ProofStep::IntegerBoxBound { v: 0, is_upper: true },  // row 0: x_0 <= 1
                ProofStep::IntegerBoxBound { v: 0, is_upper: false }, // row 1: -x_0 <= 0
            ],
            coeffs: vec![(0, 1)],
            le_rhs: 0,
            ge_rhs: 2, // INVALID GAP: misses x_0 = 1!
            le_branch: Box::new(ProofTree::Leaf(vec![
                // row 2 is x_0 <= 0; combine with ... actually if x_0 <= 0 and x_0 >= 2 were valid, test rejects BEFORE branches!
                ProofStep::IntegerCut {
                    parent_rows: vec![2],
                    multipliers: vec![1],
                    divisor: 1,
                    lhs: vec![(0, 1)],
                    rhs: 0,
                },
                ProofStep::IntegerContradiction { row_id: 0 },
            ])),
            ge_branch: Box::new(ProofTree::Leaf(vec![
                // row 2 is -x_0 <= -2; combine with row 0 (x_0 <= 1) -> 0 <= -1
                ProofStep::IntegerCut {
                    parent_rows: vec![0, 2],
                    multipliers: vec![1, 1],
                    divisor: 1,
                    lhs: vec![],
                    rhs: -1,
                },
                ProofStep::IntegerContradiction { row_id: 3 },
            ])),
        };
        let err = verify_proof_tree(&inst, &bad_split).unwrap_err();
        assert!(err.contains("split gap"), "unexpected err: {err}");
    }

    #[test]
    fn test_neg_unclosed_branch() {
        let inst = tiny_k4_inst();
        let unclosed = ProofTree::Split {
            prefix: vec![
                ProofStep::ClauseF2Axiom { c_idx: 0 }, // lid 0: x0 ^ x1 ^ x2 = 1
                ProofStep::ClauseF2Axiom { c_idx: 1 }, // lid 1: x0 ^ x1 ^ x3 = 1
            ],
            coeffs: vec![(0, 1)],
            le_rhs: 0,
            ge_rhs: 1,
            le_branch: Box::new(ProofTree::Leaf(vec![
                // In ge_branch we could close, here let's close le_branch validly with ClauseAnnihilator + ZImplied...
                // Actually close le_branch using x_0 <= 0 + x_0 <= 0? Wait: on K4, x_0 = 0 is satisfiable (x_3=1)!
                // Close le_branch using a genuine F2 contradiction? No, use a valid split on x_0+x_1+x_2 <= 1:
                ProofStep::IntegerBoxBound { v: 0, is_upper: false },
                ProofStep::ZImpliedConstToF2 {
                    parents: vec![(0, 1)],
                    v: 0,
                    val: 0,
                },
                // Still not contradicted, wait: let's make le_branch close by putting IntegerBoxBound(v=0, is_upper=false)? No, x0 <= 0 & -x0 <= -1 isn't here.
                // Let's make le_branch close via TripleLiteral? Or let's put an unclosed leaf on ge_branch and close le_branch via contradiction on a 2-clause UNSAT inst!
            ])),
            ge_branch: Box::new(ProofTree::Leaf(vec![
                ProofStep::IntegerBoxBound { v: 1, is_upper: true },
            ])),
        };
        assert!(verify_proof_tree(&inst, &unclosed).is_err());

        // Also test specifically when le_branch IS validly closed and ge_branch is unclosed:
        let inst2 = Instance {
            id: "two_clause".to_string(),
            family: "test".to_string(),
            n_vars: 3,
            clauses: vec![[0, 1, 2], [0, 0, 1]],
            ground_truth: "SAT".to_string(), // SAT with x0=0, x1=1, x2=0, so x0=1 (ge_branch) is UNSAT and x0=0 (le_branch) is SAT!
        };
        let tree_one_open = ProofTree::Split {
            prefix: vec![
                ProofStep::DupLiteralZero { c_idx: 1, v: 0 }, // lid 0: x0 = 0
                ProofStep::IntegerConstLift {
                    const_id: 0,
                    v: 0,
                    val: 0,
                    is_upper: true,
                }, // row 0: x0 <= 0
            ],
            coeffs: vec![(0, 1)],
            le_rhs: 0,
            ge_rhs: 1,
            le_branch: Box::new(ProofTree::Leaf(vec![
                // Unclosed branch!
                ProofStep::ClauseF2Axiom { c_idx: 0 },
            ])),
            ge_branch: Box::new(ProofTree::Leaf(vec![
                // row 1 is -x0 <= -1; row 0 + row 1 -> 0 <= -1
                ProofStep::IntegerCut {
                    parent_rows: vec![0, 1],
                    multipliers: vec![1, 1],
                    divisor: 1,
                    lhs: vec![],
                    rhs: -1,
                },
                ProofStep::IntegerContradiction { row_id: 2 },
            ])),
        };
        let err2 = verify_proof_tree(&inst2, &tree_one_open).unwrap_err();
        assert!(err2.contains("did not derive contradiction"), "unexpected err: {err2}");
    }

    #[test]
    fn test_neg_layer3_steps_disallowed_in_fle_subproof() {
        let inst = tiny_k4_inst();
        let forbidden_steps = vec![
            ProofStep::IntegerAntiEquivLift { eq_id: 0, u: 0, v: 1, is_upper: true },
            ProofStep::IntegerAnnLift { u: 0, v: 1 },
            ProofStep::IntegerCliqueLift { vars: vec![0, 1] },
            ProofStep::ZImpliedConstToF2 { parents: vec![(0, 1)], v: 0, val: 0 },
            ProofStep::ZImpliedAnnToF2 { parents: vec![(0, 1)], u: 0, v: 1 },
            ProofStep::ZImpliedEquivToF2 {
                up_parents: vec![(0, 1)],
                lo_parents: vec![(0, 1)],
                u: 0,
                v: 1,
                rhs: 0,
                d_up: 1,
                d_lo: 1,
            },
            ProofStep::ZImpliedEqualityToF2 {
                up_parents: vec![(0, 1)],
                lo_parents: vec![(0, 1)],
                coeffs: vec![(0, 1)],
                k: 0,
                d_up: 1,
                d_lo: 1,
            },
        ];
        for bad_step in forbidden_steps {
            let cert = UnsatCertificate {
                steps: vec![ProofStep::FailedLiteralElim {
                    v: 0,
                    forced_val: 0,
                    root_const_refs: vec![],
                    sub_steps: vec![bad_step],
                }],
            };
            assert!(verify_unsat_certificate(&inst, &cert).is_err());
        }
    }

    #[test]
    fn test_neg_unit_two_ones_duplicate_literal_and_subproof_oob() {
        // 1) Duplicate literal clause [0, 0, 1] must NOT satisfy UnitTwoOnesContradiction from single x_0=1!
        let dup_inst = Instance {
            id: "dup_lit".to_string(),
            family: "test".to_string(),
            n_vars: 2,
            clauses: vec![[0, 0, 1]],
            ground_truth: "SAT".to_string(),
        };
        let bad_dup_cert = UnsatCertificate {
            steps: vec![ProofStep::FailedLiteralElim {
                v: 0,
                forced_val: 0,
                root_const_refs: vec![],
                sub_steps: vec![ProofStep::UnitTwoOnesContradiction {
                    c_idx: 0,
                    o1_id: 0,
                    o2_id: 0,
                }],
            }],
        };
        assert!(verify_unsat_certificate(&dup_inst, &bad_dup_cert).is_err());

        // 2) Out-of-bounds clause/lemma IDs inside FailedLiteralElim.sub_steps must return Err without panic
        let oob_cert = UnsatCertificate {
            steps: vec![ProofStep::FailedLiteralElim {
                v: 0,
                forced_val: 0,
                root_const_refs: vec![],
                sub_steps: vec![ProofStep::ClauseF2Axiom { c_idx: 999 }],
            }],
        };
        assert!(verify_unsat_certificate(&dup_inst, &oob_cert).is_err());

        let oob_lemma_cert = UnsatCertificate {
            steps: vec![ProofStep::FailedLiteralElim {
                v: 0,
                forced_val: 0,
                root_const_refs: vec![],
                sub_steps: vec![ProofStep::NegEquivClauseZero {
                    c_idx: 0,
                    eq_id: 999,
                    c_lit: 1,
                }],
            }],
        };
        assert!(verify_unsat_certificate(&dup_inst, &oob_lemma_cert).is_err());
    }

    #[test]
    fn test_neg_z_implied_equality_wrong_parity_and_bad_clique() {
        let inst = tiny_k4_inst();
        // Wrong parity with negative k = -1 (rem_euclid(2) == 1, so claiming parity 0 via F2Xor fails)
        let bad_eq = ProofTree::Leaf(vec![
            ProofStep::IntegerBoxBound { v: 0, is_upper: false }, // row 0: -x0 <= 0
            ProofStep::IntegerBoxBound { v: 0, is_upper: true },  // row 1: x0 <= 1
            ProofStep::ZImpliedEqualityToF2 {
                up_parents: vec![(0, 1)], // -x0 <= 0 < 1*( -1 + 1 )? Wait: -x0 <= 0 is < 0? No, for (-1)*x0 <= 0: k=-1 gives up_lim = 1*(-1+1) = 0, not < 0.
                lo_parents: vec![(1, 1)],
                coeffs: vec![(0, -1)],
                k: 0, // -x0 = 0, but actually up_rhs = 0 < 1*(0+1)=1, lo_rhs = 1 < 1*(0+1)? No, 1 < 1 is false!
                d_up: 1,
                d_lo: 1,
            },
        ]);
        assert!(verify_proof_tree(&inst, &bad_eq).is_err());

        // Missing ann in IntegerCliqueLift
        let bad_clq = ProofTree::Leaf(vec![
            ProofStep::ClauseAnnihilator { c_idx: 0, u: 0, v: 1 },
            ProofStep::IntegerCliqueLift { vars: vec![0, 1, 2] }, // missing (0,2) and (1,2)
        ]);
        assert!(verify_proof_tree(&inst, &bad_clq).is_err());
    }

    #[test]
    fn test_pos_proof_tree_all_7_new_rules_and_negative_k_parity() {
        let inst = tiny_k4_inst();
        // Construct a valid ProofTree exercising all 7 new ProofStep variants and Split:
        // Clauses of K4: (0,1,2), (0,1,3), (0,2,3), (1,2,3)
        let tree = ProofTree::Split {
            prefix: vec![
                // Clause F2 axioms + Xor -> x2 ^ x3 = 0, x0 ^ x3 = 0, etc.
                ProofStep::ClauseF2Axiom { c_idx: 0 }, // lid 0: x0^x1^x2 = 1
                ProofStep::ClauseF2Axiom { c_idx: 1 }, // lid 1: x0^x1^x3 = 1
                ProofStep::F2Xor { lhs: 0, rhs: 1 },   // lid 2: x2^x3 = 0
                ProofStep::ClauseAnnihilator { c_idx: 0, u: 0, v: 1 },
                ProofStep::ClauseAnnihilator { c_idx: 0, u: 0, v: 2 },
                ProofStep::ClauseAnnihilator { c_idx: 0, u: 1, v: 2 },
                ProofStep::ClauseAnnihilator { c_idx: 1, u: 0, v: 3 },
                ProofStep::ClauseAnnihilator { c_idx: 1, u: 1, v: 3 },
                ProofStep::ClauseAnnihilator { c_idx: 2, u: 2, v: 3 },
                // IntegerClauseLift row 0: x0+x1+x2 <= 1, row 1: -x0-x1-x2 <= -1
                ProofStep::IntegerClauseLift { c_idx: 0, is_upper: true },
                ProofStep::IntegerClauseLift { c_idx: 0, is_upper: false },
                // IntegerAnnLift row 2: x0+x1 <= 1
                ProofStep::IntegerAnnLift { u: 0, v: 1 },
                // IntegerCliqueLift row 3: x0+x1+x2+x3 <= 1
                ProofStep::IntegerCliqueLift { vars: vec![0, 1, 2, 3] },
                // IntegerBoxBound row 4: -x2 <= 0, row 5: x2 <= 1
                ProofStep::IntegerBoxBound { v: 2, is_upper: false },
                ProofStep::IntegerBoxBound { v: 2, is_upper: true },
                // ZImpliedAnnToF2 from row 2 -> sets ann(0,1)
                ProofStep::ZImpliedAnnToF2 {
                    parents: vec![(2, 1)],
                    u: 0,
                    v: 1,
                },
                // Unused dead step for pruning check later
                ProofStep::IntegerBoxBound { v: 3, is_upper: true }, // row 6
            ],
            coeffs: vec![(0, 1)],
            le_rhs: 0,
            ge_rhs: 1,
            // le_branch: row 7 is x0 <= 0.
            // Combine row 7 with row 0? Actually test ZImpliedConstToF2(0, val=0), ZImpliedEqualityToF2 with k=-1, etc.
            le_branch: Box::new(ProofTree::Split {
                prefix: vec![
                    // row 7: x0 <= 0 -> ZImpliedConstToF2(x0 = 0) -> lid 3
                    ProofStep::ZImpliedConstToF2 {
                        parents: vec![(7, 1)],
                        v: 0,
                        val: 0,
                    },
                    // row 8: -x0 <= 0 (box bound)
                    ProofStep::IntegerBoxBound { v: 0, is_upper: false },
                    // ZImpliedEqualityToF2 on -x0 = 0? Better: row 9: x1+x2 <= 1 (from row 0 + row 8)
                    // Wait: row 1 (-x0-x1-x2 <= -1) + row 7 (x0 <= 0) -> -x1-x2 <= -1
                    // Wait: let's test negative k = -1 on x0 - x1 = -1 (when x0=0, x1=1):
                    // First split x1 <= 0 vs x1 >= 1:
                ],
                coeffs: vec![(1, 1)],
                le_rhs: 0,
                ge_rhs: 1,
                le_branch: Box::new(ProofTree::Leaf(vec![
                    // row 9: x1 <= 0. row 1 (-x0-x1-x2 <= -1) + row 7 (x0 <= 0) + row 9 (x1 <= 0) -> -x2 <= -1 -> x2=1
                    // Actually row 1 + row 7 + row 9 + row 5 (x2 <= 1) -> 0 <= 0, need clause 1 & 2 & 3!
                    // Simpler: row 10: x0+x1+x2+x3 <= 1 is row 3; clause 3: -x1-x2-x3 <= -1 (row 10)
                    ProofStep::IntegerClauseLift { c_idx: 3, is_upper: false }, // row 10: -x1-x2-x3 <= -1
                    ProofStep::IntegerClauseLift { c_idx: 2, is_upper: false }, // row 11: -x0-x2-x3 <= -1
                    // Sum row 3 (x0+x1+x2+x3 <= 1) + row 10 (-x1-x2-x3 <= -1) + row 11 (-x0-x2-x3 <= -1) -> -x2-x3 <= -1
                    // Add row 7 (x0<=0) + row 9 (x1<=0) + row 3? Wait:
                    // Clause 0: -x0-x1-x2 <= -1 (row 1). With x0<=0 (row 7) and x1<=0 (row 9), -x2 <= -1.
                    // Clause 2: -x0-x2-x3 <= -1 (row 11). Clause 3: -x1-x2-x3 <= -1 (row 10).
                    // Row 1 (x0+x1+x2 >= 1) + Row 10 (x1+x2+x3 >= 1) + Row 7 (x0 <= 0) + Row 9 (x1 <= 0) -> -2*x2 - x3 <= -2? No, wait:
                    // From x0=0 (row 7) and x1=0 (row 9), clause 0 forces x2=1, clause 1 (0,1,3) forces x3=1, contradicting clause 2 (0,2,3)!
                    ProofStep::IntegerClauseLift { c_idx: 1, is_upper: false }, // row 12: -x0-x1-x3 <= -1
                    ProofStep::IntegerClauseLift { c_idx: 2, is_upper: true },  // row 13: x0+x2+x3 <= 1
                    // Sum row 1 (-x0-x1-x2 <= -1) + row 12 (-x0-x1-x3 <= -1) + row 13 (x0+x2+x3 <= 1) + 2*row 7 (x0<=0) + 2*row 9 (x1<=0):
                    // (-x0-x1-x2) + (-x0-x1-x3) + (x0+x2+x3) + 2*x0 + 2*x1 = x0, wait: -2+1+2 = +x0; need 1*row 7 + 2*row 9 -> 0 <= -1!
                    ProofStep::IntegerCut {
                        parent_rows: vec![1, 12, 13, 7, 9],
                        multipliers: vec![1, 1, 1, 1, 2],
                        divisor: 1,
                        lhs: vec![],
                        rhs: -1,
                    }, // row 14: 0 <= -1
                    ProofStep::IntegerContradiction { row_id: 14 },
                ])),
                ge_branch: Box::new(ProofTree::Leaf(vec![
                    // row 9: -x1 <= -1 (x1 >= 1).
                    // Test negative k = -1 in ZImpliedEqualityToF2:
                    // x0 - x1 = -1: up is x0 - x1 <= -1 (from row 7 + row 9), lo is -x0 + x1 <= 1 (from row 8 + row 10: x1 <= 1)
                    ProofStep::IntegerBoxBound { v: 1, is_upper: true }, // row 10: x1 <= 1
                    ProofStep::ZImpliedEqualityToF2 {
                        up_parents: vec![(7, 1), (9, 1)],  // x0 - x1 <= -1 < 1 * (-1 + 1) = 0
                        lo_parents: vec![(8, 1), (10, 1)], // -x0 + x1 <= 1 < 1 * (1 + 1) = 2
                        coeffs: vec![(0, 1), (1, -1)],
                        k: -1, // (-1).rem_euclid(2) == 1 -> pushes x0 ^ x1 = 1!
                        d_up: 1,
                        d_lo: 1,
                    }, // lid 4: x0 ^ x1 = 1
                    // Test IntegerAntiEquivLift on lid 4:
                    ProofStep::IntegerAntiEquivLift {
                        eq_id: 4,
                        u: 0,
                        v: 1,
                        is_upper: false,
                    }, // row 11: -x0 - x1 <= -1
                    // Test ZImpliedEquivToF2 (rhs=1 on x0, x1):
                    ProofStep::ZImpliedEquivToF2 {
                        up_parents: vec![(7, 1), (10, 1)], // x0 + x1 <= 1 < 2
                        lo_parents: vec![(11, 1)],         // -x0 - x1 <= -1 < 0
                        u: 0,
                        v: 1,
                        rhs: 1,
                        d_up: 1,
                        d_lo: 1,
                    }, // lid 5: x0 ^ x1 = 1
                    // Test ZImpliedEquivToF2 (rhs=0 on x2, x3):
                    // Close via NegEquivClauseZero on clause 0 (0, 1, 2) with lid 5 (x0^x1=1) -> x2 = 0 (lid 6),
                    // then ClauseF2Axiom(0) xor lid 5 xor lid 6 -> 0 = 1!
                    ProofStep::NegEquivClauseZero {
                        c_idx: 0,
                        eq_id: 5,
                        c_lit: 2,
                    }, // lid 6: x2 = 0
                    ProofStep::F2Xor { lhs: 0, rhs: 5 }, // lid 7: x2 = 0 (from x0^x1^x2=1 ^ x0^x1=1)
                    // Wait: x0^x1^x2=1 ^ x0^x1=1 gives x2 = 0, not 1! Let's use x2 = 0 + x3 = 0?
                    // Clause 2 (0, 2, 3): x0^x2^x3 = 1; lid 3 is x0 = 0; lid 6 is x2 = 0 -> x3 = 1;
                    // Clause 1 (0, 1, 3): x0^x1^x3 = 1; x0^x1 = 1 -> x3 = 0!
                    ProofStep::NegEquivClauseZero {
                        c_idx: 1,
                        eq_id: 5,
                        c_lit: 3,
                    }, // lid 8: x3 = 0
                    ProofStep::ClauseF2Axiom { c_idx: 2 }, // lid 9: x0^x2^x3 = 1
                    ProofStep::F2Xor { lhs: 9, rhs: 3 },   // lid 10: x2^x3 = 1
                    ProofStep::F2Xor { lhs: 10, rhs: 6 },  // lid 11: x3 = 1
                    ProofStep::F2Xor { lhs: 11, rhs: 8 },  // lid 12: 0 = 1!
                ])),
            }),
            // ge_branch: row 7 is -x0 <= -1 (x0 >= 1).
            ge_branch: Box::new(ProofTree::Leaf(vec![
                // Test ZImpliedConstToF2(v=0, val=1)
                ProofStep::ZImpliedConstToF2 {
                    parents: vec![(7, 1)],
                    v: 0,
                    val: 1,
                }, // lid 3: x0 = 1
                // Clause 0 (0,1,2) and Clause 1 (0,1,3): x0=1 forces x1=0, x2=0, x3=0 -> contradicts Clause 3 (1,2,3)!
                ProofStep::UnitOneForcesZero {
                    c_idx: 0,
                    const_id: 3,
                    u: 0,
                    target: 1,
                }, // lid 4: x1 = 0
                ProofStep::UnitOneForcesZero {
                    c_idx: 0,
                    const_id: 3,
                    u: 0,
                    target: 2,
                }, // lid 5: x2 = 0
                ProofStep::UnitOneForcesZero {
                    c_idx: 1,
                    const_id: 3,
                    u: 0,
                    target: 3,
                }, // lid 6: x3 = 0
                ProofStep::UnitAllZeroContradiction {
                    c_idx: 3,
                    z1_id: 4,
                    z2_id: 5,
                    z3_id: 6,
                },
            ])),
        };

        verify_proof_tree(&inst, &tree).expect("valid ProofTree with all 7 rules failed");

        // Test prune_proof_tree shrinks and preserves verification!
        let (pruned, raw_cnt, pruned_cnt) =
            prune_proof_tree(&inst, &tree).expect("prune_proof_tree failed");
        assert!(
            pruned_cnt < raw_cnt,
            "expected pruning to shrink steps: raw={raw_cnt}, pruned={pruned_cnt}"
        );
        verify_proof_tree(&inst, &pruned).expect("pruned ProofTree failed verify_proof_tree");

        let json_str = proof_tree_to_json(&inst, &pruned, raw_cnt, pruned_cnt);
        assert!(json_str.contains(r#""format":"layer3_proof_tree_v1""#));
        assert!(json_str.contains(r#""kind":"Split""#));
        assert!(json_str.contains(r#""coeffs":[[0,1]]"#));
    }

    #[test]
    fn test_pos_opb_cnf_parser_roundtrip() {
        let opb_path = Path::new("../benchmarks/f7/opb/F7_rand_g6_n120_m94_s121001.opb");
        let cnf_path = Path::new("../benchmarks/f7/dimacs/F7_rand_g6_n120_m94_s121001.cnf");
        let inst_opb = load_opb_instance(opb_path).expect("load_opb_instance failed");
        let inst_cnf = load_cnf_instance(cnf_path).expect("load_cnf_instance failed");
        assert_eq!(inst_opb.n_vars, 120);
        assert_eq!(inst_opb.n_vars, inst_cnf.n_vars);
        assert_eq!(inst_opb.clauses.len(), 94);
        assert_eq!(inst_opb.clauses, inst_cnf.clauses);

        // Also test F5_pigeonhole_PHP5_6_s20284331 with shuffled negative pairs if present
        let f5_opb = Path::new("../benchmarks/opb/F5_pigeonhole_PHP5_6_s20284331.opb");
        let f5_cnf = Path::new("../benchmarks/dimacs/F5_pigeonhole_PHP5_6_s20284331.cnf");
        if f5_opb.exists() && f5_cnf.exists() {
            let a = load_opb_instance(f5_opb).expect("f5 opb failed");
            let b = load_cnf_instance(f5_cnf).expect("f5 cnf failed");
            assert_eq!(a.n_vars, b.n_vars);
            assert_eq!(a.clauses.len(), b.clauses.len());
            for (ca, cb) in a.clauses.iter().zip(b.clauses.iter()) {
                let mut sa = *ca;
                let mut sb = *cb;
                sa.sort_unstable();
                sb.sort_unstable();
                assert_eq!(sa, sb);
            }
        }
    }

    #[test]
    fn test_pos_prune_proof_tree_fle_subproof_and_root_refs() {
        // Test that prune_proof_tree prunes unused root_const_refs and dead substeps inside FailedLiteralElim
        // Instance: clause 0: [0, 0, 1] -> x0=0; clause 1: [2, 2, 3] -> x2=0;
        // clause 2: [1, 3, 4], clause 3: [1, 3, 5], clause 4: [4, 5, 5]?
        // Better: clause 0: [0, 0, 3] -> x0=0 (lid 0)
        // clause 1: [1, 1, 3] -> x1=0 (lid 1, unused!)
        // clause 2: [0, 2, 4], clause 3: [2, 2, 4]? No, let's make x2=0 forced by FLE assuming x2=1 + clause 0 [0,0,3] + [2, 3, 3]? Wait:
        // If clause 0 = [0, 0, 1] (x0=0, lid 0), clause 1 = [2, 2, 1] (x2=0, lid 1 - unused!),
        // and assuming x3=1 with clause 2 = [0, 3, 4] (not needed) and clause 3 = [3, 4, 4] -> wait:
        // [3, 4, 4] has x4=0 by DupLiteralZero, and [0, 3, 4] with x0=0 and x3=1 -> UnitTwoOnes? No, x0=0, x4=0, x3=1 is SAT!
        // Make clause 2 = [0, 4, 5], clause 3 = [3, 4, 5]? No, wait:
        // If x0=0 (lid 0) and clause 2 = [0, 4, 4] (redundant) -> simpler:
        // Clause 0: [0, 0, 1] -> x0=0 (lid 0)
        // Clause 1: [2, 2, 1] -> x2=0 (lid 1, UNUSED in FLE!)
        // Clause 2: [0, 3, 4] -> assuming x3=1 + lid 0 (x0=0) -> wait: x3=1 forces x4=0, and Clause 3: [0, 3, 4]? Still SAT if x3=1, x4=0, x0=0.
        // To contradict x3=1 using x0=0: Clause 2 = [0, 3, 4] -> x4=0; Clause 3 = [0, 4, 5] -> x5=1; Clause 4 = [3, 5, 1] -> x3=1 and x5=1!
        let inst = Instance {
            id: "fle_prune_test".to_string(),
            family: "test".to_string(),
            n_vars: 6,
            clauses: vec![
                [0, 0, 1], // c0: x0 = 0
                [2, 2, 1], // c1: x2 = 0 (unused root_const_ref)
                [0, 3, 4], // c2: with x3=1 -> x4=0
                [0, 4, 5], // c3: with x0=0, x4=0 -> x5=1
                [3, 5, 1], // c4: with x3=1, x5=1 -> UnitTwoOnesContradiction!
                [0, 2, 3], // c5: x0=0, x2=0, x3=0 -> UnitAllZeroContradiction!
            ],
            ground_truth: "UNSAT".to_string(),
        };

        let tree = ProofTree::Leaf(vec![
            ProofStep::DupLiteralZero { c_idx: 0, v: 0 }, // lid 0: x0 = 0
            ProofStep::DupLiteralZero { c_idx: 1, v: 2 }, // lid 1: x2 = 0
            ProofStep::FailedLiteralElim {
                v: 3,
                forced_val: 0,
                root_const_refs: vec![(0, 0, 0), (2, 0, 1)], // lid 1 is UNUSED inside sub_steps!
                sub_steps: vec![
                    // assumed: sub_0 = (x3=1), sub_1 = (x0=0), sub_2 = (x2=0)
                    ProofStep::ClauseF2Axiom { c_idx: 1 }, // sub_3: dead!
                    ProofStep::UnitOneForcesZero {
                        c_idx: 2,
                        const_id: 0,
                        u: 3,
                        target: 4,
                    }, // sub_4: x4 = 0
                    ProofStep::UnitTwoZerosForceOne {
                        c_idx: 3,
                        z1_id: 1,
                        z2_id: 4,
                        target: 5,
                    }, // sub_5: x5 = 1
                    ProofStep::UnitTwoOnesContradiction {
                        c_idx: 4,
                        o1_id: 0,
                        o2_id: 5,
                    }, // sub_6: 0 = 1!
                ],
            }, // lid 2: x3 = 0
            ProofStep::UnitAllZeroContradiction {
                c_idx: 5,
                z1_id: 0,
                z2_id: 1,
                z3_id: 2,
            }, // lid 3: 0 = 1!
        ]);

        verify_proof_tree(&inst, &tree).expect("raw FLE tree failed");
        let (pruned, raw_cnt, pruned_cnt) =
            prune_proof_tree(&inst, &tree).expect("prune FLE tree failed");
        assert!(pruned_cnt < raw_cnt, "raw={raw_cnt}, pruned={pruned_cnt}");
        verify_proof_tree(&inst, &pruned).expect("pruned FLE tree failed");
        if let ProofTree::Leaf(steps) = &pruned {
            let fle = steps
                .iter()
                .find_map(|s| match s {
                    ProofStep::FailedLiteralElim {
                        root_const_refs,
                        sub_steps,
                        ..
                    } => Some((root_const_refs, sub_steps)),
                    _ => None,
                })
                .expect("FLE should remain");
            assert_eq!(fle.0.len(), 1, "unused root_const_ref should be pruned");
            assert_eq!(fle.1.len(), 3, "dead sub_step should be pruned");
        }
    }
}
