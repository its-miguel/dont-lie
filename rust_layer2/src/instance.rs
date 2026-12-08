//! Core Monotone 1-in-3 SAT instance and flat CSR incidence representation.

use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

#[derive(Clone, Debug)]
pub struct Instance {
    pub id: String,
    pub family: String,
    pub n_vars: usize,
    pub clauses: Vec<[usize; 3]>,
    pub ground_truth: String, // "SAT", "UNSAT", or "UNKNOWN"
}

impl Instance {
    pub fn m_clauses(&self) -> usize {
        self.clauses.len()
    }
}

/// Flat CSR variable-to-clause incidence structure for zero-allocation traversal.
#[derive(Clone, Debug)]
pub struct Incidence {
    pub n_vars: usize,
    pub m_clauses: usize,
    /// For each variable v, slice bounds into `var_clauses` are `var_offsets[v]..var_offsets[v+1]`.
    pub var_offsets: Vec<usize>,
    /// Pairs of (clause_idx, multiplicity in clause).
    pub var_clauses: Vec<(usize, u8)>,
    /// Variable degree (total literal occurrences).
    pub degrees: Vec<u32>,
}

impl Incidence {
    pub fn build(inst: &Instance) -> Self {
        let n = inst.n_vars;
        let m = inst.clauses.len();
        let mut counts = vec![0usize; n];
        let mut degrees = vec![0u32; n];

        for &[a, b, c] in &inst.clauses {
            degrees[a] += 1;
            degrees[b] += 1;
            degrees[c] += 1;
            counts[a] += 1;
            if b != a {
                counts[b] += 1;
            }
            if c != a && c != b {
                counts[c] += 1;
            }
        }

        let mut var_offsets = vec![0usize; n + 1];
        for v in 0..n {
            var_offsets[v + 1] = var_offsets[v] + counts[v];
        }

        let total_entries = var_offsets[n];
        let mut var_clauses = vec![(0usize, 0u8); total_entries];
        let mut cursor = var_offsets[..n].to_vec();

        for (c_idx, &[a, b, c]) in inst.clauses.iter().enumerate() {
            if a == b && b == c {
                let pos = cursor[a];
                var_clauses[pos] = (c_idx, 3);
                cursor[a] += 1;
            } else if a == b {
                var_clauses[cursor[a]] = (c_idx, 2);
                cursor[a] += 1;
                var_clauses[cursor[c]] = (c_idx, 1);
                cursor[c] += 1;
            } else if a == c {
                var_clauses[cursor[a]] = (c_idx, 2);
                cursor[a] += 1;
                var_clauses[cursor[b]] = (c_idx, 1);
                cursor[b] += 1;
            } else if b == c {
                var_clauses[cursor[a]] = (c_idx, 1);
                cursor[a] += 1;
                var_clauses[cursor[b]] = (c_idx, 2);
                cursor[b] += 1;
            } else {
                var_clauses[cursor[a]] = (c_idx, 1);
                cursor[a] += 1;
                var_clauses[cursor[b]] = (c_idx, 1);
                cursor[b] += 1;
                var_clauses[cursor[c]] = (c_idx, 1);
                cursor[c] += 1;
            }
        }

        Self {
            n_vars: n,
            m_clauses: m,
            var_offsets,
            var_clauses,
            degrees,
        }
    }

    #[inline]
    pub fn clauses_of(&self, v: usize) -> &[(usize, u8)] {
        &self.var_clauses[self.var_offsets[v]..self.var_offsets[v + 1]]
    }
}

/// Load exported Python parity suite (`fixtures/python_suite_140.txt`).
pub fn load_parity_suite(path: &Path) -> std::io::Result<Vec<Instance>> {
    let file = File::open(path)?;
    let mut lines = BufReader::new(file).lines();
    let count: usize = lines
        .next()
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::UnexpectedEof, "empty fixture"))??
        .trim()
        .parse()
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    let mut instances = Vec::with_capacity(count);
    for _ in 0..count {
        let header = lines
            .next()
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::UnexpectedEof, "missing header"))??;
        let parts: Vec<&str> = header.split_whitespace().collect();
        if parts.len() != 5 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("bad header: {header}"),
            ));
        }
        let id = parts[0].to_string();
        let family = parts[1].to_string();
        let n_vars: usize = parts[2].parse().unwrap();
        let m_clauses: usize = parts[3].parse().unwrap();
        let ground_truth = parts[4].to_string();

        let mut clauses = Vec::with_capacity(m_clauses);
        for _ in 0..m_clauses {
            let cl = lines
                .next()
                .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::UnexpectedEof, "missing clause"))??;
            let nums: Vec<usize> = cl
                .split_whitespace()
                .map(|s| s.parse::<usize>().unwrap())
                .collect();
            clauses.push([nums[0], nums[1], nums[2]]);
        }
        instances.push(Instance {
            id,
            family,
            n_vars,
            clauses,
            ground_truth,
        });
    }
    Ok(instances)
}

/// Load a 1-based OPB Monotone 1-in-3 SAT file (`+c xk ... = 1 ;`).
pub fn load_opb_instance(path: &Path) -> Result<Instance, String> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read OPB {}: {e}", path.display()))?;
    let mut expected_n: Option<usize> = None;
    let mut expected_m: Option<usize> = None;
    let mut max_var_idx: usize = 0;
    let mut clauses: Vec<[usize; 3]> = Vec::new();

    for (line_no, raw_line) in content.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('*') {
            let tokens: Vec<&str> = line.split_whitespace().collect();
            let mut i = 0usize;
            while i + 1 < tokens.len() {
                if tokens[i] == "#variable=" {
                    expected_n = Some(
                        tokens[i + 1]
                            .parse::<usize>()
                            .map_err(|e| format!("OPB line {}: bad #variable=: {e}", line_no + 1))?,
                    );
                    i += 2;
                } else if tokens[i] == "#constraint=" {
                    expected_m = Some(
                        tokens[i + 1]
                            .parse::<usize>()
                            .map_err(|e| format!("OPB line {}: bad #constraint=: {e}", line_no + 1))?,
                    );
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        let Some(semi_pos) = line.find(';') else {
            return Err(format!("OPB line {}: missing trailing ';'", line_no + 1));
        };
        if !line[semi_pos + 1..].trim().is_empty() {
            return Err(format!(
                "OPB line {}: unexpected trailing tokens after ';'",
                line_no + 1
            ));
        }
        let body = line[..semi_pos].trim();
        let parts: Vec<&str> = body.split('=').collect();
        if parts.len() != 2 {
            return Err(format!(
                "OPB line {}: expected single '=' constraint",
                line_no + 1
            ));
        }
        let rhs_val: i64 = parts[1]
            .trim()
            .parse()
            .map_err(|e| format!("OPB line {}: bad RHS: {e}", line_no + 1))?;
        if rhs_val != 1 {
            return Err(format!(
                "OPB line {}: expected RHS = 1 for 1-in-3 constraint, got {rhs_val}",
                line_no + 1
            ));
        }

        let lhs_tokens: Vec<&str> = parts[0].split_whitespace().collect();
        if lhs_tokens.is_empty() || lhs_tokens.len() % 2 != 0 {
            return Err(format!(
                "OPB line {}: malformed LHS coeff/var pairs",
                line_no + 1
            ));
        }
        let mut lits: Vec<usize> = Vec::with_capacity(3);
        for pair in lhs_tokens.chunks(2) {
            let coeff: i64 = pair[0]
                .parse()
                .map_err(|e| format!("OPB line {}: bad coeff '{}': {e}", line_no + 1, pair[0]))?;
            if coeff <= 0 {
                return Err(format!(
                    "OPB line {}: non-positive coeff {coeff} in monotone 1-in-3 OPB",
                    line_no + 1
                ));
            }
            let Some(var_str) = pair[1].strip_prefix('x') else {
                return Err(format!(
                    "OPB line {}: expected variable 'x<idx>', got '{}'",
                    line_no + 1,
                    pair[1]
                ));
            };
            let idx1: usize = var_str.parse().map_err(|e| {
                format!(
                    "OPB line {}: bad variable index '{}': {e}",
                    line_no + 1,
                    pair[1]
                )
            })?;
            if idx1 == 0 {
                return Err(format!(
                    "OPB line {}: OPB variables must be 1-based (>= x1)",
                    line_no + 1
                ));
            }
            let v = idx1 - 1;
            max_var_idx = max_var_idx.max(v + 1);
            for _ in 0..coeff {
                lits.push(v);
                if lits.len() > 3 {
                    return Err(format!(
                        "OPB line {}: constraint weight exceeds 3",
                        line_no + 1
                    ));
                }
            }
        }
        if lits.len() != 3 {
            return Err(format!(
                "OPB line {}: expected total literal weight 3, got {}",
                line_no + 1,
                lits.len()
            ));
        }
        clauses.push([lits[0], lits[1], lits[2]]);
    }

    let n_vars = match expected_n {
        Some(n) => {
            if max_var_idx > n {
                return Err(format!(
                    "OPB {}: variable index {max_var_idx} exceeds header #variable= {n}",
                    path.display()
                ));
            }
            n
        }
        None => max_var_idx,
    };
    if let Some(m) = expected_m {
        if clauses.len() != m {
            return Err(format!(
                "OPB {}: parsed {} constraints != header #constraint= {m}",
                path.display(),
                clauses.len()
            ));
        }
    }
    let id = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("external_opb")
        .to_string();
    Ok(Instance {
        id,
        family: "external_opb".to_string(),
        n_vars,
        clauses,
        ground_truth: "UNKNOWN".to_string(),
    })
}

/// Load a 4-clause Monotone 1-in-3 DIMACS CNF file.
pub fn load_cnf_instance(path: &Path) -> Result<Instance, String> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read CNF {}: {e}", path.display()))?;
    let mut header: Option<(usize, usize)> = None;
    let mut cnf_clauses: Vec<Vec<i64>> = Vec::new();
    let mut cur_clause: Vec<i64> = Vec::new();

    for (line_no, raw_line) in content.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with("p ") || line.starts_with("p\t") {
            if header.is_some() {
                return Err(format!("CNF line {}: duplicate 'p cnf' header", line_no + 1));
            }
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.len() != 4 || toks[0] != "p" || toks[1] != "cnf" {
                return Err(format!("CNF line {}: invalid header '{line}'", line_no + 1));
            }
            let n_vars: usize = toks[2]
                .parse()
                .map_err(|e| format!("CNF line {}: bad n_vars: {e}", line_no + 1))?;
            let n_cls: usize = toks[3]
                .parse()
                .map_err(|e| format!("CNF line {}: bad n_clauses: {e}", line_no + 1))?;
            header = Some((n_vars, n_cls));
            continue;
        }
        let Some((n_vars, _)) = header else {
            return Err(format!(
                "CNF line {}: clause data before 'p cnf' header",
                line_no + 1
            ));
        };
        for tok in line.split_whitespace() {
            let lit: i64 = tok
                .parse()
                .map_err(|e| format!("CNF line {}: bad literal '{tok}': {e}", line_no + 1))?;
            if lit == 0 {
                cnf_clauses.push(std::mem::take(&mut cur_clause));
            } else {
                if lit.unsigned_abs() > n_vars as u64 {
                    return Err(format!(
                        "CNF line {}: literal {lit} out of range 1..={n_vars}",
                        line_no + 1
                    ));
                }
                cur_clause.push(lit);
            }
        }
    }

    if !cur_clause.is_empty() {
        return Err("CNF: unterminated clause missing trailing 0".to_string());
    }
    let Some((n_vars, n_cnf_clauses)) = header else {
        return Err("CNF: missing 'p cnf' header".to_string());
    };
    if cnf_clauses.len() != n_cnf_clauses {
        return Err(format!(
            "CNF: parsed {} clauses != header {n_cnf_clauses}",
            cnf_clauses.len()
        ));
    }
    if cnf_clauses.len() % 4 != 0 {
        return Err(format!(
            "CNF: clause count {} is not divisible by 4 (required for 4-clause 1-in-3 encoding)",
            cnf_clauses.len()
        ));
    }

    let mut clauses: Vec<[usize; 3]> = Vec::with_capacity(cnf_clauses.len() / 4);
    for (block_idx, block) in cnf_clauses.chunks(4).enumerate() {
        let mut pos_opt: Option<Vec<usize>> = None;
        let mut negs: Vec<Vec<usize>> = Vec::with_capacity(3);
        for cl in block {
            if !cl.is_empty() && cl.iter().all(|&l| l > 0) && pos_opt.is_none() {
                let mut pv: Vec<usize> = cl.iter().map(|&l| (l - 1) as usize).collect();
                pv.sort_unstable();
                pv.dedup();
                pos_opt = Some(pv);
            } else if !cl.is_empty() && cl.iter().all(|&l| l < 0) {
                let mut nv: Vec<usize> = cl.iter().map(|&l| ((-l) - 1) as usize).collect();
                nv.sort_unstable();
                nv.dedup();
                negs.push(nv);
            } else {
                return Err(format!(
                    "CNF block {block_idx}: invalid literal polarities in 4-clause 1-in-3 block"
                ));
            }
        }
        let Some(pos) = pos_opt else {
            return Err(format!(
                "CNF block {block_idx}: missing all-positive clause"
            ));
        };
        if negs.len() != 3 {
            return Err(format!(
                "CNF block {block_idx}: expected 3 all-negative clauses, got {}",
                negs.len()
            ));
        }

        match pos.len() {
            3 => {
                let [a, b, c] = [pos[0], pos[1], pos[2]];
                let mut neg_pairs: Vec<[usize; 2]> = Vec::with_capacity(3);
                for nv in &negs {
                    if nv.len() != 2 {
                        return Err(format!(
                            "CNF block {block_idx}: expected 2-literal negative clause for 3 distinct vars"
                        ));
                    }
                    neg_pairs.push([nv[0], nv[1]]);
                }
                neg_pairs.sort_unstable();
                let mut expected = vec![[a, b], [a, c], [b, c]];
                expected.sort_unstable();
                if neg_pairs != expected {
                    return Err(format!(
                        "CNF block {block_idx}: negative pairs {neg_pairs:?} != expected {expected:?}"
                    ));
                }
                clauses.push([a, b, c]);
            }
            2 => {
                let [a, b] = [pos[0], pos[1]];
                let mut units: Vec<usize> = Vec::new();
                let mut pairs: Vec<[usize; 2]> = Vec::new();
                for nv in &negs {
                    if nv.len() == 1 {
                        units.push(nv[0]);
                    } else if nv.len() == 2 {
                        pairs.push([nv[0], nv[1]]);
                    } else {
                        return Err(format!(
                            "CNF block {block_idx}: invalid negative clause length {}",
                            nv.len()
                        ));
                    }
                }
                if units.len() != 1 || pairs.len() != 2 {
                    return Err(format!(
                        "CNF block {block_idx}: invalid 2-var duplicate-literal block"
                    ));
                }
                let dup = units[0];
                if (dup != a && dup != b) || pairs[0] != [a, b] || pairs[1] != [a, b] {
                    return Err(format!(
                        "CNF block {block_idx}: mismatched duplicate-literal negative clauses"
                    ));
                }
                let other = if dup == a { b } else { a };
                clauses.push([dup, dup, other]);
            }
            1 => {
                let a = pos[0];
                for nv in &negs {
                    if nv.len() != 1 || nv[0] != a {
                        return Err(format!(
                            "CNF block {block_idx}: invalid 1-var triple-literal block"
                        ));
                    }
                }
                clauses.push([a, a, a]);
            }
            _ => {
                return Err(format!(
                    "CNF block {block_idx}: positive clause has {} distinct vars (expected 1..=3)",
                    pos.len()
                ));
            }
        }
    }

    let id = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("external_cnf")
        .to_string();
    Ok(Instance {
        id,
        family: "external_cnf".to_string(),
        n_vars,
        clauses,
        ground_truth: "UNKNOWN".to_string(),
    })
}

/// Dispatch `.opb` or `.cnf` instance loading by file extension.
pub fn load_instance_from_path(path: &Path) -> Result<Instance, String> {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .as_deref()
    {
        Some("opb") => load_opb_instance(path),
        Some("cnf") => load_cnf_instance(path),
        other => Err(format!(
            "unsupported instance extension {:?} for {} (expected .cnf or .opb)",
            other,
            path.display()
        )),
    }
}
