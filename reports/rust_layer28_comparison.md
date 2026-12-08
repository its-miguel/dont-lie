# Layer 2 vs. Layer 2.5 vs. Layer 2.75 vs. Layer 2.8 Side-by-Side Falsification Report

## 1. Parity Suite Validation (140 Instances, $n \in \{15, 30, 60\}$)
| Solver | `VERIFIED_SAT` (/101) | `VERIFIED_UNSAT` (/39) | `UNRESOLVED` | `FALSE_SAT` | `FALSE_UNSAT` | `OVERFLOW` | Runtime (s) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Layer 2 (`HybridGroebnerCascade`)** | 101 | 39 | 0 | 0 | 0 | 0 | 0.0121 |
| **Layer 2.5 (`GadgetSPCascade`)** | 101 | 39 | 0 | 0 | 0 | 0 | 0.0113 |
| **Layer 2.75 (`GadgetSP + CuttingPlanes`)** | 101 | 39 | 0 | 0 | 0 | 0 | 0.0166 |
| **Layer 2.8 (`GadgetSP + CP + FLP + Nogoods`)** | 101 | 39 | 0 | 0 | 0 | 0 | 0.1438 |

## 2. High-Scale Side-by-Side Comparison ($n \in \{150, 300, 600\}$, 72 Instances)

| Family | Target $n$ | L2.5 Solve (S/U/?) | L2.75 Solve (S/U/?) | L2.8 Solve (S/U/?) | L2.8 Avg Time (s) | L2.8 `max_int`/`exp` |
|---|---:|---|---|---|---:|---|
| `F1_random_crit` | 150 | 100.0% (5S/1U/0?) | 100.0% (5S/1U/0?) | **100.0%** (5S/1U/0?) | 0.0172 | 1 / 0 |
| `F1_random_crit` | 300 | 100.0% (5S/1U/0?) | 100.0% (5S/1U/0?) | **100.0%** (5S/1U/0?) | 0.0897 | 2 / 0 |
| `F1_random_crit` | 600 | 83.3% (4S/1U/1?) | 83.3% (4S/1U/1?) | **100.0%** (4S/2U/0?) | 0.2181 | 2 / 0 |
| `F2_planted_hard` | 150 | 100.0% (5S/0U/0?) | 100.0% (5S/0U/0?) | **100.0%** (5S/0U/0?) | 0.0139 | 3 / -2 |
| `F2_planted_hard` | 300 | 100.0% (5S/0U/0?) | 100.0% (5S/0U/0?) | **100.0%** (5S/0U/0?) | 0.0495 | 3 / -2 |
| `F2_planted_hard` | 600 | 100.0% (5S/0U/0?) | 100.0% (5S/0U/0?) | **100.0%** (5S/0U/0?) | 0.2331 | 3 / -2 |
| `F3_tseitin_expander_sat` | 150 | 100.0% (3S/0U/0?) | 100.0% (3S/0U/0?) | **100.0%** (3S/0U/0?) | 0.0272 | 2 / -1 |
| `F3_tseitin_expander_sat` | 300 | 100.0% (3S/0U/0?) | 100.0% (3S/0U/0?) | **100.0%** (3S/0U/0?) | 0.0991 | 2 / -1 |
| `F3_tseitin_expander_sat` | 600 | 100.0% (3S/0U/0?) | 100.0% (3S/0U/0?) | **100.0%** (3S/0U/0?) | 0.3810 | 2 / -1 |
| `F3_tseitin_expander_unsat` | 150 | 100.0% (0S/3U/0?) | 100.0% (0S/3U/0?) | **100.0%** (0S/3U/0?) | 0.0002 | 1 / 0 |
| `F3_tseitin_expander_unsat` | 300 | 100.0% (0S/3U/0?) | 100.0% (0S/3U/0?) | **100.0%** (0S/3U/0?) | 0.0005 | 1 / 0 |
| `F3_tseitin_expander_unsat` | 600 | 100.0% (0S/3U/0?) | 100.0% (0S/3U/0?) | **100.0%** (0S/3U/0?) | 0.0012 | 1 / 0 |
| `F4_3sat_high_girth` | 150 | 100.0% (5S/0U/0?) | 100.0% (5S/0U/0?) | **100.0%** (5S/0U/0?) | 0.0417 | 2 / 0 |
| `F4_3sat_high_girth` | 300 | 60.0% (3S/0U/2?) | 60.0% (3S/0U/2?) | **100.0%** (3S/2U/0?) | 0.1325 | 2 / 0 |
| `F4_3sat_high_girth` | 600 | 60.0% (3S/0U/2?) | 60.0% (3S/0U/2?) | **100.0%** (3S/2U/0?) | 0.4088 | 2 / -1 |
| `F5_pigeonhole` | 150 | 0.0% (0S/0U/2?) | 100.0% (0S/2U/0?) | **100.0%** (0S/2U/0?) | 0.0008 | 2 / 0 |
| `F5_pigeonhole` | 300 | 0.0% (0S/0U/2?) | 100.0% (0S/2U/0?) | **100.0%** (0S/2U/0?) | 0.0030 | 2 / 0 |
| `F5_pigeonhole` | 600 | 0.0% (0S/0U/2?) | 100.0% (0S/2U/0?) | **100.0%** (0S/2U/0?) | 0.0082 | 2 / 0 |

- **Layer 2 (72 high-scale):** `VERIFIED_SAT=44`, `VERIFIED_UNSAT=3`, `UNRESOLVED=25`, `FALSE_SAT=0`, `FALSE_UNSAT=0`, `OVERFLOW=0`, runtime `2.145s`
- **Layer 2.5 (72 high-scale):** `VERIFIED_SAT=49`, `VERIFIED_UNSAT=12`, `UNRESOLVED=11`, `FALSE_SAT=0`, `FALSE_UNSAT=0`, `OVERFLOW=0`, runtime `2.420s`
- **Layer 2.75 (72 high-scale):** `VERIFIED_SAT=49`, `VERIFIED_UNSAT=18`, `UNRESOLVED=5`, `FALSE_SAT=0`, `FALSE_UNSAT=0`, `OVERFLOW=0`, runtime `1.415s`
- **Layer 2.8 (72 high-scale):** `VERIFIED_SAT=49`, `VERIFIED_UNSAT=23`, `UNRESOLVED=0`, `FALSE_SAT=0`, `FALSE_UNSAT=0`, `OVERFLOW=0`, runtime `7.898s`
