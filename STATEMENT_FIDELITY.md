# Statement Fidelity & Anti-Vacuity Audit (`0TH-2026-091`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Toolchain:** Zero-Mathlib Lean `v4.36.0` (`autoImplicit = false`, `warningAsError = true`)
- **Palomar Interface:** `Challenge.lean` ↔ `Solution.lean` (`21` exported `ch_*` theorems, token-for-token signature match) + `VerifyAxioms.lean` (`67` total `#print axioms` checks)

## 1. Line-by-Line Statement Fidelity Table

| Pillar | Lean Declaration | Mathematical Target & Source | Exact Domain / Scope | Unformalized Bridge / Caveat |
|---|---|---|---|---|
| 1 | `exists_rootless_cubic_all_primes` | Constructive existence of rootless cubic $X^3 + (p-1)X + b \in \mathbb{F}_p[X]$ | All primes $p \ge 3$ | None (literal universal statement) |
| 1 | `cubicNormInt_anisotropic` | Field norm $N_{a,b}(u_0,u_1,u_2) \equiv 0 \pmod p \iff u \equiv 0$ for any rootless cubic | All primes $p$, any rootless $X^3 + aX + b$ | None |
| 1 | `variety4_card` | Exact cardinality $|A_4| = p^m + p^3(p^m - 1)p^{m-1}$ for $A_4 = \{x \cdot y = C(u)\}$ | All primes $p$, $m \ge 1$, any anisotropic $C$ | None |
| 1 | `variety4_u2_energy_bound` | Pure-integer $U^2$-uniformity $|G|E(A_4) \le |A_4|^4 + 8 p^{7m+10}$ ($\|1_{A_4} - \alpha\|_{U^2}^4 \le 8/p^{m+2}$) | All primes $p \ge 5$, $m \ge 2$ | Complex Fourier norm translated via exact Parseval identity $\sum |\widehat{1_A}|^4 = |G|E(A)$ |
| 1 | `green_problem_13_deterministic_alpha6` | Deterministic $\alpha^6$ 4-AP variety for Green's Open Problem #13 ($\alpha \ge \frac{4}{5p}$, $U^2$-uniform, $p^6 \#4\text{AP}(A_4) \le 2|G|^2$) | All primes $p \ge 5$, $m \ge 4$, any rootless cubic | Fixed prime $p$ gives $\alpha \approx 1/p$; arbitrarily small $\alpha \approx p^{-t}$ given by `direct_product_alpha6_scaling` |
| 1 | `variety4_all_4patterns_count_bound` | Simultaneous Vandermonde bound $\#\mathrm{Pat}_{\{0,s_1,s_2,s_3\}}(A_4) \le p^{4m} + 4p^{3m+3}$ for ALL 4-point patterns (incl. `{0,1,2,4}`) | All primes $p \ge 5$, $m \ge 2$, pairwise distinct nonzero $s_1, s_2, s_3 \bmod p$ | None |
| 1 | `quarticNormInt_anisotropic` | Anisotropy of $N_4(u) = A^2 - g B^2$ when $g, -g$ are non-squares (every $p \equiv 1 \pmod 4$) | All primes $p$ with $g, -g \notin (\mathbb{F}_p^\times)^2$ (instantiated at $p=5, g=2$) | None |
| 1 | `variety5_fiveAP_forces_du_zero` | Every 5-AP in $M_3(x,y,z) \equiv N_4(u) \pmod p$ satisfies $d_u \equiv 0 \pmod p$ | All primes $p \ge 5$ with $g, -g$ non-squares, all $m$ | Full $k=5$ trilinear fiber count bound uses permanent $U^3$-decay count below |
| 1 | `trilinear_permanent_u3_count_all_primes` | Exact vanishing count of the 3 permanent $2\times 2$ cofactors of $\Delta_{h_1}\Delta_{h_2}\Delta_{h_3}(xyz)$ equals $5p^3 - 6p^2 + 3p - 1 < p^6$ | All odd primes $p \ge 3$ (verified $489/15625$ at $p=5$) | Bridges directly to $U^3$ exponential decay via standard Weyl differencing |
| 1 | `all_k_norm_variety_forces_du_zero` | Abstract all-$k \ge 4$ norm-form variety vanishing: $p \mid N(d_u)$ | All primes $p \ge k$ | Assumes $(k-1)$-th difference hypotheses `hM_kill`, `hN_diff` |
| 2 | `mulEnergy_left_eq_right` & `mulEnergy_prod_le_quot` | Non-abelian energy dominance $E_\times(A) \le E_R(A) = E_L(A)$ | Every finite group $G$ (`FinGroup N`), every $A \subseteq G$ | None (literal universal statement) |
| 2 | `shao_almost_all_bsg_nonabelian` | Non-abelian Shao (2018) almost-all BSG: $\exists t_0$, $B = A \cap A t_0^{-1}$ has $4K|B| > |A|$ and $q\,\mathrm{bad}(B) < p|B|^2$ | Every finite group $G$, $K, p, q > 0$, $K E_R(A) \ge |A|^3$ | Exact integer ratio $p/q$ replaces real $\varepsilon > 0$ |
| 2 | `schoen_sharp_k4_bsg_nonabelian` & `_of_prod_energy` | Sharp non-abelian Schoen (2015) $K^4$-BSG: $\exists A' \subseteq A$, $8K|A'| > |A|$, $|A'(A')^{-1}| \le 2048 K^3 |A| \le 16384 K^4 |A'|$ | Every finite group $G$, under either $K E_R(A) \ge |A|^3$ OR $K E_\times(A) \ge |A|^3$ | Constants $(8, 2048, 16384)$ explicit and unoptimized; asymptotic exponent $K^4$ is sharp |
| 3 | `behrend_sphere_pc_2d1_free` | All-degree $PC_{2d+1}$ Behrend-sphere obstruction: degree-$d$ curve on a sphere for $j=0,\dots,2d$ is constant | All degrees $d \ge 0$, all dimensions $D$, all radii $R \in \mathbb{Z}$ | None (literal universal statement) |
| 3 | `behrend_sphere_qc5_free` | Every Euclidean sphere in $\mathbb{Z}^D$ is $QC_5$-free | All dimensions $D$, all radii $R \in \mathbb{Z}$ | None |
| 3 | `ruzsa_qc5_free_interval_behrend` | Literal Ruzsa (2005) Appendix theorem: $\exists \Lambda \subset [0,(8M)^D)$ $QC_5$-free with $(D(M-1)^2+1)|\Lambda| \ge M^D$ | All $D \ge 0$, all $M \ge 2$ | Asymptotic optimization $M \approx \exp(\sqrt{\log N})$ left to paper prose |
| 3 | `quadratic_pullback_fiveAP_obstruction` | For any $QC_5$-free $\Lambda$ and quadratic $Q$ ($a_2 \ne 0$), $Q^{-1}(\Lambda)$ has zero nontrivial 5-APs | All $QC_5$-free $\Lambda \subseteq \mathbb{Z}$, all $a_2 \ne 0$ | None |
| 4 | `skewed_0124_unique_collapse_prime5` | Across all 24 permutations, $\{0,1,2,4\}$ is affinely equivalent to a 4-AP mod $p$ iff $p = 5$ | All primes $p \ge 5$ | None (literal universal statement) |
| 4 | `r_skew_z11_eq_4`, `r_4ap_z11_eq_6`, `r_skew_z17_eq_7`, `r_4ap_z17_eq_8`, `composite_cyclic_extremals_z8_to_z12` | Pure-kernel exact cyclic extremals & strict separations $4 < 6$ ($\mathbb{Z}/11\mathbb{Z}$), $7 < 8$ ($\mathbb{Z}/17\mathbb{Z}$), plus $\mathbb{Z}/8,9,10,12\mathbb{Z}$ | Finite cyclic groups listed (proper non-degenerate instances) | Finite exact instances; verified in kernel with zero `native_decide` |
| 4 | `skewed_4term_gvn_all_patterns` & `skewed_0124_gvn_coprime6` | Universal off-diagonal skewed $\{0,a,b,c\}$ GvN $U^3$-control: $\Lambda^8 \le M^{24} N^{12} U^3(f_3)$ | All $N \ge 1$ with $c, c-a, c-b$ invertible mod $N$ (for `{0,1,2,4}`: all $N \ge 5$ coprime to $6$) | Pure-integer normalization (divide by $N^{16}$ to recover expectation form) |
| 4 | `offdiag_z6n_half_density_zero_4ap` & `offdiag_fpn_const_density_zero_4ap` | Constant-density off-diagonal 4-AP-avoiding quadruples on $(\mathbb{Z}/6\mathbb{Z})^n$ (density $1/2$) and $\mathbb{F}_p^n$ (density $\ge \lfloor p/6\rfloor/p$) | All $n \ge 1$ (and all $p \ge 6$ for $\mathbb{F}_p^n$) | None |

## 2. Anti-Vacuity & Adversarial Controls

All hypothesis bundles are constructively instantiated in `NormVarieties/NonVacuityAndControls.lean`:
- `nonvacuity_pillar1_green13_p5_m4`, `nonvacuity_pillar1_skewed0124_p7_m2`
- `nonvacuity_pillar2_schoen_bsg_S3` (using genuinely non-abelian `groupS3` with `1·3 = 5 ≠ 4 = 3·1`)
- `nonvacuity_pillar3_ruzsa_d2_m3`
- `nonvacuity_pillar4_strict_separations`

All four essential hypotheses are formally shown necessary by counterexamples:
- `adversarial_reducible_cubic_isotropic` (dropping rootlessness breaks cubic-norm anisotropy)
- `adversarial_nonabelian_energy_strict_gap` (`44 = E_×(A) < E_R(A) = 48` on $S_3$)
- `adversarial_degenerate_quadratic_pullback` (dropping $a_2 \ne 0$ breaks the 5-AP barrier)
- `adversarial_skewed0124_p5_collapses_p7_separates` ($p=5$ collapses while $p=7$ separates)

## 3. Honest Epistemic Boundary
- **Erdős Problem #142** (`r_k(N) = o(N / \log N)` for $k \ge 3$, \$10,000 prize) remains **OPEN**.
- **Mega-Atlas Grand Problems Retired:** `0 / 2,000`.
- **Peer Review Status:** Not peer reviewed.
