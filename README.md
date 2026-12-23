# Anisotropic Norm-Form Varieties for Green's Problem 13, Non-Abelian Sharp $K^4$ Balog–Szemerédi–Gowers, Ruzsa $QC_5$ Polynomial-Sphere Obstructions, and Skewed/Off-Diagonal Progression Barriers

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`)  
**Toolchain:** `leanprover/lean4:v4.36.0` (**zero Mathlib**, `autoImplicit = false`, `warningAsError = true`)  
**License:** Code `Apache-2.0` · Manuscript & docs `CC-BY-4.0`  
**Status:** Machine-checked in Lean 4.36.0 + `lake env leanchecker --fresh` + AST-audited zero-float Python oracle + live kernel tamper test. **Not peer reviewed.**

> **Honest Epistemic Scope:** This repository delivers four self-contained, zero-Mathlib Lean 4.36.0 proof suites advancing higher-order Fourier analysis, additive energy, and arithmetic progression obstructions. **Erdős Problem #142** (\$10,000 prize on asymptotic integer $r_k(N)$) and the optimal exponent of Ben Green's Problem 13 remain **OPEN worldwide** (`0 / 2,000` grand Mega-Atlas problems retired).

---

## Headline Machine-Checked Results (`67` Audited Declarations, `21` Palomar Targets)

### Pillar 1 — Anisotropic Norm-Form Varieties, Green's Problem 13 ($\alpha^6$), and Permanent $U^3$-Decay (`NormVarieties/NormFormVarieties.lean`)
- **Constructive Rootless Cubics & Field-Norm Anisotropy** (`exists_rootless_cubic_all_primes`, `cubicNormInt_anisotropic`): For every prime $p \ge 3$, constructs a rootless cubic $X^3 + (p-1)X + b \in \mathbb{F}_p[X]$ and proves its degree-3 norm form $N_{a,b}(u_0,u_1,u_2)$ is anisotropic over $\mathbb{F}_p^3$.
- **Deterministic $\alpha^6$ Variety for Green's Open Problem 13** (`green_problem_13_deterministic_alpha6`, `variety4_card`, `variety4_u2_energy_bound`, `direct_product_alpha6_scaling`): The randomness-free hyperbolic variety $A_4 = \{(u,x,y) \in \mathbb{F}_p^3 \times \mathbb{F}_p^{2m} : x \cdot y = N_{a,b}(u)\}$ has exact cardinality $p^m + p^3(p^m-1)p^{m-1}$, exponential $U^2$-uniformity ($|G|E(A_4) \le |A_4|^4 + 8p^{7m+10}$, i.e. $\|1_{A_4}-\alpha\|_{U^2}^4 \le 8/p^{m+2}$), and at most $2\alpha^6|G|^2$ four-term APs (beating Gowers's $\alpha^{4.01}$ threshold by two full exponents, scaling to arbitrarily small $\alpha \approx p^{-t}$ via direct products). At $p=5, m=2$: $|A_4|=15{,}025$, $E(A_4)=652{,}746{,}540{,}625$ ($|G|E/|A_4|^4 = 1.000637$), and $\#4\text{AP}(A_4) = 378{,}625 < 5^8 = 390{,}625$ ($25.8\times$ below the random $\alpha^4$ expectation $9{,}765{,}625$).
- **Simultaneous All-4-Pattern Bound** (`variety4_all_4patterns_forces_du_zero`, `variety4_all_4patterns_count_bound`): By a $4\times 4$ Vandermonde annihilation lemma, **every** 4-point linear pattern $\{0, s_1, s_2, s_3\}$ (including skewed $\{0,1,2,4\}$) satisfies the simultaneous upper bound $\le p^{4m} + 4p^{3m+3}$ on $A_4$.
- **Quartic Norm Anisotropy, Exact Permanent $U^3$-Decay, & All-$k$ Vanishing** (`quarticNormInt_anisotropic`, `variety5_fiveAP_forces_du_zero`, `trilinear_permanent_u3_count_all_primes`, `countPermCofactorsZero_p5`, `all_k_norm_variety_forces_du_zero`): Proves $N_4(u) = A^2 - gB^2$ is anisotropic for every prime $p \equiv 1 \pmod 4$, proves the exact all-prime permanent $U^3$-decay vanishing cofactor count is **$5p^3 - 6p^2 + 3p - 1 < p^6$** ($107$ at $p=3$, **$489/15625$** at $p=5$, $1441$ at $p=7$), and proves universal all-$k$ norm-variety difference vanishing.

### Pillar 2 — Non-Abelian Multiplicative Energies, Shao Almost-All BSG, & Schoen Sharp $K^4$-BSG (`NormVarieties/NonAbelianSchoenBSG.lean`)
- **Universal Non-Abelian Energy Dominance & Strict Gap** (`mulEnergy_left_eq_right`, `mulEnergy_prod_le_quot`, `groupS3_nonabelian`, `witnessSetS3_card_and_energy`): In every finite group $G$ (`FinGroup N`), $E_\times(A) \le E_R(A) = E_L(A)$, with strict separation **$44 = E_\times(W) < E_R(W) = 48$** on $W = \{0,1,3,4\} \subset S_3$.
- **Non-Abelian Shao (2019) Almost-All BSG** (`shao_almost_all_bsg_nonabelian`): For every finite group $G$, $K, p, q > 0$ with $K E_R(A) \ge |A|^3$, produces $B = A \cap A t_0^{-1}$ with $4K|B| > |A|$ and $q\,\mathrm{bad}(B) < p|B|^2$.
- **Non-Abelian Schoen (2015) Sharp $K^4$-BSG** (`schoen_sharp_k4_bsg_nonabelian`, `schoen_sharp_k4_bsg_of_prod_energy`): For every finite group $G$ under **either** $K E_R(A) \ge |A|^3$ **or** $K E_\times(A) \ge |A|^3$, produces $A' \subseteq A$ with $8K|A'| > |A|$ and $|A'(A')^{-1}| \le 2048 K^3 |A| \le 16384 K^4 |A'|$.

### Pillar 3 — Ruzsa $QC_5$-Free Behrend Spheres & All-Degree Polynomial Obstructions (`NormVarieties/RuzsaQC5AndPolyBehrend.lean`)
- **All-Degree $PC_{2d+1}$ Euclidean-Sphere Obstruction** (`finDiff_pow_both`, `behrend_sphere_pc_2d1_free`, `behrend_sphere_qc5_free`): Every degree-$d$ polynomial curve in $\mathbb{Z}^D$ lying on a sphere at $j = 0, \dots, 2d$ is constant; at $d=2$, every sphere is $QC_5$-free.
- **Literal Ruzsa (2005) Appendix Theorem & Quadratic-Pullback 5-AP Barrier** (`ruzsa_qc5_free_interval_behrend`, `quadratic_pullback_fiveAP_obstruction`, `ruzsa_sphere_m3_d2_witness`): Constructs a $QC_5$-free $\Lambda \subset [0,(8M)^D)$ with $(D(M-1)^2+1)|\Lambda| \ge M^D$ via carry-free base-$8M$ encoding, and proves $Q^{-1}(\Lambda)$ contains zero nontrivial 5-APs for every non-degenerate quadratic $Q$.

### Pillar 4 — Skewed $\{0,1,2,4\}$ Classification, Pure-Kernel Extremals, & Off-Diagonal Barriers (`NormVarieties/SkewedAndOffDiagonal.lean`)
- **Unique Prime-5 Collapse** (`skewed_0124_unique_collapse_prime5`): Across all 24 permutations and all primes $p \ge 5$, $\{0,1,2,4\}$ is affinely equivalent to a 4-AP modulo $p$ **if and only if $p = 5$**.
- **Pure-Kernel (Zero `native_decide`) Exact Cyclic Extremals & Strict Separations** (`r_skew_z11_eq_4`, `r_4ap_z11_eq_6`, `r_skew_z17_eq_7`, `r_4ap_z17_eq_8`, `composite_cyclic_extremals_z8_to_z12`): Proves **$r_{\{0,1,2,4\}}(\mathbb{Z}/11\mathbb{Z}) = 4 < 6 = r_4(\mathbb{Z}/11\mathbb{Z})$** and **$r_{\{0,1,2,4\}}(\mathbb{Z}/17\mathbb{Z}) = 7 < 8 = r_4(\mathbb{Z}/17\mathbb{Z})$**, plus exact composite extremals on $\mathbb{Z}/8,9,10,12\mathbb{Z}$ (`5,6; 6; 6,8; 7,8`).
- **Universal Skewed $U^3$ Generalized von Neumann** (`skewed_4term_gvn_all_patterns`, `skewed_0124_gvn_coprime6`): Proves $\Lambda_{\{0,a,b,c\}}^8 \le M^{24} N^{12} U^3(f_3)$ whenever $c, c-a, c-b$ are invertible mod $N$ (for $\{0,1,2,4\}$, every $N \ge 5$ coprime to $6$).
- **Constant-Density Off-Diagonal 4-AP Counterexamples** (`offdiag_z6n_half_density_zero_4ap`, `offdiag_fpn_const_density_zero_4ap`): Constructs explicit 4-tuples of subsets of $(\mathbb{Z}/6\mathbb{Z})^n$ (all density $1/2$) and $\mathbb{F}_p^n$ (density $\ge \lfloor p/6\rfloor/p$) containing zero off-diagonal 4-APs.

---

## Verbatim `#print axioms` Audit (`audit_artifacts/verify_axioms_output.txt`)

```text
'NormVarieties.NormFormVarieties.exists_rootless_cubic_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.cubicNormInt_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.variety4_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.variety4_u2_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.variety4_all_4patterns_forces_du_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.variety4_all_4patterns_count_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.green_problem_13_deterministic_alpha6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.direct_product_alpha6_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.quarticNormInt_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.quarticNorm_anisotropic_p5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.variety5_fiveAP_forces_du_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.trilinear_permanent_u3_count_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NormFormVarieties.countPermCofactorsZero_p5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NormFormVarieties.all_k_norm_variety_forces_du_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.mulEnergy_left_eq_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.mulEnergy_prod_le_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.shao_almost_all_bsg_nonabelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.schoen_sharp_k4_bsg_nonabelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.schoen_sharp_k4_bsg_of_prod_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.groupS3_nonabelian' depends on axioms: [propext, Quot.sound]
'NormVarieties.NonAbelianSchoenBSG.witnessSetS3_card_and_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.finDiff_pow_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.behrend_sphere_pc_2d1_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.behrend_sphere_qc5_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.ruzsa_qc5_free_interval_behrend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.quadratic_pullback_fiveAP_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.RuzsaQC5AndPolyBehrend.ruzsa_sphere_m3_d2_witness' depends on axioms: [propext, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.skewed_0124_unique_collapse_prime5' depends on axioms: [propext, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.r_skew_z11_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.r_4ap_z11_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.r_skew_z17_eq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.r_4ap_z17_eq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.composite_cyclic_extremals_z8_to_z12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.skewed_4term_gvn_all_patterns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.skewed_0124_gvn_coprime6' depends on axioms: [propext, Classical.choice, Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.offdiag_z6n_half_density_zero_4ap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.SkewedAndOffDiagonal.offdiag_fpn_const_density_zero_4ap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.nonvacuity_pillar1_green13_p5_m4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.nonvacuity_pillar1_skewed0124_p7_m2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.nonvacuity_pillar2_schoen_bsg_S3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.nonvacuity_pillar3_ruzsa_d2_m3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.nonvacuity_pillar4_strict_separations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.adversarial_reducible_cubic_isotropic' does not depend on any axioms
'NormVarieties.NonVacuityAndControls.adversarial_nonabelian_energy_strict_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.adversarial_degenerate_quadratic_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NormVarieties.NonVacuityAndControls.adversarial_skewed0124_p5_collapses_p7_separates' depends on axioms: [propext,
 Quot.sound]
'Challenge.ch_exists_rootless_cubic_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_cubicNormInt_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_green_problem_13_deterministic_alpha6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_variety4_all_4patterns_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_quarticNormInt_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_trilinear_permanent_u3_count_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_mulEnergy_prod_le_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_shao_almost_all_bsg_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_schoen_sharp_k4_bsg_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_schoen_sharp_k4_bsg_of_prod_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_behrend_sphere_pc_2d1_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_ruzsa_qc5_free_interval_behrend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_quadratic_pullback_fiveAP_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_skewed_0124_unique_collapse_prime5' depends on axioms: [propext, Quot.sound]
'Challenge.ch_r_skew_z11_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_r_4ap_z11_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_r_skew_z17_eq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_r_4ap_z17_eq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_skewed_0124_gvn_coprime6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_offdiag_z6n_half_density_zero_4ap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.ch_offdiag_fpn_const_density_zero_4ap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Independent Replay Instructions

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 proof modules and Solution
lake build NormVarieties Solution

# 2. Verify #print axioms across all 67 audited declarations
lake env lean VerifyAxioms.lean

# 3. Independent C++ kernel verification
lake env leanchecker --fresh Solution
lake env leanchecker --fresh NormVarieties

# 4. Run AST-audited zero-float Python oracle + live Lean kernel tamper test
python3 scripts/verify_norm_varieties.py --tamper-test
```

## Repository Map & Preprint Artifacts

- `NormVarieties/` — 6 zero-Mathlib Lean 4.36.0 modules (`FpCore`, `NormFormVarieties`, `NonAbelianSchoenBSG`, `RuzsaQC5AndPolyBehrend`, `SkewedAndOffDiagonal`, `NonVacuityAndControls`)
- `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml` — Palomar-ready specification & axiom audit
- `STATEMENT_FIDELITY.md` & `CLAIMS.md` — Line-by-line statement fidelity map and epistemic classification ledger
- `scripts/verify_norm_varieties.py` — AST-audited zero-float exact-integer verification oracle + live Lean tamper test
- `paper/` & `dist/` — AMS-LaTeX monograph source, bibliography, frozen release PDF, clean-room arXiv tarball, and `CHECKSUMS.sha256`
