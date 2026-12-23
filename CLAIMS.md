# Claims & Epistemic Classification Ledger (`0TH-2026-092`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)
- **Peer Review Status:** **Not peer reviewed.**
- **AI Assistance Disclosure:** Lean 4 proof engineering, computational oracle scripting, and LaTeX typesetting were conducted with AI assistance; every mathematical claim in Classes (B)–(E) below is independently kernel-checked by Lean `v4.36.0`, `lake env leanchecker --fresh`, and an AST-audited zero-float Python oracle.

## Epistemic Taxonomy

| Class | Meaning | Count in `0TH-2026-092` |
|---|---|---|
| **(A) Open Literature Problems Solved** | Previously open named conjectures resolved in full | **0** *(Erdős #142 \$10K and optimal exponent of Green #13 remain OPEN; `0 / 2,000` grand Mega-Atlas problems retired)* |
| **(B) Novel / Generalized Structural Theorems** | New deterministic constructions, exact formulas, or strictly stronger non-abelian / all-degree / skewed generalizations proved in Lean 4 | **7** |
| **(C) Bounded / Finite Exact Cases** | Pure-kernel exact extremal numbers and finite non-vacuity / separation witnesses | **12** |
| **(D) Refutations / Counterexamples** | Explicit counterexamples ruling out naive off-diagonal Szemerédi / abelian energy equality / reducible-form conjectures | **6** |
| **(E) Published Results Formalized in Lean 4** | Machine-checked formalizations of foundational literature results absent from Mathlib | **4** |
| **(F) Engineering & Verification Invariants** | Zero-Mathlib `FpCore`, Palomar comparator packaging, AST zero-float oracle, live kernel tamper test | **4** |

## Claim-by-Claim Register

1. **[B / New Construction + E / Green #13]** `green_problem_13_deterministic_alpha6`, `variety4_u2_energy_bound`, `variety4_all_4patterns_count_bound`, `direct_product_alpha6_scaling`: Deterministic, randomness-free anisotropic cubic-norm hyperbolic varieties $A_4 \subset \mathbb{F}_p^3 \times \mathbb{F}_p^{2m}$ achieving exponential $U^2$-uniformity ($\|1_{A_4}-\alpha\|_{U^2}^4 \le 8/p^{m+2}$) and simultaneous $\alpha^6$ density across **all** 4-point linear patterns $\{0, s_1, s_2, s_3\}$ (beating Gowers's $\alpha^{4.01}$ by two full exponents for Green's Open Problem #13, without reaching the optimal unknown exponent of Green #13 or closing Erdős #142).
2. **[B / Exact Closed Form]** `trilinear_permanent_u3_count_all_primes`, `countPermCofactorsZero_p5`, `quarticNormInt_anisotropic`, `variety5_fiveAP_forces_du_zero`, `all_k_norm_variety_forces_du_zero`: Elementary 5-line quartic-norm anisotropy for all primes $p \equiv 1 \pmod 4$, exact all-prime permanent $U^3$-decay count $5p^3 - 6p^2 + 3p - 1 < p^6$ ($489/15625$ at $p=5$), and universal all-$k$ norm-variety vanishing.
3. **[B + E / Non-Abelian Schoen & Shao BSG]** `mulEnergy_left_eq_right`, `mulEnergy_prod_le_quot`, `shao_almost_all_bsg_nonabelian`, `schoen_sharp_k4_bsg_nonabelian`, `schoen_sharp_k4_bsg_of_prod_energy`: First zero-Mathlib Lean 4 formalization of Schoen's (2015) sharp $K^4$-BSG and Shao's (2018) almost-all BSG extended simultaneously to **arbitrary non-abelian finite groups**, paired with the universal energy dominance $E_\times(A) \le E_R(A) = E_L(A)$.
4. **[B + E / Ruzsa 2005 & All-Degree Spheres]** `behrend_sphere_pc_2d1_free`, `behrend_sphere_qc5_free`, `ruzsa_qc5_free_interval_behrend`, `quadratic_pullback_fiveAP_obstruction`: Universal all-degree $PC_{2d+1}$ Euclidean-sphere polynomial-curve obstruction, literal Ruzsa (2005, *Invent. Math.*) $QC_5$-free Behrend subset in $[0,(8M)^D)$, and quadratic-pullback 5-AP barrier.
5. **[B + C + D / Skewed `B18` & Off-Diagonal `B04`]** `skewed_0124_unique_collapse_prime5`, `r_skew_z11_eq_4` (`4 < 6`), `r_skew_z17_eq_7` (`7 < 8`), `composite_cyclic_extremals_z8_to_z12`, `skewed_4term_gvn_all_patterns`, `skewed_0124_gvn_coprime6`, `offdiag_z6n_half_density_zero_4ap`, `offdiag_fpn_const_density_zero_4ap`: Complete prime classification of $\{0,1,2,4\}$ affine collapse, 11 pure-kernel exact cyclic extremals (0 `native_decide`), universal off-diagonal $\{0,a,b,c\}$ $U^3$ Generalized von Neumann control, and constant-density off-diagonal 4-AP counterexamples on $(\mathbb{Z}/6\mathbb{Z})^n$ ($1/2$) and $\mathbb{F}_p^n$ ($\ge \lfloor p/6\rfloor/p$).
6. **[D / Adversarial Controls]** `adversarial_reducible_cubic_isotropic`, `adversarial_nonabelian_energy_strict_gap` (`44 < 48` on $S_3$), `adversarial_degenerate_quadratic_pullback`, `adversarial_skewed0124_p5_collapses_p7_separates`.
