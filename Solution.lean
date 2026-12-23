/-
  Solution.lean
  Palomar Comparator Solution for 0TH-2026-091.
  Matches every single theorem signature in `Challenge.lean` token-for-token with ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, and ZERO custom axioms.

  Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, WA, USA
-/

import NormVarieties

namespace Challenge

open NormVarieties.FpCore
open NormVarieties.NormFormVarieties
open NormVarieties.NonAbelianSchoenBSG
open NormVarieties.RuzsaQC5AndPolyBehrend
open NormVarieties.SkewedAndOffDiagonal

/-! ### Pillar 1: Anisotropic Norm-Form Varieties (Green #13 α⁶, B18, k=5 & All-k) -/

theorem ch_exists_rootless_cubic_all_primes {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    ∃ b : Nat, b < p ∧ ∀ x : Nat, (x * x * x + (p - 1) * x + b) % p ≠ 0 :=
  exists_rootless_cubic_all_primes hp hp3

theorem ch_cubicNormInt_anisotropic {p : Nat} (hp : IsPrime p) {a b : Int}
    (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (u0 u1 u2 : Int)
    (hN : (p : Int) ∣ cubicNormInt a b u0 u1 u2) :
    (p : Int) ∣ u0 ∧ (p : Int) ∣ u1 ∧ (p : Int) ∣ u2 :=
  cubicNormInt_anisotropic hp hrootless u0 u1 u2 hN

theorem ch_green_problem_13_deterministic_alpha6 {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 4 ≤ m)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0) :
    let C := cubicNormFp p (isPrime_pos hp) a b
    let G := p ^ (2 * m + 3)
    let A := cardVariety4 p m C
    5 * A ≥ 4 * p ^ (2 * m + 2) ∧
    G * energyVariety4 m (isPrime_pos hp) C ≤ A ^ 4 + 8 * p ^ (7 * m + 10) ∧
    p ^ 6 * pattern4CountVariety4 m (isPrime_pos hp) C 1 2 3 ≤ 2 * G * G :=
  green_problem_13_deterministic_alpha6 hp hp5 hm hrootless

theorem ch_variety4_all_4patterns_count_bound {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (s1 s2 s3 : Nat)
    (hs1 : s1 % p ≠ 0) (hs2 : s2 % p ≠ 0) (hs3 : s3 % p ≠ 0)
    (h12 : s1 % p ≠ s2 % p) (h13 : s1 % p ≠ s3 % p) (h23 : s2 % p ≠ s3 % p) :
    pattern4CountVariety4 m (isPrime_pos hp) (cubicNormFp p (isPrime_pos hp) a b) s1 s2 s3 ≤
      p ^ (4 * m) + 4 * p ^ (3 * m + 3) :=
  variety4_all_4patterns_count_bound hp hp5 hm hrootless s1 s2 s3 hs1 hs2 hs3 h12 h13 h23

theorem ch_quarticNormInt_anisotropic {p : Nat} (hp : IsPrime p) {g : Int}
    (hg_ns : ∀ z : Nat, ((z : Int) * z - g) % (p : Int) ≠ 0)
    (hmg_ns : ∀ z : Nat, ((z : Int) * z - (-g)) % (p : Int) ≠ 0)
    (u0 u1 u2 u3 : Int)
    (hN : (p : Int) ∣ quarticNormInt g u0 u1 u2 u3) :
    (p : Int) ∣ u0 ∧ (p : Int) ∣ u1 ∧ (p : Int) ∣ u2 ∧ (p : Int) ∣ u3 :=
  quarticNormInt_anisotropic hp hg_ns hmg_ns u0 u1 u2 u3 hN

theorem ch_trilinear_permanent_u3_count_all_primes {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    countPermCofactorsZero p = 5 * p ^ 3 - 6 * p ^ 2 + 3 * p - 1 ∧
    countPermCofactorsZero p < p ^ 6 :=
  trilinear_permanent_u3_count_all_primes hp hp3

/-! ### Pillar 2: Sharp Non-Abelian Schoen K⁴-BSG & Shao Almost-All BSG -/

theorem ch_mulEnergy_prod_le_quot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    mulEnergyProd G A ≤ mulEnergyRightQuot G A :=
  mulEnergy_prod_le_quot G A

theorem ch_shao_almost_all_bsg_nonabelian {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K p q : Nat} (hK : 0 < K) (hp : 0 < p) (hq : 0 < q) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyRightQuot G A) :
    ∃ t0 : Fin N,
      let B := shiftInter G A t0
      cardSet A < 4 * K * cardSet B ∧
      q * badPairCount G A B (2 * K * q) p < p * (cardSet B * cardSet B) :=
  shao_almost_all_bsg_nonabelian G A hK hp hq hA hE

theorem ch_schoen_sharp_k4_bsg_nonabelian {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K : Nat} (hK : 0 < K) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyRightQuot G A) :
    ∃ A' : Fin N → Bool,
      (∀ x : Fin N, A' x = true → A x = true) ∧
      cardSet A < 8 * K * cardSet A' ∧
      cardSet (quotSet G A') ≤ 2048 * K ^ 3 * cardSet A ∧
      cardSet (quotSet G A') ≤ 16384 * K ^ 4 * cardSet A' :=
  schoen_sharp_k4_bsg_nonabelian G A hK hA hE

theorem ch_schoen_sharp_k4_bsg_of_prod_energy {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K : Nat} (hK : 0 < K) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyProd G A) :
    ∃ A' : Fin N → Bool,
      (∀ x : Fin N, A' x = true → A x = true) ∧
      cardSet A < 8 * K * cardSet A' ∧
      cardSet (quotSet G A') ≤ 2048 * K ^ 3 * cardSet A ∧
      cardSet (quotSet G A') ≤ 16384 * K ^ 4 * cardSet A' :=
  schoen_sharp_k4_bsg_of_prod_energy G A hK hA hE

/-! ### Pillar 3: Ruzsa (2005) QC₅-Free Behrend Spheres & All-Degree PC_{2d+1} Obstructions -/

theorem ch_behrend_sphere_pc_2d1_free : ∀ (d : Nat) {D : Nat}
    (c : Fin (d + 1) → Fin D → Int) (R : Int),
    (∀ j : Nat, j ≤ 2 * d → sqNormZ (polyCurve c j) = R) →
    ∀ (r : Fin (d + 1)), 1 ≤ r.val → ∀ i : Fin D, c r i = 0 :=
  behrend_sphere_pc_2d1_free

theorem ch_ruzsa_qc5_free_interval_behrend {D M : Nat} (hM : 2 ≤ M) :
    ∃ R : Nat, R ≤ D * (M - 1) ^ 2 ∧
      M ^ D ≤ (D * (M - 1) ^ 2 + 1) * sphereCard M D R ∧
      (∀ v : Fin D → Fin M, sqNormNat v = R → baseProj (8 * M) (fun i => (v i).val) < (8 * M) ^ D) ∧
      (∀ v0 v1 v2 v3 v4 : Fin D → Fin M,
        sqNormNat v0 = R → sqNormNat v1 = R → sqNormNat v2 = R → sqNormNat v3 = R → sqNormNat v4 = R →
        baseProj (8 * M) (fun i => (v0 i).val) + 3 * baseProj (8 * M) (fun i => (v2 i).val) =
          3 * baseProj (8 * M) (fun i => (v1 i).val) + baseProj (8 * M) (fun i => (v3 i).val) →
        baseProj (8 * M) (fun i => (v1 i).val) + 3 * baseProj (8 * M) (fun i => (v3 i).val) =
          3 * baseProj (8 * M) (fun i => (v2 i).val) + baseProj (8 * M) (fun i => (v4 i).val) →
        v0 = v1 ∧ v1 = v2 ∧ v2 = v3 ∧ v3 = v4) :=
  ruzsa_qc5_free_interval_behrend hM

theorem ch_quadratic_pullback_fiveAP_obstruction (Λ : Int → Prop)
    (hΛ : ∀ y0 y1 y2 y3 y4 : Int,
      Λ y0 → Λ y1 → Λ y2 → Λ y3 → Λ y4 → isQC5Z y0 y1 y2 y3 y4 →
      y0 = y1 ∧ y1 = y2 ∧ y2 = y3 ∧ y3 = y4)
    {a2 a1 a0 : Int} (ha2 : a2 ≠ 0) (x d : Int)
    (h0 : Λ (a2 * x * x + a1 * x + a0))
    (h1 : Λ (a2 * (x + d) * (x + d) + a1 * (x + d) + a0))
    (h2 : Λ (a2 * (x + 2 * d) * (x + 2 * d) + a1 * (x + 2 * d) + a0))
    (h3 : Λ (a2 * (x + 3 * d) * (x + 3 * d) + a1 * (x + 3 * d) + a0))
    (h4 : Λ (a2 * (x + 4 * d) * (x + 4 * d) + a1 * (x + 4 * d) + a0)) :
    d = 0 :=
  quadratic_pullback_fiveAP_obstruction Λ hΛ ha2 x d h0 h1 h2 h3 h4

/-! ### Pillar 4: Skewed {0, 1, 2, 4} (B18) & Off-Diagonal 4-APs (B04) -/

theorem ch_skewed_0124_unique_collapse_prime5 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    (∃ a b c d : Nat,
      inSet0124 a ∧ inSet0124 b ∧ inSet0124 c ∧ inSet0124 d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      isAP4Mod p a b c d) ↔ p = 5 :=
  skewed_0124_unique_collapse_prime5 hp hp5

theorem ch_r_skew_z11_eq_4 :
    (∃ S : Fin 11 → Bool, subsetCard S = 4 ∧ properPatFree 11 (by omega) [0, 1, 2, 4] S) ∧
    (∀ S : Fin 11 → Bool, properPatFree 11 (by omega) [0, 1, 2, 4] S → subsetCard S ≤ 4) :=
  r_skew_z11_eq_4

theorem ch_r_4ap_z11_eq_6 :
    (∃ S : Fin 11 → Bool, subsetCard S = 6 ∧ properPatFree 11 (by omega) [0, 1, 2, 3] S) ∧
    (∀ S : Fin 11 → Bool, properPatFree 11 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 6) :=
  r_4ap_z11_eq_6

theorem ch_r_skew_z17_eq_7 :
    (∃ S : Fin 17 → Bool, subsetCard S = 7 ∧ properPatFree 17 (by omega) [0, 1, 2, 4] S) ∧
    (∀ S : Fin 17 → Bool, properPatFree 17 (by omega) [0, 1, 2, 4] S → subsetCard S ≤ 7) :=
  r_skew_z17_eq_7

theorem ch_r_4ap_z17_eq_8 :
    (∃ S : Fin 17 → Bool, subsetCard S = 8 ∧ properPatFree 17 (by omega) [0, 1, 2, 3] S) ∧
    (∀ S : Fin 17 → Bool, properPatFree 17 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 8) :=
  r_4ap_z17_eq_8

theorem ch_skewed_0124_gvn_coprime6 {N : Nat} (hN5 : 5 ≤ N) (hodd : N % 2 = 1) (hndiv3 : N % 3 ≠ 0)
    {M : Int} (hM : 0 ≤ M)
    (f0 f1 f2 f3 : Fin N → Int)
    (hf0 : ∀ x, f0 x * f0 x ≤ M * M)
    (hf1 : ∀ x, f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, f2 x * f2 x ≤ M * M) :
    (pat4CountZ N 1 2 4 (by omega) f0 f1 f2 f3) ^ 8 ≤
      (M ^ 24) * ((N : Int) ^ 12) * gowersU3Z N (by omega) f3 :=
  skewed_0124_gvn_coprime6 hN5 hodd hndiv3 hM f0 f1 f2 f3 hf0 hf1 hf2

theorem ch_offdiag_z6n_half_density_zero_4ap {n : Nat} (hn : 1 ≤ n) :
    (∀ slot : Nat,
      sumVecN 6 n (fun x => if offDiagZ6 slot hn x then 1 else 0) = 3 * 6 ^ (n - 1)) ∧
    (∀ (x d : Fin n → Fin 6),
      ¬(offDiagZ6 0 hn x = true ∧
        offDiagZ6 1 hn (vecAddFp (by omega : 0 < 6) x d) = true ∧
        offDiagZ6 2 hn (vecAddFp (by omega : 0 < 6) x (vecSmulFp (by omega : 0 < 6) 2 d)) = true ∧
        offDiagZ6 3 hn (vecAddFp (by omega : 0 < 6) x (vecSmulFp (by omega : 0 < 6) 3 d)) = true)) :=
  offdiag_z6n_half_density_zero_4ap hn

theorem ch_offdiag_fpn_const_density_zero_4ap {p n : Nat} (hp6 : 6 ≤ p) (hn : 1 ≤ n) :
    let L := p / 6
    (sumVecN p n (fun x => if offDiagFpA01 p hn x then 1 else 0) = L * p ^ (n - 1)) ∧
    (sumVecN p n (fun x => if offDiagFpA3 p hn x then 1 else 0) = (p - 5 * L) * p ^ (n - 1)) ∧
    (L ≤ p - 5 * L) ∧
    (∀ (x d : Fin n → Fin p),
      ¬(offDiagFpA01 p hn x = true ∧
        offDiagFpA01 p hn (vecAddFp (by omega : 0 < p) x d) = true ∧
        offDiagFpA3 p hn (vecAddFp (by omega : 0 < p) x (vecSmulFp (by omega : 0 < p) 3 d)) = true)) :=
  offdiag_fpn_const_density_zero_4ap hp6 hn

end Challenge
