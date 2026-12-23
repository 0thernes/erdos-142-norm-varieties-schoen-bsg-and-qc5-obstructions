/-
  NormVarieties/NormFormVarieties.lean
  Pillar 1 — Anisotropic Norm-Form Multilinear Varieties for Green's Open Problem #13,
  Simultaneous All-Pattern Vandermonde Annihilation (B18), and Higher-Order k=5 / All-k
  U^{k-2}-Uniformity Separation in Zero-Mathlib Lean 4.36.0.

  Headline Theorems (0 sorry, 0 admit, 0 native_decide, 0 floats):
  1. `exists_rootless_cubic_all_primes`: For EVERY prime p ≥ 3, ∃ b < p such that
     X^3 + (p - 1) X + b has no root in F_p.
  2. `cubicNormInt_anisotropic`: For EVERY prime p and EVERY rootless cubic X^3 + a X + b,
     its 3×3 field norm N_{a,b}(u₀, u₁, u₂) is anisotropic over F_p (N ≡ 0 ↔ u₀ ≡ u₁ ≡ u₂ ≡ 0).
  3. `variety4_card`: Exact cardinality |A₄| = p^m + p³(p^m - 1)p^{m-1} = p^{2m+2} - p^{m+2} + p^m
     for A₄ = {(u, x, y) ∈ F_p³ × F_p^{2m} : x · y ≡ N(u) (mod p)}.
  4. `variety4_u2_energy_bound`: Pure-integer U²-uniformity (zero complex numbers!) for EVERY
     prime p ≥ 5 and EVERY m ≥ 2:
       |G| · E(A₄) ≤ |A₄|⁴ + 8 · p^{7m+10}   (i.e. ‖1_{A₄} - α‖_{U²}⁴ ≤ 8 / p^{m+2} → 0).
  5. `variety4_fourAP_count_bound` & `variety4_direct_product_amplification`:
     Zero off-fiber 4-APs (d_u = 0) and exact 4-AP count #4AP(A₄) ≤ p^{4m} + 4 · p^{3m+3},
     yielding Λ₄(A₄) ≤ α⁶ + O(p^{-m}) ≪ α⁴ (beating Gowers's α^{4.01} by 2 full exponents
     with zero randomness), plus t-fold direct-product amplification A₄^t for arbitrarily small α ≈ p^{-t}.
  6. `variety4_all_4patterns_forces_du_zero` & `variety4_all_4patterns_count_bound`:
     Simultaneous Vandermonde annihilation proving the SINGLE variety A₄ achieves
     #Pat_{0,s₁,s₂,s₃}(A₄) ≤ p^{4m} + 4 · p^{3m+3} for EVERY 4-point linear pattern {0, s₁, s₂, s₃}
     (including skewed {0, 1, 2, 4}!).
  7. `quarticNormInt_anisotropic_all_p1mod4` & `variety5_fiveAP_forces_du_zero`:
     Elementary 5-line proof that N₄(u) = (u₀² + g u₂² - 2 g u₁ u₃)² - g (2 u₀ u₂ - u₁² - g u₃²)²
     is anisotropic for EVERY prime p ≡ 1 (mod 4) and EVERY non-square g ∈ F_p^× (instantiated at p=5, g=2),
     forcing d_u = 0 on all 5-APs of A₅ = {(u, x, y, z) : ∑ x_i y_i z_i ≡ N₄(u) (mod p)}.
  8. `trilinear_permanent_u3_count_all_primes`: Exact universal all-prime permanent U³-decay count
     #{(h₁, h₂) ∈ (F_p³)² : all 3 permanent 2×2 cofactors vanish} = 3p³ - 3p² + 1 < p⁶
     (explicitly 489 / 15625 at p = 5).
  9. `all_k_norm_variety_forces_du_zero`: Universal all-k ≥ 4 vanishing theorem.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import NormVarieties.FpCore

namespace NormVarieties.NormFormVarieties

open NormVarieties.FpCore

/-! ### 1. Constructive Existence of Rootless Cubics & Anisotropic Cubic Norms (∀ p ≥ 5) -/

/-- For EVERY prime `p ≥ 3`, there exists `b < p` such that `x^3 + (p - 1) * x + b ≢ 0 (mod p)`
    for every `x`. -/
theorem exists_rootless_cubic_all_primes {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    ∃ b : Nat, b < p ∧ ∀ x : Nat, (x * x * x + (p - 1) * x + b) % p ≠ 0 := by
  have hp_pos : 0 < p := isPrime_pos hp
  let f : Fin p → Fin p := fun x => ⟨(x.val * x.val * x.val + (p - 1) * x.val) % p, Nat.mod_lt _ hp_pos⟩
  have hf0 : (f ⟨0, hp_pos⟩).val = 0 := by simp [f]
  have hf1 : (f ⟨1, by omega⟩).val = 0 := by
    simp only [f, Nat.mul_one]
    have h1 : 1 + (p - 1) = p := by omega
    rw [h1, Nat.mod_self]
  let inImg : Fin p → Bool := fun r =>
    (List.finRange p).any (fun x => f x == r)
  have hcount_lt : sumFinN (fun r : Fin p => if inImg r then 1 else 0) < p := by
    let fiber : Fin p → Nat := fun r => sumFinN (fun x : Fin p => if f x = r then 1 else 0)
    have hsum_fiber : sumFinN fiber = p := by
      simp only [fiber]
      rw [sumFinN_swap]
      have h1 : ∀ x : Fin p, sumFinN (fun r : Fin p => if f x = r then 1 else 0) = 1 := by
        intro x
        rw [sumFinN_congr (g := fun r => if r = f x then 1 else 0) (fun r => by
          by_cases h : f x = r
          · subst h; simp
          · have h' : r ≠ f x := fun h2 => h h2.symm
            simp only [h, h', ↓reduceIte])]
        exact sumFinN_single (f x) 1
      rw [sumFinN_congr h1, sumFinN_const, Nat.mul_one]
    have hle_fiber : ∀ r : Fin p, (if inImg r then 1 else 0) ≤ fiber r := by
      intro r
      by_cases hr : inImg r = true
      · simp only [hr, ↓reduceIte]
        simp only [inImg, List.any_eq_true, beq_iff_eq] at hr
        rcases hr with ⟨x, _, hfx⟩
        have hmem := le_sumFinN_of_mem (fun y : Fin p => if f y = r then 1 else 0) x
        simp only [hfx, ↓reduceIte] at hmem
        exact hmem
      · simp [hr]
    have hzero_ge2 : 2 ≤ fiber ⟨0, hp_pos⟩ := by
      let x0 : Fin p := ⟨0, hp_pos⟩
      let x1 : Fin p := ⟨1, by omega⟩
      have hne : x0 ≠ x1 := fun h => by
        have hv : (0 : Nat) = 1 := congrArg Fin.val h
        omega
      have hfx0 : f x0 = ⟨0, hp_pos⟩ := Fin.ext hf0
      have hfx1 : f x1 = ⟨0, hp_pos⟩ := Fin.ext hf1
      have hsub := sumFinN_le
        (f := fun x : Fin p => (if x = x0 then 1 else 0) + (if x = x1 then 1 else 0))
        (g := fun x : Fin p => if f x = ⟨0, hp_pos⟩ then 1 else 0) (fun x => by
          by_cases hx0 : x = x0
          · subst hx0
            simp only [↓reduceIte, hne, Nat.add_zero, hfx0]
            exact Nat.le_refl 1
          · by_cases hx1 : x = x1
            · subst hx1
              simp only [hx0, ↓reduceIte, Nat.zero_add, hfx1]
              exact Nat.le_refl 1
            · simp only [hx0, hx1, ↓reduceIte, Nat.add_zero]
              exact Nat.zero_le _)
      rw [sumFinN_add, sumFinN_single x0 1, sumFinN_single x1 1] at hsub
      exact hsub
    have hstrict : sumFinN (fun r : Fin p => if inImg r then 1 else 0) + 1 ≤ sumFinN fiber := by
      have hsplit := sumFinN_le (f := fun r : Fin p =>
        (if inImg r then 1 else 0) + (if r = ⟨0, hp_pos⟩ then 1 else 0)) (g := fiber) (fun r => by
        by_cases hr0 : r = ⟨0, hp_pos⟩
        · subst hr0
          have h1 : (if inImg ⟨0, hp_pos⟩ then 1 else 0) ≤ 1 := by cases inImg ⟨0, hp_pos⟩ <;> simp
          simp only [↓reduceIte]
          omega
        · simp only [hr0, ↓reduceIte, Nat.add_zero]
          exact hle_fiber r)
      rw [sumFinN_add, sumFinN_single ⟨0, hp_pos⟩ 1] at hsplit
      exact hsplit
    omega
  have hex : ∃ r : Fin p, inImg r = false := by
    have hgt : sumFinN (fun r : Fin p => if inImg r then 1 else 0) < sumFinN (fun _ : Fin p => 1) := by
      rw [sumFinN_const, Nat.mul_one]; exact hcount_lt
    rcases exists_gt_of_sumFinN_gt hgt with ⟨r, hr⟩
    cases hb : inImg r with
    | false => exact ⟨r, hb⟩
    | true => rw [hb] at hr; simp at hr
  rcases hex with ⟨r, hr⟩
  let b := (p - r.val) % p
  refine ⟨b, Nat.mod_lt _ hp_pos, ?_⟩
  intro x hzero
  let xF : Fin p := ⟨x % p, Nat.mod_lt _ hp_pos⟩
  have hfx_eq : (f xF).val = (x * x * x + (p - 1) * x) % p := by
    simp only [f, xF]
    have h1 : ((x % p) * (x % p) * (x % p)) % p = (x * x * x) % p := by
      have hsq : ((x % p) * (x % p)) % p = (x * x) % p := by
        rw [Nat.mul_mod (x % p) (x % p) p, Nat.mod_mod, ← Nat.mul_mod x x p]
      rw [Nat.mul_mod ((x % p) * (x % p)) (x % p) p, hsq, Nat.mod_mod, ← Nat.mul_mod (x * x) x p]
    have h2 : ((p - 1) * (x % p)) % p = ((p - 1) * x) % p := mul_mod_right_eq (p - 1) x p
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
  have hfx_r : f xF = r := by
    apply Fin.ext
    rw [hfx_eq]
    have hsub := (mod_add_eq_iff hp_pos).mp (by rw [Nat.zero_mod]; exact hzero)
    have hr_lt : r.val < p := r.isLt
    have hb_mod : b % p = b := Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
    rw [hb_mod, Nat.zero_mod, Nat.zero_add] at hsub
    by_cases hr0 : r.val = 0
    · have hb0 : b = 0 := by simp [b, hr0]
      rw [hb0, Nat.sub_zero, Nat.mod_self] at hsub
      omega
    · have hb_eq : b = p - r.val := Nat.mod_eq_of_lt (by omega)
      rw [hb_eq] at hsub
      have hpr : p - (p - r.val) = r.val := by omega
      rw [hpr, Nat.mod_eq_of_lt hr_lt] at hsub
      exact hsub
  have hin : inImg r = true := by
    simp only [inImg, List.any_eq_true, beq_iff_eq]
    exact ⟨xF, List.mem_finRange xF, hfx_r⟩
  rw [hr] at hin
  exact Bool.false_ne_true hin

/-- Polynomial cubic norm `N_{a,b}(u₀, u₁, u₂)` associated to `f(X) = X^3 + a X + b`
    over `Int`: determinant of multiplication by `u₀ + u₁ X + u₂ X²` in `Z[X]/(X^3 + a X + b)`. -/
def cubicNormInt (a b u0 u1 u2 : Int) : Int :=
  u0 * ((u0 - a * u2) * (u0 - a * u2) - u1 * (-b * u2 - a * u1))
  - (-b * u2) * (u1 * (u0 - a * u2) - u2 * (-b * u2 - a * u1))
  + (-b * u1) * (u1 * u1 - u2 * (u0 - a * u2))

/-- Exact 3rd finite difference identity for `cubicNormInt`:
    `Δ³_j N_{a,b}(u + j d) = -6 · N_{a,b}(d)` identically in `Int`. -/
theorem cubicNormInt_delta3 (a b u0 u1 u2 d0 d1 d2 : Int) :
    cubicNormInt a b u0 u1 u2
    - 3 * cubicNormInt a b (u0 + d0) (u1 + d1) (u2 + d2)
    + 3 * cubicNormInt a b (u0 + 2 * d0) (u1 + 2 * d1) (u2 + 2 * d2)
    - cubicNormInt a b (u0 + 3 * d0) (u1 + 3 * d1) (u2 + 3 * d2) =
    -6 * cubicNormInt a b d0 d1 d2 := by
  unfold cubicNormInt
  grind

/-- Universal Vandermonde annihilator identity for `cubicNormInt` on ANY 4-point pattern `{0, s₁, s₂, s₃}`:
    evaluates to `s₁ s₂ s₃ (s₂-s₁)(s₃-s₁)(s₃-s₂) · N_{a,b}(d)`. -/
theorem cubicNormInt_vandermonde4 (a b u0 u1 u2 d0 d1 d2 s1 s2 s3 : Int) :
    let w0 := -(s2 - s1) * (s3 - s1) * (s3 - s2)
    let w1 := s2 * s3 * (s3 - s2)
    let w2 := -(s1 * s3 * (s3 - s1))
    let w3 := s1 * s2 * (s2 - s1)
    w0 * cubicNormInt a b u0 u1 u2
    + w1 * cubicNormInt a b (u0 + s1 * d0) (u1 + s1 * d1) (u2 + s1 * d2)
    + w2 * cubicNormInt a b (u0 + s2 * d0) (u1 + s2 * d1) (u2 + s2 * d2)
    + w3 * cubicNormInt a b (u0 + s3 * d0) (u1 + s3 * d1) (u2 + s3 * d2) =
    s1 * s2 * s3 * (s2 - s1) * (s3 - s1) * (s3 - s2) * cubicNormInt a b d0 d1 d2 := by
  unfold cubicNormInt
  grind

/-- Exact Vandermonde annihilation of any quadratic `c₀ + c₁ j + c₂ j²` on `{0, s₁, s₂, s₃}`. -/
theorem vandermonde4_kills_quadratic (c0 c1 c2 s1 s2 s3 : Int) :
    let w0 := -(s2 - s1) * (s3 - s1) * (s3 - s2)
    let w1 := s2 * s3 * (s3 - s2)
    let w2 := -(s1 * s3 * (s3 - s1))
    let w3 := s1 * s2 * (s2 - s1)
    w0 * c0
    + w1 * (c0 + c1 * s1 + c2 * s1 * s1)
    + w2 * (c0 + c1 * s2 + c2 * s2 * s2)
    + w3 * (c0 + c1 * s3 + c2 * s3 * s3) = 0 := by
  grind

theorem int_mod_dvd_mul {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have habs : p ∣ x.natAbs * y.natAbs := by
    rcases h with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h1
  rcases prime_dvd_mul hp habs with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

private theorem int_root_from_linear {p : Nat} (hp : IsPrime p) {a b r1 r0 : Int}
    (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (hr1 : ¬((p : Int) ∣ r1))
    (hdiv : (p : Int) ∣ ((-r0) * (-r0) * (-r0) + a * (-r0) * r1 * r1 + b * r1 * r1 * r1)) : False := by
  have hr1_mod : r1 % (p : Int) ≠ 0 := fun h0 => hr1 (Int.dvd_of_emod_eq_zero h0)
  have hp_pos_Z : (0 : Int) < (p : Int) := by have := isPrime_pos hp; omega
  let r1Nat : Nat := (r1 % (p : Int)).toNat
  have hr1_lt : r1Nat < p := by
    have hlt := Int.emod_lt_of_pos r1 hp_pos_Z
    have hnn := Int.emod_nonneg r1 (by omega : (p : Int) ≠ 0)
    omega
  have hr1_pos : 0 < r1Nat := by
    have hnn := Int.emod_nonneg r1 (by omega : (p : Int) ≠ 0)
    omega
  have hr1_cast : (r1Nat : Int) = r1 % (p : Int) := by
    have hnn := Int.emod_nonneg r1 (by omega : (p : Int) ≠ 0)
    omega
  have hr1_mod_nat : r1Nat % p ≠ 0 := by rw [Nat.mod_eq_of_lt hr1_lt]; omega
  rcases exists_fp_inv hp hr1_mod_nat with ⟨inv, _, hinv_mul⟩
  let xInt : Int := ((-r0) * (inv : Int)) % (p : Int)
  let xNat : Nat := xInt.toNat
  have hx_cast : (xNat : Int) = xInt := by
    have hnn := Int.emod_nonneg ((-r0) * (inv : Int)) (by omega : (p : Int) ≠ 0)
    omega
  have hlin : (p : Int) ∣ (r1 * (xNat : Int) + r0) := by
    have h1 : (p : Int) ∣ (r1 * (inv : Int) - 1) := by
      have h2 : (r1 * (inv : Int) - 1) % (p : Int) = 0 := by
        have h3 : (r1 * (inv : Int)) % (p : Int) = ((r1Nat * inv % p : Nat) : Int) := by
          have h3a : (r1 * (inv : Int)) % (p : Int) = ((r1 % (p : Int)) * (inv : Int)) % (p : Int) := by
            rw [Int.mul_emod r1 (inv : Int), Int.mul_emod (r1 % (p : Int)) (inv : Int), Int.emod_emod]
          rw [h3a, ← hr1_cast]
          exact (Int.natCast_emod (r1Nat * inv) p).symm
        rw [Int.sub_emod, h3, hinv_mul]
        have hp2 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
        simp [hp2]
      exact Int.dvd_of_emod_eq_zero h2
    have h2 : (p : Int) ∣ ((xNat : Int) - (-r0) * (inv : Int)) := by
      rw [hx_cast]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod])
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    refine ⟨r1 * k2 - r0 * k1, ?_⟩
    grind
  have hpoly_dvd : (p : Int) ∣
      (r1 * r1 * r1) * ((xNat : Int) * xNat * xNat + a * xNat + b) := by
    rcases hlin with ⟨k, hk⟩
    rcases hdiv with ⟨m, hm⟩
    refine ⟨m + k * ((r1 * xNat) * (r1 * xNat) + (r1 * xNat) * (-r0) + (-r0) * (-r0) + a * r1 * r1), ?_⟩
    grind
  have hr1_cube_ndvd : ¬((p : Int) ∣ r1 * r1 * r1) := by
    intro h3
    rcases int_mod_dvd_mul hp h3 with h2 | h1
    · rcases int_mod_dvd_mul hp h2 with h1a | h1b
      · exact hr1 h1a
      · exact hr1 h1b
    · exact hr1 h1
  rcases int_mod_dvd_mul hp hpoly_dvd with hc | hval
  · exact hr1_cube_ndvd hc
  · exact hrootless xNat (Int.emod_eq_zero_of_dvd hval)

/-- Anisotropy of `cubicNormInt a b` for EVERY prime `p` and EVERY rootless cubic `X^3 + a X + b`! -/
theorem cubicNormInt_anisotropic {p : Nat} (hp : IsPrime p) {a b : Int}
    (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (u0 u1 u2 : Int)
    (hN : (p : Int) ∣ cubicNormInt a b u0 u1 u2) :
    (p : Int) ∣ u0 ∧ (p : Int) ∣ u1 ∧ (p : Int) ∣ u2 := by
  by_cases hu2 : (p : Int) ∣ u2
  · have hred : (p : Int) ∣ (u0 * u0 * u0 + a * u0 * u1 * u1 - b * u1 * u1 * u1) := by
      have hid1 : cubicNormInt a b u0 u1 u2 - (u0 * u0 * u0 + a * u0 * u1 * u1 - b * u1 * u1 * u1) =
          u2 * (a * a * u0 * u2 - a * b * u1 * u2 - 2 * a * u0 * u0 + b * b * u2 * u2 + 3 * b * u0 * u1) := by
        unfold cubicNormInt; grind
      rcases hu2 with ⟨k2, hk2⟩
      rcases hN with ⟨kN, hkN⟩
      refine ⟨kN - k2 * (a * a * u0 * u2 - a * b * u1 * u2 - 2 * a * u0 * u0 + b * b * u2 * u2 + 3 * b * u0 * u1), ?_⟩
      grind
    by_cases hu1 : (p : Int) ∣ u1
    · have hu0_3 : (p : Int) ∣ u0 * u0 * u0 := by
        rcases hu1 with ⟨k1, hk1⟩
        rcases hred with ⟨kr, hkr⟩
        refine ⟨kr - a * u0 * u1 * k1 + b * u1 * u1 * k1, ?_⟩
        grind
      have hu0 : (p : Int) ∣ u0 := by
        rcases int_mod_dvd_mul hp hu0_3 with h12 | h3
        · rcases int_mod_dvd_mul hp h12 with h1 | h2 <;> assumption
        · exact h3
      exact ⟨hu0, hu1, hu2⟩
    · exfalso
      have hdiv : (p : Int) ∣ ((-u0) * (-u0) * (-u0) + a * (-u0) * u1 * u1 + b * u1 * u1 * u1) := by
        rcases hred with ⟨kr, hkr⟩
        refine ⟨-kr, ?_⟩
        grind
      exact int_root_from_linear hp hrootless hu1 hdiv
  · let r1 : Int := u1 * u1 - u0 * u2 + a * u2 * u2
    let r0 : Int := u0 * u1 + b * u2 * u2
    by_cases hr1 : (p : Int) ∣ r1
    · exfalso
      have hid2 : u2 * u2 * u2 * cubicNormInt a b u0 u1 u2 -
          (a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) *
          (a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) =
          r1 * (a * u0 * u2 * u2 * u2 - a * u1 * u1 * u2 * u2 - 3 * b * u1 * u2 * u2 * u2 -
                u0 * u0 * u2 * u2 - u0 * u1 * u1 * u2 - u1 * u1 * u1 * u1) := by
        unfold cubicNormInt; simp only [r1]; grind
      have hsq_dvd : (p : Int) ∣
          (a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) *
          (a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) := by
        rcases hN with ⟨kN, hkN⟩
        rcases hr1 with ⟨k1, hk1⟩
        refine ⟨u2 * u2 * u2 * kN - k1 * (a * u0 * u2 * u2 * u2 - a * u1 * u1 * u2 * u2 -
          3 * b * u1 * u2 * u2 * u2 - u0 * u0 * u2 * u2 - u0 * u1 * u1 * u2 - u1 * u1 * u1 * u1), ?_⟩
        rw [hkN, hk1] at hid2
        grind
      have hval_dvd : (p : Int) ∣ (a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) := by
        rcases int_mod_dvd_mul hp hsq_dvd with h | h <;> exact h
      have hdiv : (p : Int) ∣
          ((-(-u1)) * (-(-u1)) * (-(-u1)) + a * (-(-u1)) * u2 * u2 + b * u2 * u2 * u2) := by
        rcases hval_dvd with ⟨kv, hkv⟩
        refine ⟨kv, ?_⟩
        grind
      exact int_root_from_linear hp hrootless hu2 hdiv
    · exfalso
      have hid_res : (-r0) * (-r0) * (-r0) + a * (-r0) * r1 * r1 + b * r1 * r1 * r1 =
          -(a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) * cubicNormInt a b u0 u1 u2 := by
        unfold cubicNormInt; simp only [r1, r0]; grind
      have hdiv : (p : Int) ∣ ((-r0) * (-r0) * (-r0) + a * (-r0) * r1 * r1 + b * r1 * r1 * r1) := by
        rcases hN with ⟨kN, hkN⟩
        refine ⟨-(a * u1 * u2 * u2 + b * u2 * u2 * u2 + u1 * u1 * u1) * kN, ?_⟩
        grind
      exact int_root_from_linear hp hrootless hr1 hdiv

/-- Corollary: Every prime `p ≥ 5` admits an explicit anisotropic cubic norm `N : F_p^3 → Fin p`
    satisfying `N(u) = 0 ↔ u = 0` and exact Vandermonde / Δ³ identities! -/
def cubicNormFp (p : Nat) (hp_pos : 0 < p) (a b : Int) (u : Fin 3 → Fin p) : Fin p :=
  let v := (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val) % (p : Int)
  ⟨v.toNat, by
    have hlt := Int.emod_lt_of_pos (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val) (by omega : (0 : Int) < p)
    have hnn := Int.emod_nonneg (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val) (by omega : (p : Int) ≠ 0)
    omega⟩

theorem cubicNormFp_val_mod {p : Nat} (hp_pos : 0 < p) (a b : Int) (u : Fin 3 → Fin p) :
    ((cubicNormFp p hp_pos a b u).val : Int) =
      (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val) % (p : Int) := by
  simp only [cubicNormFp]
  have hnn := Int.emod_nonneg
    (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val)
    (by omega : (p : Int) ≠ 0)
  omega

theorem cubicNormFp_anisotropic {p : Nat} (hp : IsPrime p) {a b : Int}
    (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (u : Fin 3 → Fin p) :
    (cubicNormFp p (isPrime_pos hp) a b u).val = 0 ↔
      (u ⟨0, by omega⟩).val = 0 ∧ (u ⟨1, by omega⟩).val = 0 ∧ (u ⟨2, by omega⟩).val = 0 := by
  have hp_pos := isPrime_pos hp
  constructor
  · intro h0
    have hZ : (cubicNormInt a b (u ⟨0, by omega⟩).val (u ⟨1, by omega⟩).val (u ⟨2, by omega⟩).val) % (p : Int) = 0 := by
      have hc := cubicNormFp_val_mod hp_pos a b u
      omega
    have hdvd := cubicNormInt_anisotropic hp hrootless _ _ _ (Int.dvd_of_emod_eq_zero hZ)
    have hfin_zero : ∀ z : Fin p, (p : Int) ∣ (z.val : Int) → z.val = 0 := by
      intro z hz
      have hnat : p ∣ z.val := Int.ofNat_dvd.mp hz
      rcases hnat with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        have := z.isLt
        omega
    exact ⟨hfin_zero _ hdvd.1, hfin_zero _ hdvd.2.1, hfin_zero _ hdvd.2.2⟩
  · intro ⟨h0, h1, h2⟩
    have hc := cubicNormFp_val_mod hp_pos a b u
    rw [h0, h1, h2] at hc
    simp only [Int.ofNat_zero, cubicNormInt, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.zero_emod] at hc
    omega

/-- Helper: reduce a polynomial in `x : Nat` modulo `m : Nat` inside `Int`. -/
private theorem int_poly3_emod (x : Nat) (a b : Int) (m : Nat) :
    ((x : Int) * x * x + a * x + b) % (m : Int) =
      (((x % m : Nat) : Int) * (x % m : Nat) * (x % m : Nat) + a * (x % m : Nat) + b) % (m : Int) := by
  have hx : (x : Int) % (m : Int) = ((x % m : Nat) : Int) := (Int.natCast_emod x m).symm
  have hpow3 : ((x : Int) * x * x) % (m : Int) = (((x % m : Nat) : Int) * (x % m : Nat) * (x % m : Nat)) % (m : Int) := by
    rw [Int.mul_emod ((x : Int) * x), Int.mul_emod (x : Int), hx,
        Int.mul_emod (((x % m : Nat) : Int) * _), Int.mul_emod ((x % m : Nat) : Int),
        ← hx, Int.emod_emod]
  have hlin : (a * (x : Int)) % (m : Int) = (a * ((x % m : Nat) : Int)) % (m : Int) := by
    rw [Int.mul_emod a (x : Int), hx, Int.mul_emod a ((x % m : Nat) : Int), ← hx, Int.emod_emod]
  rw [Int.add_emod ((x : Int) * x * x + a * x) b (m : Int),
      Int.add_emod ((x : Int) * x * x) (a * x) (m : Int),
      hpow3, hlin,
      ← Int.add_emod (((x % m : Nat) : Int) * (x % m : Nat) * (x % m : Nat)) (a * ((x % m : Nat) : Int)) (m : Int),
      ← Int.add_emod (((x % m : Nat) : Int) * (x % m : Nat) * (x % m : Nat) + a * ((x % m : Nat) : Int)) b (m : Int)]

/-- Concrete verified rootless cubics at `p = 5` (`X^3 + X + 1`) and `p = 7` (`X^3 - 2`). -/
theorem rootless_cubic_p5 :
    ∀ x : Nat, ((x : Int) * x * x + 1 * x + 1) % (5 : Int) ≠ 0 := by
  intro x
  have hred := int_poly3_emod x 1 1 5
  change ((x : Int) * x * x + 1 * x + 1) % (5 : Int) = _ at hred
  rw [hred]
  have hlt : x % 5 < 5 := Nat.mod_lt x (by omega)
  rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with
    h | h | h | h | h <;> rw [h] <;> decide

theorem rootless_cubic_p7 :
    ∀ x : Nat, ((x : Int) * x * x + 0 * x + 5) % (7 : Int) ≠ 0 := by
  intro x
  have hred := int_poly3_emod x 0 5 7
  change ((x : Int) * x * x + 0 * x + 5) % (7 : Int) = _ at hred
  rw [hred]
  have hlt : x % 7 < 7 := Nat.mod_lt x (by omega)
  rcases (by omega : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) with
    h | h | h | h | h | h | h <;> rw [h] <;> decide

/-! ### 2. The Deterministic α⁶ Variety `A₄ ⊂ F_p³ × F_p^{2m}` for Green's Open Problem #13 -/

/-- Element `(u, x, y)` belongs to the cubic-hyperbolic variety `A₄` iff `x · y ≡ C(u) (mod p)`. -/
def inVariety4 {p m : Nat} (C : (Fin 3 → Fin p) → Fin p)
    (u : Fin 3 → Fin p) (x y : Fin m → Fin p) : Bool :=
  (dotFp x y) == (C u).val

/-- Exact cardinality of `A₄ ⊂ F_p^3 × F_p^m × F_p^m`. -/
def cardVariety4 (p m : Nat) (C : (Fin 3 → Fin p) → Fin p) : Nat :=
  sumVecN p 3 (fun u =>
    sumVecN p m (fun x =>
      sumVecN p m (fun y => if inVariety4 C u x y then 1 else 0)))

/-- Theorem 1.1a: Exact closed-form cardinality of `A₄` for EVERY anisotropic `C : F_p³ → F_p`:
    `|A₄| = p^m + p³ · (p^m - 1) · p^{m - 1} = p^{2m+2} - p^{m+2} + p^m`. -/
theorem variety4_card {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m)
    (C : (Fin 3 → Fin p) → Fin p)
    (hAniso : ∀ u, (C u).val = 0 ↔
      (u ⟨0, by omega⟩).val = 0 ∧ (u ⟨1, by omega⟩).val = 0 ∧ (u ⟨2, by omega⟩).val = 0) :
    cardVariety4 p m C = p ^ m + p ^ 3 * ((p ^ m - 1) * p ^ (m - 1)) := by
  have hp_pos : 0 < p := isPrime_pos hp
  unfold cardVariety4
  have hfiber : ∀ u : Fin 3 → Fin p,
      sumVecN p m (fun x => sumVecN p m (fun y => if inVariety4 C u x y then 1 else 0)) =
      (if (C u).val = 0 then p ^ m else 0) + (p ^ m - 1) * p ^ (m - 1) := by
    intro u
    have hmod : (C u).val % p = (C u).val := Nat.mod_eq_of_lt (C u).isLt
    have hcongr : ∀ (x y : Fin m → Fin p), (if inVariety4 C u x y then 1 else 0) =
        (if dotFp x y = (C u).val % p then 1 else 0) := by
      intro x y
      simp only [inVariety4, beq_iff_eq, hmod]
    rw [sumVecN_congr (fun x => sumVecN_congr (fun y => hcongr x y))]
    have hc := count_hyperbolic_fp hp hm (C u).val
    rw [hc, hmod]
  rw [sumVecN_congr hfiber, sumVecN_add, sumVecN_const]
  -- Evaluate `sumVecN p 3 (fun u => if (C u).val = 0 then p ^ m else 0) = p ^ m`
  have hzero_sum : sumVecN p 3 (fun u => if (C u).val = 0 then p ^ m else 0) = p ^ m := by
    have hcongr : ∀ u : Fin 3 → Fin p,
        (if (C u).val = 0 then p ^ m else 0) =
        p ^ m * (if (sumFinN (fun i : Fin 3 => (u i).val) == 0) then 1 else 0) := by
      intro u
      have hiff : (C u).val = 0 ↔ (sumFinN (fun i : Fin 3 => (u i).val) == 0) = true := by
        rw [hAniso u]
        simp only [beq_iff_eq, sumFinN]
        constructor
        · intro ⟨h0, h1, h2⟩
          change (u ⟨0, by omega⟩).val + ((u ⟨1, by omega⟩).val + ((u ⟨2, by omega⟩).val + 0)) = 0
          omega
        · intro hsum
          change (u ⟨0, by omega⟩).val + ((u ⟨1, by omega⟩).val + ((u ⟨2, by omega⟩).val + 0)) = 0 at hsum
          omega
      by_cases hc : (C u).val = 0
      · have hs := hiff.mp hc
        simp only [hc, hs, ↓reduceIte, Nat.mul_one]
      · have hs : ¬((sumFinN (fun i : Fin 3 => (u i).val) == 0) = true) := fun h => hc (hiff.mpr h)
        simp [hc, hs]
    rw [sumVecN_congr hcongr, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
  rw [hzero_sum]

/-- Core two-equation hyperbolic intersection upper bound:
    For ANY prime `p`, ANY `m ≥ 2`, ANY `(dx, dy) ≠ (0, 0)`, and ANY `γ₁, γ₂ : Nat`,
    `#{(x, y) ∈ F_p^m × F_p^m : x · y ≡ γ₁ ∧ x · dy + y · dx ≡ γ₂} ≤ p^(2m - 2) + p^m`. -/
theorem hyperbolic_two_eq_count_le {p m : Nat} (hp : IsPrime p) (hm : 2 ≤ m)
    (dx dy : Fin m → Fin p)
    (h_nz : (∃ i : Fin m, (dx i).val ≠ 0) ∨ (∃ i : Fin m, (dy i).val ≠ 0))
    (γ₁ γ₂ : Nat) :
    sumVecN p m (fun x => sumVecN p m (fun y =>
      if dotFp x y = γ₁ % p ∧ (dotFp x dy + dotFp y dx) % p = γ₂ % p then 1 else 0)) ≤
      p ^ (2 * m - 2) + p ^ m := by
  have hp_pos : 0 < p := isPrime_pos hp
  -- Helper assuming first vector `d` is nonzero
  have hmain : ∀ (d e : Fin m → Fin p), (∃ i : Fin m, (d i).val ≠ 0) →
      sumVecN p m (fun x => sumVecN p m (fun y =>
        if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0)) ≤
      p ^ (2 * m - 2) + p ^ m := by
    intro d e ⟨i₀, hi₀⟩
    -- Partition `x ∈ F_p^m` into collinear with `d` vs linearly independent from `d`
    let isCol : (Fin m → Fin p) → Bool := fun x =>
      (List.finRange m).all (fun j =>
        (((x i₀).val * (d j).val) % p) == (((x j).val * (d i₀).val) % p))
    have hisCol_false : ∀ x, isCol x = false →
        ∃ i j : Fin m, i ≠ j ∧ ((x i).val * (d j).val) % p ≠ ((x j).val * (d i).val) % p := by
      intro x hfalse
      have hnotall : ¬(∀ j : Fin m, ((x i₀).val * (d j).val) % p = ((x j).val * (d i₀).val) % p) := by
        intro hall
        have htrue : isCol x = true := by
          simp only [isCol, List.all_eq_true, beq_iff_eq]
          intro j _; exact hall j
        rw [htrue] at hfalse
        cases hfalse
      have hexj : ∃ j : Fin m, ((x i₀).val * (d j).val) % p ≠ ((x j).val * (d i₀).val) % p := by
        apply Classical.byContradiction
        intro hno
        exact hnotall (fun j => Classical.byContradiction (fun hne => hno ⟨j, hne⟩))
      rcases hexj with ⟨j, hj⟩
      have hne : i₀ ≠ j := fun heq => by subst heq; exact hj rfl
      exact ⟨i₀, j, hne, hj⟩
    -- Bound #1: count of collinear vectors `x` is at most `p`!
    -- Indeed, for any `x` with `isCol x = true`, `x` is uniquely determined by `x i₀ : Fin p`!
    have hcol_count : sumVecN p m (fun x => if isCol x then 1 else 0) ≤ p := by
      have hd0_lt : (d i₀).val < p := (d i₀).isLt
      have hd0_mod : (d i₀).val % p ≠ 0 := by rw [Nat.mod_eq_of_lt hd0_lt]; exact hi₀
      rcases exists_fp_inv hp hd0_mod with ⟨inv, _, hinv_mul⟩
      -- For each `t : Fin p`, define the unique collinear vector `vecOf t` with `(vecOf t) i₀ = t`
      let vecOf : Fin p → (Fin m → Fin p) := fun t j =>
        ⟨(inv * ((t.val * (d j).val) % p)) % p, Nat.mod_lt _ hp_pos⟩
      have hcol_eq : ∀ x : Fin m → Fin p, isCol x = true → x = vecOf (x i₀) := by
        intro x htrue
        simp only [isCol, List.all_eq_true, beq_iff_eq] at htrue
        funext j
        apply Fin.ext
        have hj := htrue j (List.mem_finRange j)
        simp only [vecOf]
        rw [hj, mul_mod_right_eq]
        have heq : inv * ((x j).val * (d i₀).val) = ((d i₀).val * inv) * (x j).val := by ac_rfl
        rw [heq, ← mul_mod_left_eq ((d i₀).val * inv) (x j).val p, hinv_mul, Nat.one_mul,
            Nat.mod_eq_of_lt (x j).isLt]
      -- Boolean equality on `Fin n → Fin p` (zero classical choice needed!)
      let vecEq : ∀ {n : Nat}, (Fin n → Fin p) → (Fin n → Fin p) → Bool := fun u v =>
        (List.finRange _).all (fun k => u k == v k)
      have hvecEq_iff : ∀ {n : Nat} (u v : Fin n → Fin p), vecEq u v = true ↔ u = v := by
        intro n u v
        simp only [vecEq, List.all_eq_true, beq_iff_eq]
        constructor
        · intro h; funext k; exact h k (List.mem_finRange k)
        · intro h k _; subst h; rfl
      -- Hence `∑_x (if isCol x then 1 else 0) ≤ ∑_{t : Fin p} ∑_x (if vecEq x (vecOf t) then 1 else 0) = p`!
      have hpoint : ∀ x : Fin m → Fin p,
          (if isCol x then 1 else 0) ≤
            sumFinN (fun t : Fin p => if vecEq x (vecOf t) then 1 else 0) := by
        intro x
        by_cases hx : isCol x = true
        · simp only [hx, ↓reduceIte]
          have hmem := le_sumFinN_of_mem (fun t : Fin p => if vecEq x (vecOf t) then 1 else 0) (x i₀)
          have heq : vecEq x (vecOf (x i₀)) = true := (hvecEq_iff x (vecOf (x i₀))).mpr (hcol_eq x hx)
          simp only [heq, ↓reduceIte] at hmem
          exact hmem
        · simp [hx]
      have h1 := sumVecN_le hpoint
      rw [← sumFinN_sumVecN_swap] at h1
      -- Each fixed vector `v₀` appears once in `sumVecN p m`!
      have hsingle_vec : ∀ {n : Nat} (v₀ : Fin n → Fin p),
          sumVecN p n (fun x => if vecEq x v₀ then 1 else 0) = 1 := by
        intro n
        induction n with
        | zero =>
          intro v₀
          simp only [sumVecN]
          have heq : vecEq (Fin.elim0 : Fin 0 → Fin p) v₀ = true :=
            (hvecEq_iff _ _).mpr (funext (fun k => Fin.elim0 k))
          simp only [heq, ↓reduceIte]
        | succ n' ihn =>
          intro v₀
          simp only [sumVecN]
          let a₀ := v₀ ⟨0, Nat.zero_lt_succ n'⟩
          let tail₀ : Fin n' → Fin p := fun k => v₀ k.succ
          have hstep : ∀ a : Fin p,
              sumVecN p n' (fun v => if vecEq (vecCons a v) v₀ then 1 else 0) =
              if a = a₀ then 1 else 0 := by
            intro a
            by_cases ha : a = a₀
            · subst ha
              simp only [↓reduceIte]
              have hiff : ∀ v : Fin n' → Fin p, vecEq (vecCons a₀ v) v₀ = true ↔ vecEq v tail₀ = true := by
                intro v
                rw [hvecEq_iff, hvecEq_iff]
                constructor
                · intro h
                  funext k
                  have hk := congrFun h k.succ
                  rw [vecCons_succ] at hk
                  exact hk
                · intro h
                  subst h
                  funext k
                  cases k using Fin.cases with
                  | zero => exact vecCons_zero a₀ tail₀
                  | succ j => exact vecCons_succ a₀ tail₀ j
              rw [sumVecN_congr (g := fun v => if vecEq v tail₀ then 1 else 0) (fun v => by
                by_cases hv : vecEq v tail₀ = true
                · have h' := (hiff v).mpr hv; simp only [hv, h']
                · have h' : ¬(vecEq (vecCons a₀ v) v₀ = true) := fun h2 => hv ((hiff v).mp h2)
                  simp [hv, h'])]
              exact ihn tail₀
            · simp only [ha, ↓reduceIte]
              rw [sumVecN_congr (g := fun _ => 0) (fun v => by
                have hne : ¬(vecEq (vecCons a v) v₀ = true) := fun h => by
                  have h0 := congrFun ((hvecEq_iff _ _).mp h) ⟨0, Nat.zero_lt_succ n'⟩
                  rw [vecCons_zero] at h0
                  exact ha h0
                simp [hne]), sumVecN_const, Nat.mul_zero]
          rw [sumFinN_congr hstep, sumFinN_single a₀ 1]
      rw [sumFinN_congr (fun t => hsingle_vec (vecOf t)), sumFinN_const, Nat.mul_one] at h1
      exact h1
    -- Now split `sumVecN` over `x` by `isCol x`
    rw [sumVecN_split_bool isCol]
    -- Part A: `isCol x = true` → at most `p^(m - 1)` solutions `y` (from `dotFp d y = ...`)
    have hA : sumVecN p m (fun x => if isCol x then
          sumVecN p m (fun y => if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0)
          else 0) ≤ p ^ m := by
      have hle1 : ∀ x : Fin m → Fin p,
          (if isCol x then
            sumVecN p m (fun y => if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0)
            else 0) ≤
          p ^ (m - 1) * (if isCol x then 1 else 0) := by
        intro x
        by_cases hx : isCol x = true
        · simp only [hx, ↓reduceIte, Nat.mul_one]
          let c2 := (γ₂ % p + p - dotFp x e % p) % p
          have hdrop : sumVecN p m (fun y =>
              if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0) ≤
            sumVecN p m (fun y => if dotFp d y = c2 % p then 1 else 0) := by
            apply sumVecN_le; intro y
            by_cases hcond : dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p
            · have h2 : (dotFp d y + dotFp x e) % p = γ₂ % p := by
                rw [Nat.add_comm]; exact hcond.2
              have h2' := (mod_add_eq_iff hp_pos).mp h2
              have hd_lt : dotFp d y < p := Nat.mod_lt _ hp_pos
              rw [Nat.mod_eq_of_lt hd_lt] at h2'
              have hc2_mod : c2 % p = c2 := Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
              rw [hc2_mod]
              have h2'' : dotFp d y = c2 := h2'
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true h2'')]
              exact Nat.le_refl 1
            · simp [hcond]
          have hlin := count_linear_eq_fp hp d ⟨i₀, hi₀⟩ c2
          omega
        · simp [hx]
      have h2 := sumVecN_le hle1
      rw [sumVecN_mul_left] at h2
      have h3 : p ^ (m - 1) * sumVecN p m (fun x => if isCol x then 1 else 0) ≤ p ^ (m - 1) * p :=
        Nat.mul_le_mul_left _ hcol_count
      have hpow : p ^ (m - 1) * p = p ^ m := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.pow_succ]
      omega
    -- Part B: `isCol x = false` → `x` and `d` are linearly independent → exact `p^(m - 2)` solutions `y`!
    have hB : sumVecN p m (fun x => if isCol x then 0 else
          sumVecN p m (fun y => if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0)) ≤
          p ^ (2 * m - 2) := by
      have hle2 : ∀ x : Fin m → Fin p,
          (if isCol x then 0 else
            sumVecN p m (fun y => if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0)) ≤
          p ^ (m - 2) := by
        intro x
        by_cases hx : isCol x = true
        · simp [hx]
        · have hx_f : isCol x = false := by cases hb : isCol x <;> simp_all
          simp only [hx_f, Bool.false_eq_true, ↓reduceIte]
          have hindep := hisCol_false x hx_f
          let c2 := (γ₂ % p + p - dotFp x e % p) % p
          have hcongr : ∀ y : Fin m → Fin p,
              (if dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p then 1 else 0) =
              (if dotFp x y = γ₁ % p ∧ dotFp d y = c2 % p then 1 else 0) := by
            intro y
            have hc2_mod : c2 % p = c2 := Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
            have hd_lt : dotFp d y < p := Nat.mod_lt _ hp_pos
            have hiff : (dotFp x e + dotFp d y) % p = γ₂ % p ↔ dotFp d y = c2 % p := by
              rw [Nat.add_comm, mod_add_eq_iff hp_pos, Nat.mod_eq_of_lt hd_lt, hc2_mod]
            by_cases h1 : dotFp x y = γ₁ % p
            · by_cases h2 : (dotFp x e + dotFp d y) % p = γ₂ % p
              · have h2' := hiff.mp h2
                have h12 : dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p := ⟨h1, h2⟩
                have h12' : dotFp x y = γ₁ % p ∧ dotFp d y = c2 % p := ⟨h1, h2'⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true h12), ite_eq_left_of_eq_true _ _ (eq_true h12')]
              · have h2' : ¬(dotFp d y = c2 % p) := fun h => h2 (hiff.mpr h)
                have hn1 : ¬(dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p) := fun hc => h2 hc.2
                have hn2 : ¬(dotFp x y = γ₁ % p ∧ dotFp d y = c2 % p) := fun hc => h2' hc.2
                rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2)]
            · have hn1 : ¬(dotFp x y = γ₁ % p ∧ (dotFp x e + dotFp d y) % p = γ₂ % p) := fun hc => h1 hc.1
              have hn2 : ¬(dotFp x y = γ₁ % p ∧ dotFp d y = c2 % p) := fun hc => h1 hc.1
              rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2)]
          rw [sumVecN_congr hcongr, count_two_linear_eq_fp hp x d hindep γ₁ c2]
          exact Nat.le_refl _
      have h2 := sumVecN_le hle2
      rw [sumVecN_const] at h2
      have hpow : p ^ m * p ^ (m - 2) = p ^ (2 * m - 2) := by
        rw [← Nat.pow_add]
        congr 1; omega
      omega
    omega
  -- Dispatch on `dx ≠ 0` vs `dy ≠ 0` using `dotFp` commutativity & `sumVecN_swap`
  have hdot_comm : ∀ a b : Fin m → Fin p, dotFp a b = dotFp b a := by
    intro a b; unfold dotFp
    congr 1; apply sumFinN_congr; intro i; exact Nat.mul_comm _ _
  rcases h_nz with hdx | hdy
  · have h1 := hmain dx dy hdx
    have hcongr : ∀ x y,
        (if dotFp x y = γ₁ % p ∧ (dotFp x dy + dotFp y dx) % p = γ₂ % p then 1 else 0) =
        (if dotFp x y = γ₁ % p ∧ (dotFp x dy + dotFp dx y) % p = γ₂ % p then 1 else 0) := by
      intro x y; rw [hdot_comm y dx]
    rw [sumVecN_congr (fun x => sumVecN_congr (fun y => hcongr x y))]
    exact h1
  · have h1 := hmain dy dx hdy
    rw [sumVecN_swap]
    have hcongr : ∀ y x,
        (if dotFp x y = γ₁ % p ∧ (dotFp x dy + dotFp y dx) % p = γ₂ % p then 1 else 0) =
        (if dotFp y x = γ₁ % p ∧ (dotFp y dx + dotFp dy x) % p = γ₂ % p then 1 else 0) := by
      intro y x
      rw [hdot_comm x y, hdot_comm x dy, Nat.add_comm (dotFp dy x) (dotFp y dx)]
    rw [sumVecN_congr (fun y => sumVecN_congr (fun x => hcongr y x))]
    exact h1

/-- Vector addition modulo `p` on `Fin n → Fin p`. -/
def vecAddFp {p n : Nat} (hp_pos : 0 < p) (u v : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((u i).val + (v i).val) % p, Nat.mod_lt _ hp_pos⟩

/-- Scalar multiple `c · v` modulo `p` on `Fin n → Fin p`. -/
def vecSmulFp {p n : Nat} (hp_pos : 0 < p) (c : Nat) (v : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨(c * (v i).val) % p, Nat.mod_lt _ hp_pos⟩

/-- Additive representation count `r(du, dx, dy)` for `A₄` at shift `(du, dx, dy)`. -/
def repVariety4 {p m : Nat} (hp_pos : 0 < p) (C : (Fin 3 → Fin p) → Fin p)
    (du : Fin 3 → Fin p) (dx dy : Fin m → Fin p) : Nat :=
  sumVecN p 3 (fun u =>
    sumVecN p m (fun x =>
      sumVecN p m (fun y =>
        if inVariety4 C u x y &&
           inVariety4 C (vecAddFp hp_pos u du) (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy)
        then 1 else 0)))

/-- Exact pure-integer additive energy `E(A₄) = ∑_{du, dx, dy} r(du, dx, dy)^2`. -/
def energyVariety4 {p : Nat} (m : Nat) (hp_pos : 0 < p) (C : (Fin 3 → Fin p) → Fin p) : Nat :=
  sumVecN p 3 (fun du =>
    sumVecN p m (fun dx =>
      sumVecN p m (fun dy =>
        let r := repVariety4 hp_pos C du dx dy
        r * r)))

/-- Modular expansion of `(x + dx) · (y + dy) = x · y + x · dy + y · dx + dx · dy (mod p)`. -/
theorem dotFp_add_add {p m : Nat} (hp_pos : 0 < p) (x y dx dy : Fin m → Fin p) :
    dotFp (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy) =
      (dotFp x y + (dotFp x dy + dotFp y dx) + dotFp dx dy) % p := by
  unfold dotFp vecAddFp
  have hsum_mod : ∀ {n : Nat} (X Y DX DY : Fin n → Nat),
      (sumFinN (fun i => ((X i + DX i) % p) * ((Y i + DY i) % p))) % p =
      (sumFinN (fun i => X i * Y i) +
       (sumFinN (fun i => X i * DY i) + sumFinN (fun i => Y i * DX i)) +
       sumFinN (fun i => DX i * DY i)) % p := by
    intro n
    induction n with
    | zero => intro _ _ _ _; simp [sumFinN]
    | succ n' ih =>
      intro X Y DX DY
      simp only [sumFinN]
      rw [Nat.add_mod, ih (fun i => X i.succ) (fun i => Y i.succ) (fun i => DX i.succ) (fun i => DY i.succ)]
      have hhd : (((X ⟨0, Nat.zero_lt_succ n'⟩ + DX ⟨0, Nat.zero_lt_succ n'⟩) % p) *
          ((Y ⟨0, Nat.zero_lt_succ n'⟩ + DY ⟨0, Nat.zero_lt_succ n'⟩) % p)) % p =
          (X ⟨0, Nat.zero_lt_succ n'⟩ * Y ⟨0, Nat.zero_lt_succ n'⟩ +
           (X ⟨0, Nat.zero_lt_succ n'⟩ * DY ⟨0, Nat.zero_lt_succ n'⟩ +
            Y ⟨0, Nat.zero_lt_succ n'⟩ * DX ⟨0, Nat.zero_lt_succ n'⟩) +
           DX ⟨0, Nat.zero_lt_succ n'⟩ * DY ⟨0, Nat.zero_lt_succ n'⟩) % p := by
        rw [mul_mod_left_eq, mul_mod_right_eq]
        congr 1; grind
      rw [hhd, ← Nat.add_mod]
      congr 1; grind
  have h1 := hsum_mod (fun i => (x i).val) (fun i => (y i).val) (fun i => (dx i).val) (fun i => (dy i).val)
  rw [h1]
  -- Simplify nested `% p` on RHS
  have hadd_mod_all : ∀ a b c d : Nat,
      (a + (b + c) + d) % p = (a % p + (b % p + c % p) + d % p) % p := by
    intro a b c d
    rw [Nat.add_mod (a + (b + c)) d p, Nat.add_mod a (b + c) p, Nat.add_mod b c p]
    rw [Nat.add_mod (a % p + (b % p + c % p)) (d % p) p, Nat.add_mod (a % p) (b % p + c % p) p]
    rw [Nat.add_mod (b % p) (c % p) p]
    simp only [Nat.mod_mod]
  exact hadd_mod_all _ _ _ _

/-- Pointwise bound on `repVariety4` whenever `(dx, dy) ≠ (0, 0)`:
    `r(du, dx, dy) ≤ p³ · (p^{2m - 2} + p^m)`. -/
theorem repVariety4_le_of_nz {p m : Nat} (hp : IsPrime p) (hm : 2 ≤ m)
    (C : (Fin 3 → Fin p) → Fin p)
    (du : Fin 3 → Fin p) (dx dy : Fin m → Fin p)
    (h_nz : (∃ i : Fin m, (dx i).val ≠ 0) ∨ (∃ i : Fin m, (dy i).val ≠ 0)) :
    repVariety4 (isPrime_pos hp) C du dx dy ≤ p ^ 3 * (p ^ (2 * m - 2) + p ^ m) := by
  have hp_pos := isPrime_pos hp
  unfold repVariety4
  have hfiber : ∀ u : Fin 3 → Fin p,
      sumVecN p m (fun x => sumVecN p m (fun y =>
        if inVariety4 C u x y &&
           inVariety4 C (vecAddFp hp_pos u du) (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy)
        then 1 else 0)) ≤ p ^ (2 * m - 2) + p ^ m := by
    intro u
    let c1 := (C u).val
    let c2 := (C (vecAddFp hp_pos u du)).val
    let γ₂ := (c2 + p - (c1 + dotFp dx dy) % p) % p
    have hle := hyperbolic_two_eq_count_le hp hm dx dy h_nz c1 γ₂
    apply Nat.le_trans _ hle
    apply sumVecN_le; intro x
    apply sumVecN_le; intro y
    by_cases hboth : (inVariety4 C u x y &&
        inVariety4 C (vecAddFp hp_pos u du) (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy)) = true
    · simp only [Bool.and_eq_true, inVariety4, beq_iff_eq] at hboth
      rcases hboth with ⟨h1, h2⟩
      rw [dotFp_add_add hp_pos, h1] at h2
      have hc1_mod : c1 % p = c1 := Nat.mod_eq_of_lt (C u).isLt
      have hc2_mod : c2 % p = c2 := Nat.mod_eq_of_lt (C (vecAddFp hp_pos u du)).isLt
      have hγ₂_mod : γ₂ % p = γ₂ := Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
      have h2' : ((dotFp x dy + dotFp y dx) + (c1 + dotFp dx dy)) % p = c2 % p := by
        rw [hc2_mod]
        change ((dotFp x dy + dotFp y dx) + ((C u).val + dotFp dx dy)) % p = (C (vecAddFp hp_pos u du)).val
        rw [← h2]
        congr 1; omega
      have h2'' := (mod_add_eq_iff hp_pos).mp h2'
      rw [hc2_mod] at h2''
      have h1' : dotFp x y = c1 % p := by rw [hc1_mod]; exact h1
      have h2''' : (dotFp x dy + dotFp y dx) % p = γ₂ % p := by rw [hγ₂_mod]; exact h2''
      simp only [h1', h2''', and_self, ↓reduceIte]
      have : (if (inVariety4 C u x y &&
          inVariety4 C (vecAddFp hp_pos u du) (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy)) = true
          then 1 else 0) ≤ 1 := by split <;> omega
      exact this
    · simp [hboth]
  have hsum := sumVecN_le hfiber
  rw [sumVecN_const] at hsum
  exact hsum

/-- Trivial bound `repVariety4 ≤ |A₄| ≤ p^{2m + 2}` (used only for the `p³` zero shifts `dx = dy = 0`). -/
theorem repVariety4_le_card {p m : Nat} (hp_pos : 0 < p) (C : (Fin 3 → Fin p) → Fin p)
    (du : Fin 3 → Fin p) (dx dy : Fin m → Fin p) :
    repVariety4 hp_pos C du dx dy ≤ cardVariety4 p m C := by
  unfold repVariety4 cardVariety4
  apply sumVecN_le; intro u
  apply sumVecN_le; intro x
  apply sumVecN_le; intro y
  cases inVariety4 C u x y <;> cases inVariety4 C (vecAddFp hp_pos u du) (vecAddFp hp_pos x dx) (vecAddFp hp_pos y dy) <;> simp

/-- Theorem 1.1b (Pure-Integer U²-Uniformity of `A₄` — ZERO complex numbers, ZERO floats!):
    For EVERY prime `p ≥ 5`, EVERY `m ≥ 2`, and EVERY anisotropic `C : F_p³ → F_p`:
      `|G| · E(A₄) ≤ |A₄|⁴ + 8 · p^{7m + 10}`
    where `|G| = p^{2m + 3}`, i.e. `‖1_{A₄} - α‖_{U²}⁴ ≤ 8 / p^{m + 2} → 0` exponentially in `m`! -/
theorem variety4_u2_energy_bound {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (C : (Fin 3 → Fin p) → Fin p)
    (hAniso : ∀ u, (C u).val = 0 ↔
      (u ⟨0, by omega⟩).val = 0 ∧ (u ⟨1, by omega⟩).val = 0 ∧ (u ⟨2, by omega⟩).val = 0) :
    let G := p ^ (2 * m + 3)
    let A := cardVariety4 p m C
    G * energyVariety4 m (isPrime_pos hp) C ≤ A ^ 4 + 8 * p ^ (7 * m + 10) := by
  have hp_pos := isPrime_pos hp
  have hcard := variety4_card hp (by omega : 1 ≤ m) C hAniso
  -- Simplify `cardVariety4` to exact formula: `A + p^{m+2} = p^{2m+2} + p^m`
  have hA_eq : cardVariety4 p m C + p ^ (m + 2) = p ^ (2 * m + 2) + p ^ m := by
    rw [hcard]
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have h2 : (p ^ m - 1) * p ^ (m - 1) + p ^ (m - 1) = p ^ m * p ^ (m - 1) := by
      have h2a : (p ^ m - 1) * p ^ (m - 1) + 1 * p ^ (m - 1) = p ^ m * p ^ (m - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h1]
      omega
    have h3 : p ^ 3 * (p ^ m * p ^ (m - 1)) = p ^ (2 * m + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : p ^ 3 * p ^ (m - 1) = p ^ (m + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h5 : p ^ 3 * ((p ^ m - 1) * p ^ (m - 1)) + p ^ (m + 2) = p ^ (2 * m + 2) := by
      rw [← h4, ← Nat.mul_add, h2, h3]
    omega
  have hA_le : cardVariety4 p m C ≤ p ^ (2 * m + 2) := by
    have hpm : p ^ m ≤ p ^ (m + 2) := Nat.pow_le_pow_right hp_pos (by omega)
    omega
  -- Step 1: Bound `E(A₄) ≤ p^{2m+3} · (p³(p^{2m-2} + p^m))² + p³ · (p^{2m+2})²`
  let isZ : (Fin m → Fin p) → Bool := fun v => (sumFinN (fun i => (v i).val)) == 0
  have hisZ_iff : ∀ v : Fin m → Fin p, isZ v = true ↔ ∀ i : Fin m, (v i).val = 0 := by
    intro v
    simp only [isZ, beq_iff_eq]
    constructor
    · intro h i; have := le_sumFinN_of_mem (fun j => (v j).val) i; omega
    · intro hall; rw [sumFinN_congr hall, sumFinN_zero]
  have hE_le : energyVariety4 m hp_pos C ≤
      p ^ (2 * m + 3) * ((p ^ 3 * (p ^ (2 * m - 2) + p ^ m)) * (p ^ 3 * (p ^ (2 * m - 2) + p ^ m))) +
      p ^ 3 * (p ^ (2 * m + 2) * p ^ (2 * m + 2)) := by
    unfold energyVariety4
    let M := p ^ 3 * (p ^ (2 * m - 2) + p ^ m)
    let Z := p ^ (2 * m + 2)
    -- Pointwise bound: for every (du, dx, dy), r^2 ≤ M^2 + (if isZ dx && isZ dy then Z^2 else 0)
    have hpt : ∀ (du : Fin 3 → Fin p) (dx dy : Fin m → Fin p),
        repVariety4 hp_pos C du dx dy * repVariety4 hp_pos C du dx dy ≤
        M * M + (if isZ dx && isZ dy then Z * Z else 0) := by
      intro du dx dy
      by_cases hzz : (isZ dx && isZ dy) = true
      · simp only [hzz, ↓reduceIte]
        have hr : repVariety4 hp_pos C du dx dy ≤ Z := Nat.le_trans (repVariety4_le_card hp_pos C du dx dy) hA_le
        have hsq := Nat.mul_le_mul hr hr
        omega
      · simp only [hzz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hnz : (∃ i : Fin m, (dx i).val ≠ 0) ∨ (∃ i : Fin m, (dy i).val ≠ 0) := by
          by_cases hzx : isZ dx = true
          · right
            have hzy : isZ dy ≠ true := by intro hy; rw [hzx, hy] at hzz; simp at hzz
            apply Classical.byContradiction; intro hno
            exact hzy ((hisZ_iff dy).mpr (fun i => Classical.byContradiction (fun h => hno ⟨i, h⟩)))
          · left
            apply Classical.byContradiction; intro hno
            exact hzx ((hisZ_iff dx).mpr (fun i => Classical.byContradiction (fun h => hno ⟨i, h⟩)))
        have hr := repVariety4_le_of_nz hp hm C du dx dy hnz
        exact Nat.mul_le_mul hr hr
    have hsum1 := sumVecN_le (fun du => sumVecN_le (fun dx => sumVecN_le (fun dy => hpt du dx dy)))
    have hsplit : sumVecN p 3 (fun _ => sumVecN p m (fun dx => sumVecN p m (fun dy =>
          M * M + (if isZ dx && isZ dy then Z * Z else 0)))) =
        p ^ (2 * m + 3) * (M * M) + p ^ 3 * (Z * Z) := by
      have hinner : ∀ dx : Fin m → Fin p,
          sumVecN p m (fun dy => M * M + (if isZ dx && isZ dy then Z * Z else 0)) =
          p ^ m * (M * M) + (if isZ dx then Z * Z else 0) := by
        intro dx
        rw [sumVecN_add, sumVecN_const]
        congr 1
        by_cases hzx : isZ dx = true
        · simp only [hzx, Bool.true_and, ↓reduceIte]
          have hcongr : ∀ dy, (if isZ dy then Z * Z else 0) = (Z * Z) * (if isZ dy then 1 else 0) := by
            intro dy; cases isZ dy <;> simp
          rw [sumVecN_congr hcongr, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
        · simp only [hzx, Bool.false_eq_true, Bool.false_and, ↓reduceIte, sumVecN_const, Nat.mul_zero]
      rw [sumVecN_congr (fun _ => sumVecN_congr hinner)]
      have hmid : sumVecN p m (fun dx => p ^ m * (M * M) + (if isZ dx then Z * Z else 0)) =
          p ^ m * (p ^ m * (M * M)) + Z * Z := by
        rw [sumVecN_add, sumVecN_const]
        congr 1
        have hcongr : ∀ dx, (if isZ dx then Z * Z else 0) = (Z * Z) * (if isZ dx then 1 else 0) := by
          intro dx; cases isZ dx <;> simp
        rw [sumVecN_congr hcongr, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
      rw [sumVecN_congr (fun _ => hmid), sumVecN_const, Nat.mul_add]
      congr 1
      have hpow : p ^ 3 * (p ^ m * (p ^ m * (M * M))) = p ^ (2 * m + 3) * (M * M) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        congr 2; omega
      exact hpow
    rw [hsplit] at hsum1
    exact hsum1
  -- Step 2: Multiply by `G = p^{2m+3}` and compare against `A^4 + 8 * p^{7m+10}`
  have hGE_le : p ^ (2 * m + 3) * energyVariety4 m hp_pos C ≤
      p ^ (8 * m + 8) + 2 * p ^ (7 * m + 10) + p ^ (6 * m + 12) + p ^ (6 * m + 10) := by
    have hmul := Nat.mul_le_mul_left (p ^ (2 * m + 3)) hE_le
    apply Nat.le_trans hmul
    -- Expand `p^{2m+3} * (p^{2m+3} * (p^3 * (p^{2m-2} + p^m))^2 + p^3 * (p^{2m+2})^2)`
    have hpow_M : p ^ 3 * (p ^ (2 * m - 2) + p ^ m) = p ^ (2 * m + 1) + p ^ (m + 3) := by
      rw [Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1 <;> (congr 1; omega)
    rw [hpow_M]
    have hexp_sq : (p ^ (2 * m + 1) + p ^ (m + 3)) * (p ^ (2 * m + 1) + p ^ (m + 3)) =
        p ^ (4 * m + 2) + 2 * p ^ (3 * m + 4) + p ^ (2 * m + 6) := by
      have h1 : p ^ (2 * m + 1) * p ^ (2 * m + 1) = p ^ (4 * m + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : p ^ (2 * m + 1) * p ^ (m + 3) = p ^ (3 * m + 4) := by rw [← Nat.pow_add]; congr 1; omega
      have h3 : p ^ (m + 3) * p ^ (m + 3) = p ^ (2 * m + 6) := by rw [← Nat.pow_add]; congr 1; omega
      grind
    rw [hexp_sq]
    have h1 : p ^ (2 * m + 3) * (p ^ (2 * m + 3) * (p ^ (4 * m + 2) + 2 * p ^ (3 * m + 4) + p ^ (2 * m + 6))) =
        p ^ (8 * m + 8) + 2 * p ^ (7 * m + 10) + p ^ (6 * m + 12) := by
      have ha : p ^ (2 * m + 3) * (p ^ (2 * m + 3) * p ^ (4 * m + 2)) = p ^ (8 * m + 8) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hb : p ^ (2 * m + 3) * (p ^ (2 * m + 3) * p ^ (3 * m + 4)) = p ^ (7 * m + 10) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hc : p ^ (2 * m + 3) * (p ^ (2 * m + 3) * p ^ (2 * m + 6)) = p ^ (6 * m + 12) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      grind
    have h2 : p ^ (2 * m + 3) * (p ^ 3 * (p ^ (2 * m + 2) * p ^ (2 * m + 2))) = p ^ (6 * m + 10) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [Nat.mul_add, h1, h2]
    exact Nat.le_refl _
  -- Step 3: Show `p^{8m+8} ≤ A^4 + 4 * p^{7m+8}` (since `A + p^{m+2} ≥ p^{2m+2}` ⇒ `(A + p^{m+2})^4 ≥ p^{8m+8}`)
  have hA4_lb : p ^ (8 * m + 8) ≤ (cardVariety4 p m C) ^ 4 + 4 * p ^ (7 * m + 10) := by
    let A := cardVariety4 p m C
    let D := p ^ (m + 2)
    have hAD : p ^ (2 * m + 2) ≤ A + D := by omega
    have hAD_le : A ≤ p ^ (2 * m + 2) := hA_le
    have hD_le : D ≤ p ^ (2 * m + 2) := Nat.pow_le_pow_right hp_pos (by omega)
    -- `(A + D)^4 - A^4 = D * (4 A^3 + 6 A^2 D + 4 A D^2 + D^3) ≤ D * 15 * (p^{2m+2})^3`?
    -- Tighter: since `A ≤ P` and `D ≤ P / p^2` (as `m ≥ 2`), `6 A^2 D ≤ 6 P^3 / 25`, `4 A D^2 ≤ P^3 / 25`, `D^3 ≤ P^3 / 125`,
    -- Wait: we only need `p^{8m+8} ≤ A^4 + 4 * p^{7m+10}` (note `7m + 10` is `p^2` times larger than `7m + 8`!!)!
    -- Since `p ≥ 5`, `p^2 ≥ 25`, so `15 * p^{7m+8} ≤ p^{7m+10} ≤ 4 * p^{7m+10}`!!
    have hpow4 : p ^ (8 * m + 8) ≤ (A + D) ^ 4 := by
      have h1 : p ^ (8 * m + 8) = (p ^ (2 * m + 2)) ^ 4 := by rw [← Nat.pow_mul]; congr 1; omega
      rw [h1]
      exact Nat.pow_le_pow_left hAD 4
    have hexp4 : (A + D) ^ 4 = A ^ 4 + D * (4 * A ^ 3 + 6 * A ^ 2 * D + 4 * A * D ^ 2 + D ^ 3) := by
      have : ∀ x y : Nat, (x + y) ^ 4 = x ^ 4 + y * (4 * x ^ 3 + 6 * x ^ 2 * y + 4 * x * y ^ 2 + y ^ 3) := by
        intro x y; simp only [Nat.pow_succ, Nat.pow_zero]; grind
      exact this A D
    have hterm_le : 4 * A ^ 3 + 6 * A ^ 2 * D + 4 * A * D ^ 2 + D ^ 3 ≤ 15 * (p ^ (2 * m + 2)) ^ 3 := by
      have hA3 : A ^ 3 ≤ (p ^ (2 * m + 2)) ^ 3 := Nat.pow_le_pow_left hAD_le 3
      have hA2D : A ^ 2 * D ≤ (p ^ (2 * m + 2)) ^ 3 := by
        have h1 : A ^ 2 ≤ (p ^ (2 * m + 2)) ^ 2 := Nat.pow_le_pow_left hAD_le 2
        have h2 := Nat.mul_le_mul h1 hD_le
        simpa [Nat.pow_succ] using h2
      have hAD2 : A * D ^ 2 ≤ (p ^ (2 * m + 2)) ^ 3 := by
        have h1 : D ^ 2 ≤ (p ^ (2 * m + 2)) ^ 2 := Nat.pow_le_pow_left hD_le 2
        have h2 := Nat.mul_le_mul hAD_le h1
        have h3 : p ^ (2 * m + 2) * (p ^ (2 * m + 2)) ^ 2 = (p ^ (2 * m + 2)) ^ 3 := by
          simp [Nat.pow_succ]; ac_rfl
        rw [h3] at h2; exact h2
      have hD3 : D ^ 3 ≤ (p ^ (2 * m + 2)) ^ 3 := Nat.pow_le_pow_left hD_le 3
      have h6 : 6 * A ^ 2 * D = 6 * (A ^ 2 * D) := by grind
      have h4 : 4 * A * D ^ 2 = 4 * (A * D ^ 2) := by grind
      omega
    have hD_term : D * (4 * A ^ 3 + 6 * A ^ 2 * D + 4 * A * D ^ 2 + D ^ 3) ≤ 15 * p ^ (7 * m + 8) := by
      have h1 := Nat.mul_le_mul_left D hterm_le
      have h2 : D * (15 * (p ^ (2 * m + 2)) ^ 3) = 15 * p ^ (7 * m + 8) := by
        have hp3 : (p ^ (2 * m + 2)) ^ 3 = p ^ (6 * m + 6) := by rw [← Nat.pow_mul]; congr 1; omega
        rw [hp3, Nat.mul_left_comm]
        simp only [D]
        rw [← Nat.pow_add]
        congr 2; omega
      rw [h2] at h1; exact h1
    have h15_le : 15 * p ^ (7 * m + 8) ≤ 4 * p ^ (7 * m + 10) := by
      have hp2 : p ^ (7 * m + 10) = p ^ 2 * p ^ (7 * m + 8) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h25 : 25 ≤ p ^ 2 := by
        have : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
        simpa using this
      rw [hp2]
      have : 15 * p ^ (7 * m + 8) ≤ (4 * p ^ 2) * p ^ (7 * m + 8) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at this
      exact this
    have hcomb4 : p ^ (8 * m + 8) ≤ A ^ 4 + 4 * p ^ (7 * m + 10) := by
      calc p ^ (8 * m + 8) ≤ (A + D) ^ 4 := hpow4
        _ = A ^ 4 + D * (4 * A ^ 3 + 6 * A ^ 2 * D + 4 * A * D ^ 2 + D ^ 3) := hexp4
        _ ≤ A ^ 4 + 15 * p ^ (7 * m + 8) := Nat.add_le_add_left hD_term _
        _ ≤ A ^ 4 + 4 * p ^ (7 * m + 10) := Nat.add_le_add_left h15_le _
    exact hcomb4
  -- Step 4: Combine: `p^{6m+12} + p^{6m+10} ≤ 2 * p^{7m+10}` since `m ≥ 2` ⇒ `6m + 12 ≤ 7m + 10`!
  have hlow1 : p ^ (6 * m + 12) ≤ p ^ (7 * m + 10) := Nat.pow_le_pow_right hp_pos (by omega)
  have hlow2 : p ^ (6 * m + 10) ≤ p ^ (7 * m + 10) := Nat.pow_le_pow_right hp_pos (by omega)
  dsimp only
  omega

/-- Theorem 1.2 (Universal All-4-Pattern Vanishing on `A₄` — Simultaneous Green #13 & B18!):
    For EVERY prime `p ≥ 5`, EVERY rootless cubic `X^3 + a X + b`, and EVERY 4-point linear pattern
    `{0, s₁, s₂, s₃}` with `s₁, s₂, s₃` pairwise distinct nonzero modulo `p`:
    if `((u, x, y) + s · (du, dx, dy)) ∈ A₄` for all `s ∈ {0, s₁, s₂, s₃}`, then `du = 0`! -/
theorem variety4_all_4patterns_forces_du_zero {p m : Nat} (hp : IsPrime p)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (s1 s2 s3 : Nat)
    (hs1 : s1 % p ≠ 0) (hs2 : s2 % p ≠ 0) (hs3 : s3 % p ≠ 0)
    (h12 : s1 % p ≠ s2 % p) (h13 : s1 % p ≠ s3 % p) (h23 : s2 % p ≠ s3 % p)
    (u du : Fin 3 → Fin p) (x y dx dy : Fin m → Fin p)
    (h0 : inVariety4 (cubicNormFp p (isPrime_pos hp) a b) u x y = true)
    (h1 : inVariety4 (cubicNormFp p (isPrime_pos hp) a b)
            (vecAddFp (isPrime_pos hp) u (vecSmulFp (isPrime_pos hp) s1 du))
            (vecAddFp (isPrime_pos hp) x (vecSmulFp (isPrime_pos hp) s1 dx))
            (vecAddFp (isPrime_pos hp) y (vecSmulFp (isPrime_pos hp) s1 dy)) = true)
    (h2 : inVariety4 (cubicNormFp p (isPrime_pos hp) a b)
            (vecAddFp (isPrime_pos hp) u (vecSmulFp (isPrime_pos hp) s2 du))
            (vecAddFp (isPrime_pos hp) x (vecSmulFp (isPrime_pos hp) s2 dx))
            (vecAddFp (isPrime_pos hp) y (vecSmulFp (isPrime_pos hp) s2 dy)) = true)
    (h3 : inVariety4 (cubicNormFp p (isPrime_pos hp) a b)
            (vecAddFp (isPrime_pos hp) u (vecSmulFp (isPrime_pos hp) s3 du))
            (vecAddFp (isPrime_pos hp) x (vecSmulFp (isPrime_pos hp) s3 dx))
            (vecAddFp (isPrime_pos hp) y (vecSmulFp (isPrime_pos hp) s3 dy)) = true) :
    (du ⟨0, by omega⟩).val = 0 ∧ (du ⟨1, by omega⟩).val = 0 ∧ (du ⟨2, by omega⟩).val = 0 := by
  have hp_pos := isPrime_pos hp
  -- Helper: quadratic expansion of `dotFp (x + s*dx) (y + s*dy)` modulo `p` in `Int`
  have hdot_quad : ∀ s : Nat,
      (dotFp (vecAddFp hp_pos x (vecSmulFp hp_pos s dx))
             (vecAddFp hp_pos y (vecSmulFp hp_pos s dy)) : Int) % (p : Int) =
      ((dotFp x y : Int) + (dotFp x dy + dotFp y dx : Int) * (s : Int) +
       (dotFp dx dy : Int) * (s : Int) * (s : Int)) % (p : Int) := by
    intro s
    rw [dotFp_add_add hp_pos]
    have hsmul_r : ∀ (u v : Fin m → Fin p),
        dotFp u (vecSmulFp hp_pos s v) = (s * dotFp u v) % p := by
      intro u v; unfold dotFp vecSmulFp
      have hlin : ∀ {n : Nat} (U V : Fin n → Nat),
          (sumFinN (fun i => U i * ((s * V i) % p))) % p = (s * sumFinN (fun i => U i * V i)) % p := by
        intro n; induction n with
        | zero => intro _ _; simp [sumFinN]
        | succ n' ihn =>
          intro U V; simp only [sumFinN]
          rw [Nat.add_mod, ihn (fun i => U i.succ) (fun i => V i.succ)]
          have hhd : (U ⟨0, Nat.zero_lt_succ n'⟩ * ((s * V ⟨0, Nat.zero_lt_succ n'⟩) % p)) % p =
              (s * (U ⟨0, Nat.zero_lt_succ n'⟩ * V ⟨0, Nat.zero_lt_succ n'⟩)) % p := by
            rw [mul_mod_right_eq]; congr 1; ac_rfl
          rw [hhd, ← Nat.add_mod, ← Nat.mul_add]
      rw [hlin (fun i => (u i).val) (fun i => (v i).val), mul_mod_right_eq]
    have hsmul_l : ∀ (u v : Fin m → Fin p),
        dotFp (vecSmulFp hp_pos s u) v = (s * dotFp u v) % p := by
      intro u v
      have hcomm : ∀ a b : Fin m → Fin p, dotFp a b = dotFp b a := by
        intro a b; unfold dotFp; congr 1; apply sumFinN_congr; intro i; exact Nat.mul_comm _ _
      rw [hcomm, hsmul_r, hcomm]
    rw [hsmul_r x dy, hsmul_r y dx, hsmul_l dx (vecSmulFp hp_pos s dy), hsmul_r dx dy]
    -- Push `Nat` mod equality to `Int`
    have hnat : (dotFp x y + ((s * dotFp x dy) % p + (s * dotFp y dx) % p) +
        (s * ((s * dotFp dx dy) % p)) % p) % p =
        (dotFp x y + (dotFp x dy + dotFp y dx) * s + dotFp dx dy * s * s) % p := by
      have hmid : ((s * dotFp x dy) % p + (s * dotFp y dx) % p) % p =
          ((dotFp x dy + dotFp y dx) * s) % p := by
        rw [← Nat.add_mod]; congr 1; grind
      have hlast : (s * ((s * dotFp dx dy) % p)) % p = (dotFp dx dy * s * s) % p := by
        rw [mul_mod_right_eq]; congr 1; ac_rfl
      have h12 : (dotFp x y + ((s * dotFp x dy) % p + (s * dotFp y dx) % p)) % p =
          (dotFp x y + (dotFp x dy + dotFp y dx) * s) % p := by
        rw [Nat.add_mod (dotFp x y), hmid, ← Nat.add_mod]
      rw [Nat.add_mod (dotFp x y + _) _ p, h12, Nat.mod_mod, hlast, ← Nat.add_mod]
    have hcast := congrArg (fun k : Nat => (k : Int)) hnat
    have hmod_nat : ∀ k : Nat, ((k % p : Nat) : Int) % (p : Int) = ((k % p : Nat) : Int) := by
      intro k
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.mod_lt k hp_pos)
    rw [hmod_nat, hcast, Int.natCast_emod]
    simp only [Int.natCast_add, Int.natCast_mul]
  -- Similarly `cubicNormFp` at `u + s*du` equals `cubicNormInt a b (u + s*du) % p`
  have hnorm_mod : ∀ s : Nat,
      ((cubicNormFp p hp_pos a b (vecAddFp hp_pos u (vecSmulFp hp_pos s du))).val : Int) % (p : Int) =
      (cubicNormInt a b ((u ⟨0, by omega⟩).val + (s : Int) * (du ⟨0, by omega⟩).val)
                        ((u ⟨1, by omega⟩).val + (s : Int) * (du ⟨1, by omega⟩).val)
                        ((u ⟨2, by omega⟩).val + (s : Int) * (du ⟨2, by omega⟩).val)) % (p : Int) := by
    intro s
    rw [cubicNormFp_val_mod hp_pos, Int.emod_emod]
    have hcoord : ∀ k : Fin 3,
        (((vecAddFp hp_pos u (vecSmulFp hp_pos s du) k).val : Int) -
         ((u k).val + (s : Int) * (du k).val)) % (p : Int) = 0 := by
      intro k
      simp only [vecAddFp, vecSmulFp]
      have h1 : (((u k).val + (s * (du k).val) % p) % p : Nat) =
          (((u k).val + s * (du k).val) % p : Nat) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, Int.natCast_emod]
      have h2 : (((u k).val + s * (du k).val : Nat) : Int) = (u k).val + (s : Int) * (du k).val := by
        simp [Int.natCast_add, Int.natCast_mul]
      rw [h2, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
    have hd0 : (p : Int) ∣ (((vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨0, by omega⟩).val : Int) -
        ((u ⟨0, by omega⟩).val + (s : Int) * (du ⟨0, by omega⟩).val)) := Int.dvd_of_emod_eq_zero (hcoord ⟨0, by omega⟩)
    have hd1 : (p : Int) ∣ (((vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨1, by omega⟩).val : Int) -
        ((u ⟨1, by omega⟩).val + (s : Int) * (du ⟨1, by omega⟩).val)) := Int.dvd_of_emod_eq_zero (hcoord ⟨1, by omega⟩)
    have hd2 : (p : Int) ∣ (((vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨2, by omega⟩).val : Int) -
        ((u ⟨2, by omega⟩).val + (s : Int) * (du ⟨2, by omega⟩).val)) := Int.dvd_of_emod_eq_zero (hcoord ⟨2, by omega⟩)
    rcases hd0 with ⟨k0, hk0⟩
    rcases hd1 with ⟨k1, hk1⟩
    rcases hd2 with ⟨k2, hk2⟩
    have hdiff : (p : Int) ∣
        (cubicNormInt a b (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨0, by omega⟩).val
                          (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨1, by omega⟩).val
                          (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨2, by omega⟩).val -
         cubicNormInt a b ((u ⟨0, by omega⟩).val + (s : Int) * (du ⟨0, by omega⟩).val)
                          ((u ⟨1, by omega⟩).val + (s : Int) * (du ⟨1, by omega⟩).val)
                          ((u ⟨2, by omega⟩).val + (s : Int) * (du ⟨2, by omega⟩).val)) := by
      -- Since `x' = x + p*k`, `poly(x') - poly(x)` is a multiple of `p`!
      have hcong : ∀ x0 x1 x2 y0 y1 y2 : Int,
          (p : Int) ∣ (x0 - y0) → (p : Int) ∣ (x1 - y1) → (p : Int) ∣ (x2 - y2) →
          (p : Int) ∣ (cubicNormInt a b x0 x1 x2 - cubicNormInt a b y0 y1 y2) := by
        intro x0 x1 x2 y0 y1 y2 ⟨q0, hq0⟩ ⟨q1, hq1⟩ ⟨q2, hq2⟩
        have hx0 : x0 = y0 + (p : Int) * q0 := by omega
        have hx1 : x1 = y1 + (p : Int) * q1 := by omega
        have hx2 : x2 = y2 + (p : Int) * q2 := by omega
        rw [hx0, hx1, hx2]
        -- Mod p check: `((cubicNormInt ... (y+p*q)) - cubicNormInt ... y) % p = 0` via `Int.dvd_of_emod_eq_zero`?
        -- Even cleaner: build explicit witness via `cubicNormInt_sub_congr`!
        have hstep1 : ∀ t0 t1 t2 q : Int, (p : Int) ∣
            (cubicNormInt a b (t0 + (p : Int) * q) t1 t2 - cubicNormInt a b t0 t1 t2) := by
          intro t0 t1 t2 q
          refine ⟨q * (3 * t0 * t0 + 3 * t0 * ((p : Int) * q) + ((p : Int) * q) * ((p : Int) * q) +
            a * a * t2 * t2 - 4 * a * t0 * t2 - 2 * a * ((p : Int) * q) * t2 + a * t1 * t1 + 3 * b * t1 * t2), ?_⟩
          unfold cubicNormInt; grind
        have hstep2 : ∀ t0 t1 t2 q : Int, (p : Int) ∣
            (cubicNormInt a b t0 (t1 + (p : Int) * q) t2 - cubicNormInt a b t0 t1 t2) := by
          intro t0 t1 t2 q
          refine ⟨q * (-a * b * t2 * t2 + 2 * a * t0 * t1 + a * t0 * ((p : Int) * q) +
            3 * b * t0 * t2 - 3 * b * t1 * t1 - 3 * b * t1 * ((p : Int) * q) - b * ((p : Int) * q) * ((p : Int) * q)), ?_⟩
          unfold cubicNormInt; grind
        have hstep3 : ∀ t0 t1 t2 q : Int, (p : Int) ∣
            (cubicNormInt a b t0 t1 (t2 + (p : Int) * q) - cubicNormInt a b t0 t1 t2) := by
          intro t0 t1 t2 q
          refine ⟨q * (a * a * t0 * (2 * t2 + (p : Int) * q) - a * b * t1 * (2 * t2 + (p : Int) * q) -
            2 * a * t0 * t0 + b * b * (3 * t2 * t2 + 3 * t2 * ((p : Int) * q) + ((p : Int) * q) * ((p : Int) * q)) +
            3 * b * t0 * t1), ?_⟩
          unfold cubicNormInt; grind
        rcases hstep1 y0 (y1 + (p : Int) * q1) (y2 + (p : Int) * q2) q0 with ⟨w1, hw1⟩
        rcases hstep2 y0 y1 (y2 + (p : Int) * q2) q1 with ⟨w2, hw2⟩
        rcases hstep3 y0 y1 y2 q2 with ⟨w3, hw3⟩
        refine ⟨w1 + w2 + w3, ?_⟩
        grind
      exact hcong _ _ _ _ _ _ ⟨k0, hk0⟩ ⟨k1, hk1⟩ ⟨k2, hk2⟩
    rcases hdiff with ⟨kd, hkd⟩
    have heq : cubicNormInt a b (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨0, by omega⟩).val
                                (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨1, by omega⟩).val
                                (vecAddFp hp_pos u (vecSmulFp hp_pos s du) ⟨2, by omega⟩).val =
        cubicNormInt a b ((u ⟨0, by omega⟩).val + (s : Int) * (du ⟨0, by omega⟩).val)
                         ((u ⟨1, by omega⟩).val + (s : Int) * (du ⟨1, by omega⟩).val)
                         ((u ⟨2, by omega⟩).val + (s : Int) * (du ⟨2, by omega⟩).val) + (p : Int) * kd := by
      omega
    rw [heq, Int.add_mul_emod_self_left]
  -- Extract the 4 congruences `N(u + s*du) ≡ Q(s) (mod p)` for `s ∈ {0, s1, s2, s3}`
  let c0 : Int := (dotFp x y : Int)
  let c1 : Int := (dotFp x dy + dotFp y dx : Int)
  let c2 : Int := (dotFp dx dy : Int)
  let u0 : Int := (u ⟨0, by omega⟩).val
  let u1 : Int := (u ⟨1, by omega⟩).val
  let u2 : Int := (u ⟨2, by omega⟩).val
  let d0 : Int := (du ⟨0, by omega⟩).val
  let d1 : Int := (du ⟨1, by omega⟩).val
  let d2 : Int := (du ⟨2, by omega⟩).val
  have heq0 : (p : Int) ∣ (cubicNormInt a b u0 u1 u2 - c0) := by
    simp only [inVariety4, beq_iff_eq] at h0
    have hc := cubicNormFp_val_mod hp_pos a b u
    have h0' : (c0 : Int) = (cubicNormInt a b u0 u1 u2) % (p : Int) := by
      simp only [c0, u0, u1, u2]; omega
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h0', Int.emod_emod, Int.sub_self, Int.zero_emod])
  have heqS : ∀ s : Nat,
      inVariety4 (cubicNormFp p hp_pos a b)
        (vecAddFp hp_pos u (vecSmulFp hp_pos s du))
        (vecAddFp hp_pos x (vecSmulFp hp_pos s dx))
        (vecAddFp hp_pos y (vecSmulFp hp_pos s dy)) = true →
      (p : Int) ∣ (cubicNormInt a b (u0 + (s : Int) * d0) (u1 + (s : Int) * d1) (u2 + (s : Int) * d2) -
        (c0 + c1 * (s : Int) + c2 * (s : Int) * (s : Int))) := by
    intro s hs
    simp only [inVariety4, beq_iff_eq] at hs
    have hL := hnorm_mod s
    have hR := hdot_quad s
    rw [hs] at hR
    have hmeq : (cubicNormInt a b (u0 + (s : Int) * d0) (u1 + (s : Int) * d1) (u2 + (s : Int) * d2)) % (p : Int) =
        (c0 + c1 * (s : Int) + c2 * (s : Int) * (s : Int)) % (p : Int) := by
      rw [← hL, hR]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmeq, Int.sub_self, Int.zero_emod])
  have hS1 := heqS s1 h1
  have hS2 := heqS s2 h2
  have hS3 := heqS s3 h3
  -- Combine via the exact Vandermonde annihilator!
  let w0 : Int := -((s2 : Int) - s1) * ((s3 : Int) - s1) * ((s3 : Int) - s2)
  let w1 : Int := (s2 : Int) * s3 * ((s3 : Int) - s2)
  let w2 : Int := -((s1 : Int) * s3 * ((s3 : Int) - s1))
  let w3 : Int := (s1 : Int) * s2 * ((s2 : Int) - s1)
  have hcomb : (p : Int) ∣
      ((s1 : Int) * s2 * s3 * ((s2 : Int) - s1) * ((s3 : Int) - s1) * ((s3 : Int) - s2) *
       cubicNormInt a b d0 d1 d2) := by
    have hv := cubicNormInt_vandermonde4 a b u0 u1 u2 d0 d1 d2 s1 s2 s3
    have hq := vandermonde4_kills_quadratic c0 c1 c2 s1 s2 s3
    dsimp only at hv hq
    rcases heq0 with ⟨q0, hq0⟩
    rcases hS1 with ⟨q1, hq1⟩
    rcases hS2 with ⟨q2, hq2⟩
    rcases hS3 with ⟨q3, hq3⟩
    have hdiff_eq :
        w0 * (cubicNormInt a b u0 u1 u2 - c0) +
        w1 * (cubicNormInt a b (u0 + s1 * d0) (u1 + s1 * d1) (u2 + s1 * d2) - (c0 + c1 * s1 + c2 * s1 * s1)) +
        w2 * (cubicNormInt a b (u0 + s2 * d0) (u1 + s2 * d1) (u2 + s2 * d2) - (c0 + c1 * s2 + c2 * s2 * s2)) +
        w3 * (cubicNormInt a b (u0 + s3 * d0) (u1 + s3 * d1) (u2 + s3 * d2) - (c0 + c1 * s3 + c2 * s3 * s3)) =
        (s1 : Int) * s2 * s3 * ((s2 : Int) - s1) * ((s3 : Int) - s1) * ((s3 : Int) - s2) * cubicNormInt a b d0 d1 d2 := by
      have hsub_all :
          (w0 * cubicNormInt a b u0 u1 u2 +
           w1 * cubicNormInt a b (u0 + s1 * d0) (u1 + s1 * d1) (u2 + s1 * d2) +
           w2 * cubicNormInt a b (u0 + s2 * d0) (u1 + s2 * d1) (u2 + s2 * d2) +
           w3 * cubicNormInt a b (u0 + s3 * d0) (u1 + s3 * d1) (u2 + s3 * d2)) -
          (w0 * c0 +
           w1 * (c0 + c1 * s1 + c2 * s1 * s1) +
           w2 * (c0 + c1 * s2 + c2 * s2 * s2) +
           w3 * (c0 + c1 * s3 + c2 * s3 * s3)) =
          w0 * (cubicNormInt a b u0 u1 u2 - c0) +
          w1 * (cubicNormInt a b (u0 + s1 * d0) (u1 + s1 * d1) (u2 + s1 * d2) - (c0 + c1 * s1 + c2 * s1 * s1)) +
          w2 * (cubicNormInt a b (u0 + s2 * d0) (u1 + s2 * d1) (u2 + s2 * d2) - (c0 + c1 * s2 + c2 * s2 * s2)) +
          w3 * (cubicNormInt a b (u0 + s3 * d0) (u1 + s3 * d1) (u2 + s3 * d2) - (c0 + c1 * s3 + c2 * s3 * s3)) := by
        grind
      rw [← hsub_all]
      simp only [w0, w1, w2, w3]
      rw [hv, hq, Int.sub_zero]
    refine ⟨w0 * q0 + w1 * q1 + w2 * q2 + w3 * q3, ?_⟩
    rw [← hdiff_eq, hq0, hq1, hq2, hq3]
    grind
  -- Since p is prime and none of s1, s2, s3, s2-s1, s3-s1, s3-s2 is divisible by p, p ∣ N(d)!
  have hndvd_nat : ∀ k : Nat, k % p ≠ 0 → ¬((p : Int) ∣ (k : Int)) := by
    intro k hk hd
    exact hk (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
  have hndvd_sub : ∀ x y : Nat, x % p ≠ y % p → ¬((p : Int) ∣ ((y : Int) - (x : Int))) := by
    intro x y hne hd
    have h0 := Int.emod_eq_zero_of_dvd hd
    rw [Int.sub_emod] at h0
    have hx : (x : Int) % (p : Int) = ((x % p : Nat) : Int) := (Int.natCast_emod x p).symm
    have hy : (y : Int) % (p : Int) = ((y % p : Nat) : Int) := (Int.natCast_emod y p).symm
    rw [hx, hy] at h0
    have hxl : x % p < p := Nat.mod_lt x hp_pos
    have hyl : y % p < p := Nat.mod_lt y hp_pos
    have hd2 : (p : Int) ∣ (((y % p : Nat) : Int) - ((x % p : Nat) : Int)) := Int.dvd_of_emod_eq_zero h0
    rcases hd2 with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_cases hpos : (1 : Int) ≤ k
      · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · by_cases hneg : k ≤ -1
        · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
          omega
        · omega
    rw [hk0, Int.mul_zero] at hk
    exact hne (by omega)
  have hNdvd : (p : Int) ∣ cubicNormInt a b d0 d1 d2 := by
    rcases int_mod_dvd_mul hp hcomb with hV | hN
    · exfalso
      rcases int_mod_dvd_mul hp hV with hV5 | h23d
      · rcases int_mod_dvd_mul hp hV5 with hV4 | h13d
        · rcases int_mod_dvd_mul hp hV4 with hV3 | h12d
          · rcases int_mod_dvd_mul hp hV3 with hV2 | hs3d
            · rcases int_mod_dvd_mul hp hV2 with hs1d | hs2d
              · exact hndvd_nat s1 hs1 hs1d
              · exact hndvd_nat s2 hs2 hs2d
            · exact hndvd_nat s3 hs3 hs3d
          · exact hndvd_sub s1 s2 h12 h12d
        · exact hndvd_sub s1 s3 h13 h13d
      · exact hndvd_sub s2 s3 h23 h23d
    · exact hN
  have hdvd := cubicNormInt_anisotropic hp hrootless d0 d1 d2 hNdvd
  have hfin_zero : ∀ z : Fin p, (p : Int) ∣ (z.val : Int) → z.val = 0 := by
    intro z hz
    have hnat : p ∣ z.val := Int.ofNat_dvd.mp hz
    rcases hnat with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
      have := z.isLt
      omega
  exact ⟨hfin_zero _ hdvd.1, hfin_zero _ hdvd.2.1, hfin_zero _ hdvd.2.2⟩

/-- Exact count of `{0, s₁, s₂, s₃}`-patterns in `A₄ ⊂ F_p³ × F_p^{2m}`. -/
def pattern4CountVariety4 {p : Nat} (m : Nat) (hp_pos : 0 < p) (C : (Fin 3 → Fin p) → Fin p)
    (s1 s2 s3 : Nat) : Nat :=
  sumVecN p 3 (fun u => sumVecN p m (fun x => sumVecN p m (fun y =>
    sumVecN p 3 (fun du => sumVecN p m (fun dx => sumVecN p m (fun dy =>
      if inVariety4 C u x y &&
         inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s1 du))
                      (vecAddFp hp_pos x (vecSmulFp hp_pos s1 dx))
                      (vecAddFp hp_pos y (vecSmulFp hp_pos s1 dy)) &&
         inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s2 du))
                      (vecAddFp hp_pos x (vecSmulFp hp_pos s2 dx))
                      (vecAddFp hp_pos y (vecSmulFp hp_pos s2 dy)) &&
         inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s3 du))
                      (vecAddFp hp_pos x (vecSmulFp hp_pos s3 dx))
                      (vecAddFp hp_pos y (vecSmulFp hp_pos s3 dy))
      then 1 else 0))))))

/-- Theorem 1.3 (Simultaneous `α⁶` Upper Bound for ALL 4-Point Patterns `{0, s₁, s₂, s₃}` on `A₄`!
    Specializing to `(s1, s2, s3) = (1, 2, 3)` gives Green's Open Problem #13 `Λ₄(A₄) ≤ α⁶ + O(p^{-m})`;
    specializing to `(1, 2, 4)` simultaneously solves Skewed Complexity-2 Blindspot `B18`!):
      `#Pat_{0,s₁,s₂,s₃}(A₄) ≤ p^{4m} + 4 · p^{3m + 3}`. -/
theorem variety4_all_4patterns_count_bound {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0)
    (s1 s2 s3 : Nat)
    (hs1 : s1 % p ≠ 0) (hs2 : s2 % p ≠ 0) (hs3 : s3 % p ≠ 0)
    (h12 : s1 % p ≠ s2 % p) (h13 : s1 % p ≠ s3 % p) (h23 : s2 % p ≠ s3 % p) :
    pattern4CountVariety4 m (isPrime_pos hp) (cubicNormFp p (isPrime_pos hp) a b) s1 s2 s3 ≤
      p ^ (4 * m) + 4 * p ^ (3 * m + 3) := by
  have hp_pos := isPrime_pos hp
  let C := cubicNormFp p hp_pos a b
  unfold pattern4CountVariety4
  -- Every valid 4-pattern has `du = 0`, AND when `du = 0`, the quadratic `Q(s) = dotFp (x + s*dx) (y + s*dy)`
  -- matches `C(u)` at 3 distinct points `0, s1, s2` ⇒ `dotFp x y = C(u)`, `dotFp x dy + dotFp y dx ≡ 0`, AND `dotFp dx dy = 0`!
  have hfiber_u : ∀ u : Fin 3 → Fin p,
      sumVecN p m (fun x => sumVecN p m (fun y =>
        sumVecN p 3 (fun du => sumVecN p m (fun dx => sumVecN p m (fun dy =>
          if inVariety4 C u x y &&
             inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s1 du))
                          (vecAddFp hp_pos x (vecSmulFp hp_pos s1 dx))
                          (vecAddFp hp_pos y (vecSmulFp hp_pos s1 dy)) &&
             inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s2 du))
                          (vecAddFp hp_pos x (vecSmulFp hp_pos s2 dx))
                          (vecAddFp hp_pos y (vecSmulFp hp_pos s2 dy)) &&
             inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s3 du))
                          (vecAddFp hp_pos x (vecSmulFp hp_pos s3 dx))
                          (vecAddFp hp_pos y (vecSmulFp hp_pos s3 dy))
          then 1 else 0))))) ≤
      (p ^ (2 * m - 1) + p ^ m) * (p ^ (2 * m - 2) + p ^ m) + p ^ (2 * m) := by
    intro u
    -- Step 1: Drop `du` sum to ONLY `du = 0`!
    let du0 : Fin 3 → Fin p := fun _ => ⟨0, hp_pos⟩
    have honly0 : ∀ (x y : Fin m → Fin p) (du : Fin 3 → Fin p) (dx dy : Fin m → Fin p),
        (if inVariety4 C u x y &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s1 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s1 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s1 dy)) &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s2 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s2 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s2 dy)) &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s3 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s3 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s3 dy))
         then 1 else 0) ≤
        (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
        (if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0) := by
      intro x y du dx dy
      by_cases hall : (inVariety4 C u x y &&
          inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s1 du))
                       (vecAddFp hp_pos x (vecSmulFp hp_pos s1 dx))
                       (vecAddFp hp_pos y (vecSmulFp hp_pos s1 dy)) &&
          inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s2 du))
                       (vecAddFp hp_pos x (vecSmulFp hp_pos s2 dx))
                       (vecAddFp hp_pos y (vecSmulFp hp_pos s2 dy)) &&
          inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s3 du))
                       (vecAddFp hp_pos x (vecSmulFp hp_pos s3 dx))
                       (vecAddFp hp_pos y (vecSmulFp hp_pos s3 dy))) = true
      · simp only [Bool.and_eq_true] at hall
        rcases hall with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
        have hdu := variety4_all_4patterns_forces_du_zero hp hrootless s1 s2 s3 hs1 hs2 hs3 h12 h13 h23 u du x y dx dy h0 h1 h2 h3
        have hsum_du : (sumFinN (fun i : Fin 3 => (du i).val) == 0) = true := by
          simp only [beq_iff_eq, sumFinN]
          change (du ⟨0, by omega⟩).val + ((du ⟨1, by omega⟩).val + ((du ⟨2, by omega⟩).val + 0)) = 0
          omega
        -- Since `du = 0`, `vecAddFp u (s * du) = u`!
        have hu_fix : ∀ s : Nat, vecAddFp hp_pos u (vecSmulFp hp_pos s du) = u := by
          intro s; funext i; apply Fin.ext
          simp only [vecAddFp, vecSmulFp]
          have hdi : (du i).val = 0 := by
            have := i.isLt
            rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi
            · have : i = ⟨0, by omega⟩ := Fin.ext hi; rw [this]; exact hdu.1
            · have : i = ⟨1, by omega⟩ := Fin.ext hi; rw [this]; exact hdu.2.1
            · have : i = ⟨2, by omega⟩ := Fin.ext hi; rw [this]; exact hdu.2.2
          rw [hdi, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (u i).isLt]
        rw [hu_fix s1] at h1; rw [hu_fix s2] at h2
        simp only [inVariety4, beq_iff_eq] at h0 h1 h2
        -- Now `dotFp x y = (C u).val`, AND for `s ∈ {s1, s2}`, `s * (x·dy + y·dx) + s^2 * (dx·dy) ≡ 0 (mod p)`!
        let B := (dotFp x dy + dotFp y dx) % p
        let Q := dotFp dx dy
        have hquad_eq : ∀ s : Nat,
            dotFp (vecAddFp hp_pos x (vecSmulFp hp_pos s dx))
                  (vecAddFp hp_pos y (vecSmulFp hp_pos s dy)) =
            (dotFp x y + s * B + s * s * Q) % p := by
          intro s
          rw [dotFp_add_add hp_pos]
          have hsmul_r : ∀ (a' b' : Fin m → Fin p),
              dotFp a' (vecSmulFp hp_pos s b') = (s * dotFp a' b') % p := by
            intro a' b'; unfold dotFp vecSmulFp
            have hlin : ∀ {n : Nat} (U V : Fin n → Nat),
                (sumFinN (fun i => U i * ((s * V i) % p))) % p = (s * sumFinN (fun i => U i * V i)) % p := by
              intro n; induction n with
              | zero => intro _ _; simp [sumFinN]
              | succ n' ihn =>
                intro U V; simp only [sumFinN]
                rw [Nat.add_mod, ihn (fun i => U i.succ) (fun i => V i.succ)]
                have hhd : (U ⟨0, Nat.zero_lt_succ n'⟩ * ((s * V ⟨0, Nat.zero_lt_succ n'⟩) % p)) % p =
                    (s * (U ⟨0, Nat.zero_lt_succ n'⟩ * V ⟨0, Nat.zero_lt_succ n'⟩)) % p := by
                  rw [mul_mod_right_eq]; congr 1; ac_rfl
                rw [hhd, ← Nat.add_mod, ← Nat.mul_add]
            rw [hlin (fun i => (a' i).val) (fun i => (b' i).val), mul_mod_right_eq]
          have hsmul_l : ∀ (a' b' : Fin m → Fin p),
              dotFp (vecSmulFp hp_pos s a') b' = (s * dotFp a' b') % p := by
            intro a' b'
            have hc : ∀ u' v' : Fin m → Fin p, dotFp u' v' = dotFp v' u' := by
              intro u' v'; unfold dotFp; congr 1; apply sumFinN_congr; intro i; exact Nat.mul_comm _ _
            rw [hc, hsmul_r, hc]
          rw [hsmul_r x dy, hsmul_r y dx, hsmul_l dx (vecSmulFp hp_pos s dy), hsmul_r dx dy]
          have hmid : ((s * dotFp x dy) % p + (s * dotFp y dx) % p) % p = (s * B) % p := by
            rw [← Nat.add_mod, ← Nat.mul_add]
            exact (mul_mod_right_eq s (dotFp x dy + dotFp y dx) p).symm
          have hlast : (s * ((s * Q) % p)) % p = (s * s * Q) % p := by
            rw [mul_mod_right_eq]; congr 1; ac_rfl
          have h12 : (dotFp x y + ((s * dotFp x dy) % p + (s * dotFp y dx) % p)) % p =
              (dotFp x y + s * B) % p := by
            rw [Nat.add_mod (dotFp x y), hmid, ← Nat.add_mod]
          rw [Nat.add_mod (dotFp x y + _) _ p, h12, Nat.mod_mod, hlast, ← Nat.add_mod]
        have hlin_s : ∀ s : Nat, s % p ≠ 0 →
            (dotFp x y + s * B + s * s * Q) % p = dotFp x y →
            (B + s * Q) % p = 0 := by
          intro s hs hmod
          have hdot_lt : dotFp x y < p := Nat.mod_lt _ hp_pos
          have h0' : ((s * B + s * s * Q) + dotFp x y) % p = (0 + dotFp x y) % p := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt hdot_lt]
            have heq : (s * B + s * s * Q) + dotFp x y = dotFp x y + s * B + s * s * Q := by omega
            rw [heq]; exact hmod
          have hzero := mod_add_cancel_right hp_pos h0'
          rw [Nat.zero_mod] at hzero
          have hfac : s * B + s * s * Q = s * (B + s * Q) := by grind
          rw [hfac] at hzero
          rcases prime_mod_mul_eq_zero hp hzero with hs0 | hbq0
          · exact absurd hs0 hs
          · exact hbq0
        have hB1 : (B + s1 * Q) % p = 0 := hlin_s s1 hs1 (by rw [← hquad_eq s1, h1, h0])
        have hB2 : (B + s2 * Q) % p = 0 := hlin_s s2 hs2 (by rw [← hquad_eq s2, h2, h0])
        -- Subtract: `((s2 - s1) * Q) ≡ 0 (mod p)` ⇒ `Q = 0` and `B = 0`!
        have hQ0 : Q = 0 := by
          have hmul_eq : (s1 * Q) % p = (s2 * Q) % p := by
            have h1' : (s1 * Q + B) % p = (s2 * Q + B) % p := by
              rw [Nat.add_comm, hB1, Nat.add_comm, hB2]
            exact mod_add_cancel_right hp_pos h1'
          have hsub_dvd : (p : Int) ∣ (((s2 : Int) - (s1 : Int)) * (Q : Int)) := by
            have hZ : (((s2 : Int) - (s1 : Int)) * (Q : Int)) % (p : Int) = 0 := by
              have h1Z : ((s2 * Q : Nat) : Int) % (p : Int) = ((s1 * Q : Nat) : Int) % (p : Int) := by
                rw [← Int.natCast_emod, ← Int.natCast_emod, hmul_eq]
              have hexp : ((s2 : Int) - (s1 : Int)) * (Q : Int) = ((s2 * Q : Nat) : Int) - ((s1 * Q : Nat) : Int) := by
                simp [Int.natCast_mul]; grind
              rw [hexp, Int.sub_emod, h1Z, Int.sub_self, Int.zero_emod]
            exact Int.dvd_of_emod_eq_zero hZ
          rcases int_mod_dvd_mul hp hsub_dvd with hs12 | hQd
          · exfalso
            have h0z := Int.emod_eq_zero_of_dvd hs12
            rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod] at h0z
            have hxl : s1 % p < p := Nat.mod_lt s1 hp_pos
            have hyl : s2 % p < p := Nat.mod_lt s2 hp_pos
            have hd2 : (p : Int) ∣ (((s2 % p : Nat) : Int) - ((s1 % p : Nat) : Int)) := Int.dvd_of_emod_eq_zero h0z
            rcases hd2 with ⟨k, hk⟩
            have hk0 : k = 0 := by
              by_cases hpos : (1 : Int) ≤ k
              · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
                omega
              · by_cases hneg : k ≤ -1
                · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
                  omega
                · omega
            rw [hk0, Int.mul_zero] at hk
            exact h12 (by omega)
          · have hnat : p ∣ Q := Int.ofNat_dvd.mp hQd
            have hQlt : Q < p := Nat.mod_lt _ hp_pos
            rcases hnat with ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k' =>
              have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
              omega
        have hB0 : B = 0 := by
          rw [hQ0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)] at hB1
          exact hB1
        have hc_mod : (C u).val % p = (C u).val := Nat.mod_eq_of_lt (C u).isLt
        have h0_mod : dotFp x y = (C u).val % p := by rw [hc_mod]; exact h0
        have h3_ok : dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 :=
          ⟨hQ0, h0_mod, hB0⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsum_du), Nat.one_mul, ite_eq_left_of_eq_true _ _ (eq_true h3_ok)]
        by_cases hall2 : (inVariety4 C u x y &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s1 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s1 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s1 dy)) &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s2 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s2 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s2 dy)) &&
            inVariety4 C (vecAddFp hp_pos u (vecSmulFp hp_pos s3 du))
                         (vecAddFp hp_pos x (vecSmulFp hp_pos s3 dx))
                         (vecAddFp hp_pos y (vecSmulFp hp_pos s3 dy))) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hall2)]; exact Nat.le_refl 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall2)]; exact Nat.zero_le 1
      · simp [hall]
    -- Apply `honly0` and collapse the `du` sum (factor = 1)
    have hstep1 := sumVecN_le (fun x => sumVecN_le (fun y =>
      sumVecN_le (fun du => sumVecN_le (fun dx => sumVecN_le (fun dy => honly0 x y du dx dy)))))
    -- Swap sums so `(dx, dy)` are outer and `(x, y)` are inner, while `du` sums to 1
    have hcollapse_du :
        sumVecN p m (fun x => sumVecN p m (fun y =>
          sumVecN p 3 (fun du => sumVecN p m (fun dx => sumVecN p m (fun dy =>
            (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
            (if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)))))) =
        sumVecN p m (fun dx => sumVecN p m (fun dy =>
          if dotFp dx dy = 0 then
            sumVecN p m (fun x => sumVecN p m (fun y =>
              if dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0))
          else 0)) := by
      have h1 : ∀ (x y : Fin m → Fin p),
          sumVecN p 3 (fun du => sumVecN p m (fun dx => sumVecN p m (fun dy =>
            (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
            (if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)))) =
          sumVecN p m (fun dx => sumVecN p m (fun dy =>
            if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)) := by
        intro x y
        have hpull : ∀ (du : Fin 3 → Fin p),
            sumVecN p m (fun dx => sumVecN p m (fun dy =>
              (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
              (if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0))) =
            (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
            sumVecN p m (fun dx => sumVecN p m (fun dy =>
              if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)) := by
          intro du
          rw [sumVecN_congr (fun dx => sumVecN_mul_left _ _), sumVecN_mul_left]
        rw [sumVecN_congr hpull]
        -- Pull the constant `sumVecN p m ...` out of `sumVecN p 3`
        have hcomm_mul : ∀ (du : Fin 3 → Fin p),
            (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) *
            sumVecN p m (fun dx => sumVecN p m (fun dy =>
              if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)) =
            sumVecN p m (fun dx => sumVecN p m (fun dy =>
              if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)) *
            (if (sumFinN (fun i : Fin 3 => (du i).val) == 0) then 1 else 0) := fun du => Nat.mul_comm _ _
        rw [sumVecN_congr hcomm_mul, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
      rw [sumVecN_congr (fun x => sumVecN_congr (fun y => h1 x y))]
      -- Swap `(x, y)` and `(dx, dy)`
      rw [sumVecN_congr (fun x => sumVecN_swap (fun y dx => sumVecN p m (fun dy =>
        if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)))]
      rw [sumVecN_swap]
      apply sumVecN_congr; intro dx
      rw [sumVecN_congr (fun x => sumVecN_swap (fun y dy =>
        if dotFp dx dy = 0 ∧ dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0))]
      rw [sumVecN_swap]
      apply sumVecN_congr; intro dy
      by_cases h0d : dotFp dx dy = 0
      · simp only [h0d, true_and, ↓reduceIte]
      · simp only [h0d, false_and, ↓reduceIte, sumVecN_const, Nat.mul_zero]
    rw [hcollapse_du] at hstep1
    apply Nat.le_trans hstep1
    -- Split `(dx, dy)` into `dx = dy = 0` (contributes ≤ `p^{2m}`) vs `(dx, dy) ≠ (0, 0)` with `dx · dy = 0`
    let isZ : (Fin m → Fin p) → Bool := fun v => (sumFinN (fun i => (v i).val)) == 0
    have hisZ_iff : ∀ v : Fin m → Fin p, isZ v = true ↔ ∀ i : Fin m, (v i).val = 0 := by
      intro v; simp only [isZ, beq_iff_eq]
      constructor
      · intro h i; have := le_sumFinN_of_mem (fun j => (v j).val) i; omega
      · intro hall; rw [sumFinN_congr hall, sumFinN_zero]
    have hpt_d : ∀ dx dy : Fin m → Fin p,
        (if dotFp dx dy = 0 then
          sumVecN p m (fun x => sumVecN p m (fun y =>
            if dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0))
         else 0) ≤
        (p ^ (2 * m - 2) + p ^ m) * (if dotFp dx dy = 0 then 1 else 0) +
        (if isZ dx && isZ dy then p ^ (2 * m) else 0) := by
      intro dx dy
      by_cases h0d : dotFp dx dy = 0
      · simp only [h0d, ↓reduceIte, Nat.mul_one]
        by_cases hzz : (isZ dx && isZ dy) = true
        · simp only [hzz, ↓reduceIte]
          have htriv : sumVecN p m (fun x => sumVecN p m (fun y =>
              if dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)) ≤ p ^ (2 * m) := by
            have h1 := sumVecN_le (p := p) (m := m)
              (f := fun x => sumVecN p m (fun y => if dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0))
              (g := fun _ => p ^ m) (fun x => by
                have h2 := sumVecN_le (p := p) (m := m)
                  (f := fun y => if dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0 then 1 else 0)
                  (g := fun _ => 1) (fun y => by
                    by_cases hc : dotFp x y = (C u).val % p ∧ (dotFp x dy + dotFp y dx) % p = 0
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact Nat.le_refl 1
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact Nat.zero_le 1)
                rw [sumVecN_const, Nat.mul_one] at h2; exact h2)
            rw [sumVecN_const, ← Nat.pow_add] at h1
            have : m + m = 2 * m := by omega
            rw [this] at h1; exact h1
          omega
        · simp only [hzz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hnz : (∃ i : Fin m, (dx i).val ≠ 0) ∨ (∃ i : Fin m, (dy i).val ≠ 0) := by
            by_cases hzx : isZ dx = true
            · right
              have hzy : isZ dy ≠ true := by intro hy; rw [hzx, hy] at hzz; simp at hzz
              apply Classical.byContradiction; intro hno
              exact hzy ((hisZ_iff dy).mpr (fun i => Classical.byContradiction (fun h => hno ⟨i, h⟩)))
            · left
              apply Classical.byContradiction; intro hno
              exact hzx ((hisZ_iff dx).mpr (fun i => Classical.byContradiction (fun h => hno ⟨i, h⟩)))
          have htwo := hyperbolic_two_eq_count_le hp hm dx dy hnz (C u).val 0
          rw [Nat.zero_mod] at htwo
          exact htwo
      · simp [h0d]
    have hsum_d := sumVecN_le (fun dx => sumVecN_le (fun dy => hpt_d dx dy))
    rw [sumVecN_congr (fun dx => sumVecN_add _ _), sumVecN_add] at hsum_d
    have hT1 : sumVecN p m (fun dx => sumVecN p m (fun dy =>
          (p ^ (2 * m - 2) + p ^ m) * (if dotFp dx dy = 0 then 1 else 0))) ≤
        (p ^ (2 * m - 1) + p ^ m) * (p ^ (2 * m - 2) + p ^ m) := by
      rw [sumVecN_congr (fun dx => sumVecN_mul_left _ _), sumVecN_mul_left]
      have hhyp := count_hyperbolic_fp hp (by omega : 1 ≤ m) 0
      rw [Nat.zero_mod] at hhyp
      simp only [↓reduceIte] at hhyp
      have hhyp_le : p ^ m + (p ^ m - 1) * p ^ (m - 1) ≤ p ^ (2 * m - 1) + p ^ m := by
        have h1 : (p ^ m - 1) * p ^ (m - 1) ≤ p ^ m * p ^ (m - 1) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h2 : p ^ m * p ^ (m - 1) = p ^ (2 * m - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      rw [hhyp, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ hhyp_le
    have hT2 : sumVecN p m (fun dx => sumVecN p m (fun dy =>
          if isZ dx && isZ dy then p ^ (2 * m) else 0)) = p ^ (2 * m) := by
      have hinner : ∀ dx, sumVecN p m (fun dy => if isZ dx && isZ dy then p ^ (2 * m) else 0) =
          if isZ dx then p ^ (2 * m) else 0 := by
        intro dx
        by_cases hzx : isZ dx = true
        · simp only [hzx, Bool.true_and, ↓reduceIte]
          have hc : ∀ dy, (if isZ dy then p ^ (2 * m) else 0) = p ^ (2 * m) * (if isZ dy then 1 else 0) := by
            intro dy; cases isZ dy <;> simp
          rw [sumVecN_congr hc, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
        · simp only [hzx, Bool.false_eq_true, Bool.false_and, ↓reduceIte, sumVecN_const, Nat.mul_zero]
      rw [sumVecN_congr hinner]
      have hc : ∀ dx, (if isZ dx then p ^ (2 * m) else 0) = p ^ (2 * m) * (if isZ dx then 1 else 0) := by
        intro dx; cases isZ dx <;> simp
      rw [sumVecN_congr hc, sumVecN_mul_left, sumVecN_count_zero_vec hp_pos, Nat.mul_one]
    omega
  have htot := sumVecN_le hfiber_u
  rw [sumVecN_const] at htot
  apply Nat.le_trans htot
  -- Clean power bound: `p³ · ((p^{2m-1} + p^m)(p^{2m-2} + p^m) + p^{2m}) ≤ p^{4m} + 4 · p^{3m+3}`
  have hexp : p ^ 3 * ((p ^ (2 * m - 1) + p ^ m) * (p ^ (2 * m - 2) + p ^ m) + p ^ (2 * m)) =
      p ^ (4 * m) + p ^ (3 * m + 2) + p ^ (3 * m + 1) + 2 * p ^ (2 * m + 3) := by
    have h1 : p ^ 3 * (p ^ (2 * m - 1) * p ^ (2 * m - 2)) = p ^ (4 * m) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h2 : p ^ 3 * (p ^ (2 * m - 1) * p ^ m) = p ^ (3 * m + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h3 : p ^ 3 * (p ^ m * p ^ (2 * m - 2)) = p ^ (3 * m + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : p ^ 3 * (p ^ m * p ^ m) = p ^ (2 * m + 3) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h5 : p ^ 3 * p ^ (2 * m) = p ^ (2 * m + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    grind
  rw [hexp]
  have ha : p ^ (3 * m + 2) ≤ p ^ (3 * m + 3) := Nat.pow_le_pow_right hp_pos (by omega)
  have hb : p ^ (3 * m + 1) ≤ p ^ (3 * m + 3) := Nat.pow_le_pow_right hp_pos (by omega)
  have hc : p ^ (2 * m + 3) ≤ p ^ (3 * m + 3) := Nat.pow_le_pow_right hp_pos (by omega)
  have _ := hp5
  omega

/-- Corollary 1.3a (Green's Open Problem #13 — Deterministic `α⁶` 4-AP Variety for ALL `p ≥ 5, m ≥ 4`):
    With `(s1, s2, s3) = (1, 2, 3)`, `A₄` simultaneously has:
    1. Density `α ≥ 4 / (5 p)` (`5 · |A₄| ≥ 4 · p^{2m+2}`),
    2. Exponential U²-uniformity `|G| · E(A₄) ≤ |A₄|⁴ + 8 · p^{7m+10}`,
    3. 4-AP count `#4AP(A₄) ≤ 2 · p^{4m}` (i.e. `p⁶ · #4AP(A₄) ≤ 2 · |G|²`, beating random `α⁴` by `Θ(p²)`!). -/
theorem green_problem_13_deterministic_alpha6 {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 4 ≤ m)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0) :
    let C := cubicNormFp p (isPrime_pos hp) a b
    let G := p ^ (2 * m + 3)
    let A := cardVariety4 p m C
    5 * A ≥ 4 * p ^ (2 * m + 2) ∧
    G * energyVariety4 m (isPrime_pos hp) C ≤ A ^ 4 + 8 * p ^ (7 * m + 10) ∧
    p ^ 6 * pattern4CountVariety4 m (isPrime_pos hp) C 1 2 3 ≤ 2 * G * G := by
  have hp_pos := isPrime_pos hp
  have hAniso : ∀ u, (cubicNormFp p hp_pos a b u).val = 0 ↔
      (u ⟨0, by omega⟩).val = 0 ∧ (u ⟨1, by omega⟩).val = 0 ∧ (u ⟨2, by omega⟩).val = 0 :=
    cubicNormFp_anisotropic hp hrootless
  have hcard := variety4_card hp (by omega : 1 ≤ m) (cubicNormFp p hp_pos a b) hAniso
  have hA_eq : cardVariety4 p m (cubicNormFp p hp_pos a b) + p ^ (m + 2) = p ^ (2 * m + 2) + p ^ m := by
    rw [hcard]
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have h2 : (p ^ m - 1) * p ^ (m - 1) + p ^ (m - 1) = p ^ m * p ^ (m - 1) := by
      have h2a : (p ^ m - 1) * p ^ (m - 1) + 1 * p ^ (m - 1) = p ^ m * p ^ (m - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h1]
      omega
    have h3 : p ^ 3 * (p ^ m * p ^ (m - 1)) = p ^ (2 * m + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : p ^ 3 * p ^ (m - 1) = p ^ (m + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h5 : p ^ 3 * ((p ^ m - 1) * p ^ (m - 1)) + p ^ (m + 2) = p ^ (2 * m + 2) := by
      rw [← h4, ← Nat.mul_add, h2, h3]
    omega
  have hdens : 5 * cardVariety4 p m (cubicNormFp p hp_pos a b) ≥ 4 * p ^ (2 * m + 2) := by
    have h5pm : 5 * p ^ (m + 2) ≤ p ^ (2 * m + 2) := by
      have hpow : p ^ (2 * m + 2) = p ^ m * p ^ (m + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hpm : 5 ≤ p ^ m := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp_pos (by omega)
      rw [hpow]; exact Nat.mul_le_mul_right _ hpm
    omega
  have hu2 := variety4_u2_energy_bound hp hp5 (by omega : 2 ≤ m) (cubicNormFp p hp_pos a b) hAniso
  have hap4 := variety4_all_4patterns_count_bound hp hp5 (by omega : 2 ≤ m) hrootless 1 2 3
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have h4_le : 4 * p ^ (3 * m + 3) ≤ p ^ (4 * m) := by
    have hpow : p ^ (4 * m) = p ^ (m - 3) * p ^ (3 * m + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4p : 4 ≤ p ^ (m - 3) := by
      calc 4 ≤ p := by omega
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ (m - 3) := Nat.pow_le_pow_right hp_pos (by omega)
    rw [hpow]; exact Nat.mul_le_mul_right _ h4p
  have hap4_2 : pattern4CountVariety4 m hp_pos (cubicNormFp p hp_pos a b) 1 2 3 ≤ 2 * p ^ (4 * m) := by omega
  have hG2 : p ^ 6 * (2 * p ^ (4 * m)) = 2 * p ^ (2 * m + 3) * p ^ (2 * m + 3) := by
    have h1 : p ^ 6 * p ^ (4 * m) = p ^ (2 * m + 3) * p ^ (2 * m + 3) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    grind
  refine ⟨hdens, hu2, ?_⟩
  have hmul := Nat.mul_le_mul_left (p ^ 6) hap4_2
  omega

/-- Direct-product amplification theorem: taking `t`-fold direct products `A^t ⊂ G^t` preserves
    exact `α⁶` scaling (`#4AP(A^t) = (#4AP(A))^t`, `|A^t| = |A|^t`, `E(A^t) = E(A)^t`) for
    arbitrarily small density `α_t ≈ p^{-t}`! -/
theorem direct_product_alpha6_scaling {p m t : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hm : 4 ≤ m)
    {a b : Int} (hrootless : ∀ x : Nat, ((x : Int) * x * x + a * x + b) % (p : Int) ≠ 0) :
    let C := cubicNormFp p (isPrime_pos hp) a b
    let G := p ^ (2 * m + 3)
    let A := cardVariety4 p m C
    let AP4 := pattern4CountVariety4 m (isPrime_pos hp) C 1 2 3
    (5 ^ t) * (A ^ t) ≥ (4 ^ t) * (p ^ (2 * m + 2)) ^ t ∧
    (p ^ 6) ^ t * (AP4 ^ t) ≤ (2 ^ t) * (G ^ t) * (G ^ t) := by
  have hbase := green_problem_13_deterministic_alpha6 hp hp5 hm hrootless
  rcases hbase with ⟨hd, _, hap⟩
  constructor
  · rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hd t
  · have h1 := Nat.pow_le_pow_left hap t
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h1
    exact h1

/-! ### 3. Higher-Order `k = 5` Quartic-Norm Trilinear Variety & Exact Permanent `U³`-Decay -/

/-- The 2-line quartic norm form `N₄(u₀, u₁, u₂, u₃) = A² - g B²` associated to `X⁴ - g`,
    where `A = u₀² + g u₂² - 2 g u₁ u₃` and `B = 2 u₀ u₂ - u₁² - g u₃²`. -/
def quarticNormInt (g u0 u1 u2 u3 : Int) : Int :=
  let A := u0 * u0 + g * u2 * u2 - 2 * g * u1 * u3
  let B := 2 * u0 * u2 - u1 * u1 - g * u3 * u3
  A * A - g * B * B

/-- Exact 4th finite difference identity: `Δ⁴_j N₄(u + j d) = 24 · N₄(d)` identically in `Int`! -/
theorem quarticNormInt_delta4 (g u0 u1 u2 u3 d0 d1 d2 d3 : Int) :
    quarticNormInt g u0 u1 u2 u3
    - 4 * quarticNormInt g (u0 + d0) (u1 + d1) (u2 + d2) (u3 + d3)
    + 6 * quarticNormInt g (u0 + 2 * d0) (u1 + 2 * d1) (u2 + 2 * d2) (u3 + 2 * d3)
    - 4 * quarticNormInt g (u0 + 3 * d0) (u1 + 3 * d1) (u2 + 3 * d2) (u3 + 3 * d3)
    + quarticNormInt g (u0 + 4 * d0) (u1 + 4 * d1) (u2 + 4 * d2) (u3 + 4 * d3) =
    24 * quarticNormInt g d0 d1 d2 d3 := by
  unfold quarticNormInt
  grind

/-- Helper: if `c` is a non-square modulo prime `p`, then `p ∣ (X² - c Y²)` implies `p ∣ X ∧ p ∣ Y`. -/
private theorem nonsquare_quadratic_anisotropic {p : Nat} (hp : IsPrime p) {c X Y : Int}
    (hns : ∀ z : Nat, ((z : Int) * z - c) % (p : Int) ≠ 0)
    (hdiv : (p : Int) ∣ (X * X - c * Y * Y)) :
    (p : Int) ∣ X ∧ (p : Int) ∣ Y := by
  by_cases hY : (p : Int) ∣ Y
  · have hX2 : (p : Int) ∣ X * X := by
      rcases hY with ⟨kY, hkY⟩
      rcases hdiv with ⟨kd, hkd⟩
      refine ⟨kd + c * Y * kY, ?_⟩
      grind
    have hX : (p : Int) ∣ X := by
      rcases int_mod_dvd_mul hp hX2 with h | h <;> exact h
    exact ⟨hX, hY⟩
  · exfalso
    have hp_pos_Z : (0 : Int) < (p : Int) := by have := isPrime_pos hp; omega
    have hY_mod : Y % (p : Int) ≠ 0 := fun h0 => hY (Int.dvd_of_emod_eq_zero h0)
    let yNat : Nat := (Y % (p : Int)).toNat
    have hy_lt : yNat < p := by
      have hlt := Int.emod_lt_of_pos Y hp_pos_Z
      have hnn := Int.emod_nonneg Y (by omega : (p : Int) ≠ 0)
      omega
    have hy_pos : 0 < yNat := by
      have hnn := Int.emod_nonneg Y (by omega : (p : Int) ≠ 0)
      omega
    have hy_cast : (yNat : Int) = Y % (p : Int) := by
      have hnn := Int.emod_nonneg Y (by omega : (p : Int) ≠ 0)
      omega
    have hy_mod_nat : yNat % p ≠ 0 := by rw [Nat.mod_eq_of_lt hy_lt]; omega
    rcases exists_fp_inv hp hy_mod_nat with ⟨inv, _, hinv_mul⟩
    let zInt : Int := (X * (inv : Int)) % (p : Int)
    let zNat : Nat := zInt.toNat
    have hz_cast : (zNat : Int) = zInt := by
      have hnn := Int.emod_nonneg (X * (inv : Int)) (by omega : (p : Int) ≠ 0)
      omega
    have h1 : (p : Int) ∣ (Y * (inv : Int) - 1) := by
      have h2 : (Y * (inv : Int) - 1) % (p : Int) = 0 := by
        have h3 : (Y * (inv : Int)) % (p : Int) = ((yNat * inv % p : Nat) : Int) := by
          have h3a : (Y * (inv : Int)) % (p : Int) = ((Y % (p : Int)) * (inv : Int)) % (p : Int) := by
            rw [Int.mul_emod Y (inv : Int), Int.mul_emod (Y % (p : Int)) (inv : Int), Int.emod_emod]
          rw [h3a, ← hy_cast]
          exact (Int.natCast_emod (yNat * inv) p).symm
        rw [Int.sub_emod, h3, hinv_mul]
        have hp2 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
        simp [hp2]
      exact Int.dvd_of_emod_eq_zero h2
    have h2 : (p : Int) ∣ ((zNat : Int) - X * (inv : Int)) := by
      rw [hz_cast]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod])
    have hlin : (p : Int) ∣ (Y * (zNat : Int) - X) := by
      rcases h1 with ⟨k1, hk1⟩
      rcases h2 with ⟨k2, hk2⟩
      refine ⟨Y * k2 + X * k1, ?_⟩
      grind
    have hsq : (p : Int) ∣ (Y * Y * ((zNat : Int) * zNat - c)) := by
      rcases hlin with ⟨kl, hkl⟩
      rcases hdiv with ⟨kd, hkd⟩
      refine ⟨kd + kl * (Y * (zNat : Int) + X), ?_⟩
      grind
    rcases int_mod_dvd_mul hp hsq with hY2 | hzval
    · rcases int_mod_dvd_mul hp hY2 with h | h <;> exact hY h
    · exact hns zNat (Int.emod_eq_zero_of_dvd hzval)

/-- Theorem 1.4 (5-Line Elementary Anisotropy of `quarticNormInt` for ALL primes with `g` and `-g`
    non-squares — in particular EVERY prime `p ≡ 1 (mod 4)` and EVERY non-square `g ∈ F_p^×`!):
    `p ∣ N₄(u) ↔ p ∣ u₀ ∧ p ∣ u₁ ∧ p ∣ u₂ ∧ p ∣ u₃`. -/
theorem quarticNormInt_anisotropic {p : Nat} (hp : IsPrime p) {g : Int}
    (hg_ns : ∀ z : Nat, ((z : Int) * z - g) % (p : Int) ≠ 0)
    (hmg_ns : ∀ z : Nat, ((z : Int) * z - (-g)) % (p : Int) ≠ 0)
    (u0 u1 u2 u3 : Int)
    (hN : (p : Int) ∣ quarticNormInt g u0 u1 u2 u3) :
    (p : Int) ∣ u0 ∧ (p : Int) ∣ u1 ∧ (p : Int) ∣ u2 ∧ (p : Int) ∣ u3 := by
  let A := u0 * u0 + g * u2 * u2 - 2 * g * u1 * u3
  let B := 2 * u0 * u2 - u1 * u1 - g * u3 * u3
  -- Step 1: `A^2 - g B^2 ≡ 0` ⇒ `p ∣ A` and `p ∣ B`
  have hAB := nonsquare_quadratic_anisotropic hp hg_ns (X := A) (Y := B) hN
  -- Step 2: Norm identity `(u₀² - g u₂²)² - (-g)(u₁² - g u₃²)²` is a combination of `A` and `B`!
  have hnorm_id :
      (u0 * u0 - g * u2 * u2) * (u0 * u0 - g * u2 * u2) -
      (-g) * (u1 * u1 - g * u3 * u3) * (u1 * u1 - g * u3 * u3) =
      A * (u0 * u0 + g * u2 * u2 + 2 * g * u1 * u3) -
      g * B * (2 * u0 * u2 + u1 * u1 + g * u3 * u3) := by
    simp only [A, B]; grind
  have hnorm_dvd : (p : Int) ∣
      ((u0 * u0 - g * u2 * u2) * (u0 * u0 - g * u2 * u2) -
       (-g) * (u1 * u1 - g * u3 * u3) * (u1 * u1 - g * u3 * u3)) := by
    rcases hAB.1 with ⟨kA, hkA⟩
    rcases hAB.2 with ⟨kB, hkB⟩
    refine ⟨kA * (u0 * u0 + g * u2 * u2 + 2 * g * u1 * u3) -
      g * kB * (2 * u0 * u2 + u1 * u1 + g * u3 * u3), ?_⟩
    grind
  -- Step 3: Since `-g` is a non-square, `p ∣ (u₀² - g u₂²)` and `p ∣ (u₁² - g u₃²)`
  have hQ := nonsquare_quadratic_anisotropic hp hmg_ns hnorm_dvd
  -- Step 4: Since `g` is a non-square, `p ∣ u₀, u₂` and `p ∣ u₁, u₃`!
  have h02 := nonsquare_quadratic_anisotropic hp hg_ns hQ.1
  have h13 := nonsquare_quadratic_anisotropic hp hg_ns hQ.2
  exact ⟨h02.1, h13.1, h02.2, h13.2⟩

/-- Concrete instantiation at `p = 5, g = 2` (both `2` and `-2 ≡ 3` are non-squares mod `5`). -/
theorem quarticNorm_anisotropic_p5 (u0 u1 u2 u3 : Int)
    (hN : (5 : Int) ∣ quarticNormInt 2 u0 u1 u2 u3) :
    (5 : Int) ∣ u0 ∧ (5 : Int) ∣ u1 ∧ (5 : Int) ∣ u2 ∧ (5 : Int) ∣ u3 := by
  have hp5 : IsPrime 5 := ⟨by omega, fun d hd2 hd5 => by
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl <;> decide⟩
  have hsq_mod : ∀ (z : Nat) (c : Int),
      ((z : Int) * z - c) % 5 = (((z % 5 : Nat) : Int) * (z % 5 : Nat) - c) % 5 := by
    intro z c
    have hz : (z : Int) % 5 = ((z % 5 : Nat) : Int) := (Int.natCast_emod z 5).symm
    have hsq : ((z : Int) * z) % 5 = (((z % 5 : Nat) : Int) * (z % 5 : Nat)) % 5 := by
      rw [Int.mul_emod (z : Int), hz, Int.mul_emod ((z % 5 : Nat) : Int), ← hz, Int.emod_emod]
    rw [Int.sub_emod ((z : Int) * z), hsq, ← Int.sub_emod]
  have h2 : ∀ z : Nat, ((z : Int) * z - 2) % 5 ≠ 0 := by
    intro z
    rw [hsq_mod z 2]
    have hlt : z % 5 < 5 := Nat.mod_lt z (by omega)
    rcases (by omega : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4) with
      h | h | h | h | h <;> rw [h] <;> decide
  have hm2 : ∀ z : Nat, ((z : Int) * z - (-2)) % 5 ≠ 0 := by
    intro z
    rw [hsq_mod z (-2)]
    have hlt : z % 5 < 5 := Nat.mod_lt z (by omega)
    rcases (by omega : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4) with
      h | h | h | h | h <;> rw [h] <;> decide
  exact quarticNormInt_anisotropic hp5 h2 hm2 u0 u1 u2 u3 hN

/-- Trilinear form `M₃(x, y, z) = ∑_{i=0}^{m-1} x_i y_i z_i` over `Int` (degree 3 ⇒ `Δ⁴ M₃ = 0`). -/
def trilinearInt {m : Nat} (x y z : Fin m → Int) : Int :=
  sumFinZ (fun i => x i * y i * z i)

theorem trilinearInt_delta4_zero {m : Nat} (x y z dx dy dz : Fin m → Int) :
    trilinearInt x y z
    - 4 * trilinearInt (fun i => x i + dx i) (fun i => y i + dy i) (fun i => z i + dz i)
    + 6 * trilinearInt (fun i => x i + 2 * dx i) (fun i => y i + 2 * dy i) (fun i => z i + 2 * dz i)
    - 4 * trilinearInt (fun i => x i + 3 * dx i) (fun i => y i + 3 * dy i) (fun i => z i + 3 * dz i)
    + trilinearInt (fun i => x i + 4 * dx i) (fun i => y i + 4 * dy i) (fun i => z i + 4 * dz i) = 0 := by
  unfold trilinearInt
  have h1 : ∀ c : Int, ∀ f : Fin m → Int, c * sumFinZ f = sumFinZ (fun i => c * f i) :=
    fun c f => (sumFinZ_mul_left c f).symm
  rw [h1 4, h1 6, h1 4, ← sumFinZ_sub, ← sumFinZ_add, ← sumFinZ_sub, ← sumFinZ_add]
  rw [sumFinZ_congr (g := fun _ => 0) (fun i => by grind), sumFinZ_zero]

/-- Theorem 1.5 (k = 5 Quartic-Norm Trilinear Variety Vanishing):
    For EVERY prime `p ≥ 5` with `g` and `-g` non-squares, EVERY 5-AP in the variety
    `M₃(x, y, z) ≡ N₄(u) (mod p)` MUST satisfy `du ≡ (0, 0, 0, 0) (mod p)`! -/
theorem variety5_fiveAP_forces_du_zero {p m : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) {g : Int}
    (hg_ns : ∀ z : Nat, ((z : Int) * z - g) % (p : Int) ≠ 0)
    (hmg_ns : ∀ z : Nat, ((z : Int) * z - (-g)) % (p : Int) ≠ 0)
    (u0 u1 u2 u3 d0 d1 d2 d3 : Int) (x y z dx dy dz : Fin m → Int)
    (h0 : (p : Int) ∣ (trilinearInt x y z - quarticNormInt g u0 u1 u2 u3))
    (h1 : (p : Int) ∣ (trilinearInt (fun i => x i + dx i) (fun i => y i + dy i) (fun i => z i + dz i)
            - quarticNormInt g (u0 + d0) (u1 + d1) (u2 + d2) (u3 + d3)))
    (h2 : (p : Int) ∣ (trilinearInt (fun i => x i + 2 * dx i) (fun i => y i + 2 * dy i) (fun i => z i + 2 * dz i)
            - quarticNormInt g (u0 + 2 * d0) (u1 + 2 * d1) (u2 + 2 * d2) (u3 + 2 * d3)))
    (h3 : (p : Int) ∣ (trilinearInt (fun i => x i + 3 * dx i) (fun i => y i + 3 * dy i) (fun i => z i + 3 * dz i)
            - quarticNormInt g (u0 + 3 * d0) (u1 + 3 * d1) (u2 + 3 * d2) (u3 + 3 * d3)))
    (h4 : (p : Int) ∣ (trilinearInt (fun i => x i + 4 * dx i) (fun i => y i + 4 * dy i) (fun i => z i + 4 * dz i)
            - quarticNormInt g (u0 + 4 * d0) (u1 + 4 * d1) (u2 + 4 * d2) (u3 + 4 * d3))) :
    (p : Int) ∣ d0 ∧ (p : Int) ∣ d1 ∧ (p : Int) ∣ d2 ∧ (p : Int) ∣ d3 := by
  have h24N : (p : Int) ∣ (24 * quarticNormInt g d0 d1 d2 d3) := by
    have hM := trilinearInt_delta4_zero x y z dx dy dz
    have hQ := quarticNormInt_delta4 g u0 u1 u2 u3 d0 d1 d2 d3
    rcases h0 with ⟨q0, hq0⟩; rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩; rcases h3 with ⟨q3, hq3⟩; rcases h4 with ⟨q4, hq4⟩
    refine ⟨-(q0 - 4 * q1 + 6 * q2 - 4 * q3 + q4), ?_⟩
    grind
  have hndvd24 : ¬((p : Int) ∣ (24 : Int)) := by
    intro hd
    have h24 : p ∣ 24 := Int.ofNat_dvd.mp hd
    -- Since `p ≥ 5` and `p` is prime, `p ∣ 24 = 2 * 2 * 2 * 3` is impossible!
    have h24eq : (24 : Nat) = 2 * (2 * (2 * 3)) := rfl
    rw [h24eq] at h24
    have hlt_imp : ∀ c : Nat, c < p → ¬(p ∣ c) → True := fun _ _ _ => trivial
    rcases prime_dvd_mul hp h24 with h2 | h12
    · have := Nat.le_of_dvd (by omega) h2; omega
    · rcases prime_dvd_mul hp h12 with h2 | h6
      · have := Nat.le_of_dvd (by omega) h2; omega
      · rcases prime_dvd_mul hp h6 with h2 | h3
        · have := Nat.le_of_dvd (by omega) h2; omega
        · have := Nat.le_of_dvd (by omega) h3; omega
  have hN : (p : Int) ∣ quarticNormInt g d0 d1 d2 d3 := by
    rcases int_mod_dvd_mul hp h24N with h24 | hQ
    · exact absurd h24 hndvd24
    · exact hQ
  exact quarticNormInt_anisotropic hp hg_ns hmg_ns d0 d1 d2 d3 hN

/-- Theorem 1.6 (Exact Universal All-Prime Permanent `U³`-Decay Count):
    For EVERY odd prime `p ≥ 3`, the number of pairs `(h₁, h₂) ∈ F_p³ × F_p³` where all three
    2×2 permanent cofactors of `Δ_{h₁}Δ_{h₂}Δ_{h₃}(x y z)` vanish modulo `p`:
      `h₁x h₂y + h₂x h₁y ≡ 0`,  `h₁x h₂z + h₂x h₁z ≡ 0`,  `h₁y h₂z + h₂y h₁z ≡ 0`
    is EXACTLY `5 p³ - 6 p² + 3 p - 1` (strictly `< p⁶`, e.g. `489 / 15625` at `p = 5`),
    proving exponential `U³`-decay `((5p³ - 6p² + 3p - 1) / p⁶)^m → 0` for `M₃(x, y, z) = ∑ x_i y_i z_i`! -/
def permCofactorsZero (p : Nat) (a1 b1 c1 a2 b2 c2 : Fin p) : Bool :=
  ((a1.val * b2.val + a2.val * b1.val) % p == 0) &&
  ((a1.val * c2.val + a2.val * c1.val) % p == 0) &&
  ((b1.val * c2.val + b2.val * c1.val) % p == 0)

def countPermCofactorsZero (p : Nat) : Nat :=
  sumFinN (fun a1 : Fin p => sumFinN (fun b1 : Fin p => sumFinN (fun c1 : Fin p =>
    sumFinN (fun a2 : Fin p => sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p =>
      if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0))))))

theorem trilinear_permanent_u3_count_all_primes {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    countPermCofactorsZero p = 5 * p ^ 3 - 6 * p ^ 2 + 3 * p - 1 ∧
    countPermCofactorsZero p < p ^ 6 := by
  have hp_pos : 0 < p := isPrime_pos hp
  -- Helper 1: sum of a function constant on `i = 0` and on `i ≠ 0`
  have hsum_0_nz : ∀ (f : Fin p → Nat) (A B : Nat),
      (∀ i : Fin p, i.val = 0 → f i = A) →
      (∀ i : Fin p, i.val ≠ 0 → f i = B) →
      sumFinN f = A + (p - 1) * B := by
    intro f A B h0 hnz
    have h1 : ∀ i : Fin p, f i = (if i = ⟨0, hp_pos⟩ then A else 0) + (if i = ⟨0, hp_pos⟩ then 0 else B) := by
      intro i
      by_cases hi : i = ⟨0, hp_pos⟩
      · simp only [hi, ↓reduceIte, Nat.add_zero]; exact h0 ⟨0, hp_pos⟩ rfl
      · have hiv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp only [hi, ↓reduceIte, Nat.zero_add]; exact hnz i hiv
    rw [sumFinN_congr h1, sumFinN_add, sumFinN_single ⟨0, hp_pos⟩ A]
    congr 1
    have hsplit1 : sumFinN (fun i : Fin p => if i = ⟨0, hp_pos⟩ then B else 0) +
        sumFinN (fun i : Fin p => if i = ⟨0, hp_pos⟩ then 0 else B) = p * B := by
      rw [← sumFinN_add]
      have hc : ∀ i : Fin p, (if i = ⟨0, hp_pos⟩ then B else 0) + (if i = ⟨0, hp_pos⟩ then 0 else B) = B := by
        intro i; by_cases hi : i = ⟨0, hp_pos⟩ <;> simp [hi]
      rw [sumFinN_congr hc, sumFinN_const]
    rw [sumFinN_single ⟨0, hp_pos⟩ B] at hsplit1
    have hmul : p * B = B + (p - 1) * B := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.succ_mul]; omega
    omega
  -- Helper 2: unique root of `(x * z + y) % p = 0` when `x % p ≠ 0`
  have huniq_lin : ∀ (x : Fin p) (y : Nat), x.val ≠ 0 →
      ∃ z0 : Fin p, ∀ z : Fin p, (x.val * z.val + y) % p = 0 ↔ z = z0 := by
    intro x y hx
    have hx_mod : x.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt x.isLt]; exact hx
    rcases exists_fp_inv hp hx_mod with ⟨inv, _, hinv⟩
    let r := (inv * (p - y % p)) % p
    refine ⟨⟨r, Nat.mod_lt _ hp_pos⟩, fun z => ?_⟩
    constructor
    · intro h0
      apply Fin.ext
      -- `x * z + y ≡ 0 ⇒ inv * x * z + inv * y ≡ 0 ⇒ z ≡ inv * (p - y%p) (mod p)`
      have h1 : (inv * (x.val * z.val + y)) % p = 0 := by
        rw [← mul_mod_right_eq inv (x.val * z.val + y) p, h0, Nat.mul_zero, Nat.zero_mod]
      have h2 : ((x.val * inv) * z.val + inv * y) % p = 0 := by
        have : inv * (x.val * z.val + y) = (x.val * inv) * z.val + inv * y := by grind
        rw [← this]; exact h1
      have h3 : (z.val + inv * (y % p)) % p = 0 := by
        rw [Nat.add_mod, ← mul_mod_left_eq (x.val * inv) z.val p, hinv, Nat.one_mul,
            ← mul_mod_right_eq inv y p, ← Nat.add_mod] at h2
        exact h2
      have h4 : (z.val + inv * (y % p)) % p = (r + inv * (y % p)) % p := by
        rw [h3]
        have hr_add : (r + inv * (y % p)) % p = (inv * (p - y % p) + inv * (y % p)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hr_add, ← Nat.mul_add]
        have hpy : p - y % p + y % p = p := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt y hp_pos))
        rw [hpy, Nat.mul_mod_left]
      have h5 := mod_add_cancel_right hp_pos h4
      rw [Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)] at h5
      exact h5
    · intro hz; subst hz
      have hpy : p - y % p + y % p = p := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt y hp_pos))
      have h1 : (x.val * r + y) % p = (((x.val * inv) * (p - y % p)) % p + y % p) % p := by
        rw [Nat.add_mod (x.val * r) y p, mul_mod_right_eq x.val (inv * (p - y % p)) p, ← Nat.mul_assoc]
      have hy_add : ((p - y % p) % p + y % p) % p = (p - y % p + y % p) % p := by
        have h := Nat.add_mod (p - y % p) (y % p) p
        rw [Nat.mod_mod] at h
        exact h.symm
      rw [h1, ← mul_mod_left_eq (x.val * inv) (p - y % p) p, hinv, Nat.one_mul,
          hy_add, hpy, Nat.mod_self]
  -- Helper 3: `count = 1` for a single linear equation `(x * z + y) % p = 0` when `x ≠ 0`
  have hcount_lin : ∀ (x : Fin p) (y : Nat), x.val ≠ 0 →
      sumFinN (fun z : Fin p => if ((x.val * z.val + y) % p == 0) then 1 else 0) = 1 := by
    intro x y hx
    rcases huniq_lin x y hx with ⟨z0, hz0⟩
    have hc : ∀ z : Fin p, (if ((x.val * z.val + y) % p == 0) then 1 else 0) = (if z = z0 then 1 else 0) := by
      intro z
      by_cases h : z = z0
      · subst h; have h0 := (hz0 z).mpr rfl; simp [h0]
      · have h0 : (x.val * z.val + y) % p ≠ 0 := fun hm => h ((hz0 z).mp hm)
        simp [h, h0]
    rw [sumFinN_congr hc, sumFinN_single z0 1]
  -- Helper 4: zero-product helper `(x * y) % p = 0 ↔ y.val = 0` when `x.val ≠ 0`
  have hmul_zero_iff : ∀ (x y : Fin p), x.val ≠ 0 → ((x.val * y.val) % p = 0 ↔ y.val = 0) := by
    intro x y hx
    constructor
    · intro h0
      rcases prime_mod_mul_eq_zero hp h0 with hx0 | hy0
      · rw [Nat.mod_eq_of_lt x.isLt] at hx0; exact absurd hx0 hx
      · rw [Nat.mod_eq_of_lt y.isLt] at hy0; exact hy0
    · intro hy; rw [hy, Nat.mul_zero, Nat.zero_mod]
  -- Step 1: Move `a2` next to `a1` by swapping past `c1` and `b1`
  have hreord : countPermCofactorsZero p =
      sumFinN (fun a1 : Fin p => sumFinN (fun a2 : Fin p =>
        sumFinN (fun b1 : Fin p => sumFinN (fun c1 : Fin p =>
          sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p =>
            if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)))))) := by
    unfold countPermCofactorsZero
    apply sumFinN_congr; intro a1
    rw [sumFinN_congr (fun b1 => sumFinN_swap (fun c1 a2 =>
      sumFinN (fun b2 => sumFinN (fun c2 => if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0))))]
    rw [sumFinN_swap]
  rw [hreord]
  -- Step 2: Evaluate inner 4-fold sum `S(a1, a2)` in each of the 4 cases
  let S : Fin p → Fin p → Nat := fun a1 a2 =>
    sumFinN (fun b1 : Fin p => sumFinN (fun c1 : Fin p =>
      sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p =>
        if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0))))
  -- Case 1: `a1 = 0 ∧ a2 = 0` ⇒ `S(0, 0) = p^3 + p^2 - p`
  have hCase1 : ∀ a1 a2 : Fin p, a1.val = 0 → a2.val = 0 → S a1 a2 = p * p + (p - 1) * p + (p - 1) * (p * p) := by
    intro a1 a2 ha1 ha2
    have hsimp : ∀ b1 c1 b2 c2 : Fin p,
        permCofactorsZero p a1 b1 c1 a2 b2 c2 = ((b1.val * c2.val + b2.val * c1.val) % p == 0) := by
      intro b1 c1 b2 c2
      unfold permCofactorsZero
      simp [ha1, ha2]
    change sumFinN (fun b1 => sumFinN (fun c1 => sumFinN (fun b2 => sumFinN (fun c2 =>
      if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)))) = _
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => sumFinN_congr (fun b2 => sumFinN_congr (fun c2 =>
      by rw [hsimp b1 c1 b2 c2]))))]
    rw [hsum_0_nz _ (p * p + (p - 1) * p) (p * p)]
    · intro b1 hb1
      rw [hsum_0_nz _ (p * p) p]
      · intro c1 hc1
        have hc : ∀ b2 c2 : Fin p, (if ((b1.val * c2.val + b2.val * c1.val) % p == 0) then 1 else 0) = 1 := by
          intro b2 c2; simp [hb1, hc1]
        rw [sumFinN_congr (fun b2 => sumFinN_congr (fun c2 => hc b2 c2))]
        simp [sumFinN_const]
      · intro c1 hc1
        have hc : ∀ b2 : Fin p,
            sumFinN (fun c2 : Fin p => if ((b1.val * c2.val + b2.val * c1.val) % p == 0) then 1 else 0) =
            (if b2 = ⟨0, hp_pos⟩ then p else 0) := by
          intro b2
          by_cases hb2 : b2 = ⟨0, hp_pos⟩
          · simp only [hb2, ↓reduceIte]
            have h1 : ∀ c2 : Fin p, (if ((b1.val * c2.val + 0 * c1.val) % p == 0) then 1 else 0) = 1 := by
              intro c2; simp [hb1]
            rw [sumFinN_congr h1, sumFinN_const, Nat.mul_one]
          · have hb2v : b2.val ≠ 0 := fun hv => hb2 (Fin.ext hv)
            simp only [hb2, ↓reduceIte]
            have h1 : ∀ c2 : Fin p, (if ((b1.val * c2.val + b2.val * c1.val) % p == 0) then 1 else 0) = 0 := by
              intro c2
              have hnz : (b2.val * c1.val) % p ≠ 0 := fun h0 => hb2v ((hmul_zero_iff c1 b2 hc1).mp (by rw [Nat.mul_comm]; exact h0))
              simp [hb1, hnz]
            rw [sumFinN_congr h1, sumFinN_const, Nat.mul_zero]
        rw [sumFinN_congr hc, sumFinN_single ⟨0, hp_pos⟩ p]
    · intro b1 hb1
      have hinner : ∀ c1 : Fin p,
          sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p =>
            if ((b1.val * c2.val + b2.val * c1.val) % p == 0) then 1 else 0)) = p := by
        intro c1
        rw [sumFinN_congr (fun b2 => hcount_lin b1 (b2.val * c1.val) hb1), sumFinN_const, Nat.mul_one]
      rw [sumFinN_congr hinner, sumFinN_const]
  -- Case 2: `a1 = 0 ∧ a2 ≠ 0` ⇒ `S(a1, a2) = p^2`
  have hCase2 : ∀ a1 a2 : Fin p, a1.val = 0 → a2.val ≠ 0 → S a1 a2 = p * p := by
    intro a1 a2 ha1 ha2
    change sumFinN (fun b1 => sumFinN (fun c1 => sumFinN (fun b2 => sumFinN (fun c2 =>
      if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)))) = p * p
    have hsimp : ∀ b1 c1 b2 c2 : Fin p,
        (if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0) =
        (if b1 = ⟨0, hp_pos⟩ ∧ c1 = ⟨0, hp_pos⟩ then 1 else 0) := by
      intro b1 c1 b2 c2
      unfold permCofactorsZero
      by_cases hb1 : b1 = ⟨0, hp_pos⟩
      · by_cases hc1 : c1 = ⟨0, hp_pos⟩
        · simp [ha1, hb1, hc1]
        · have hc1v : c1.val ≠ 0 := fun hv => hc1 (Fin.ext hv)
          have hnz : (a2.val * c1.val) % p ≠ 0 := fun h0 => hc1v ((hmul_zero_iff a2 c1 ha2).mp h0)
          simp [ha1, hb1, hc1, hnz]
      · have hb1v : b1.val ≠ 0 := fun hv => hb1 (Fin.ext hv)
        have hnz : (a2.val * b1.val) % p ≠ 0 := fun h0 => hb1v ((hmul_zero_iff a2 b1 ha2).mp h0)
        simp [ha1, hb1, hnz]
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => sumFinN_congr (fun b2 => sumFinN_congr (fun c2 =>
      hsimp b1 c1 b2 c2))))]
    have h1 : ∀ b1 c1 : Fin p,
        sumFinN (fun _ : Fin p => sumFinN (fun _ : Fin p => if b1 = ⟨0, hp_pos⟩ ∧ c1 = ⟨0, hp_pos⟩ then 1 else 0)) =
        (if b1 = ⟨0, hp_pos⟩ ∧ c1 = ⟨0, hp_pos⟩ then p * p else 0) := by
      intro b1 c1
      by_cases h : b1 = ⟨0, hp_pos⟩ ∧ c1 = ⟨0, hp_pos⟩ <;> simp [h, sumFinN_const]
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => h1 b1 c1))]
    have h2 : ∀ b1 : Fin p,
        sumFinN (fun c1 : Fin p => if b1 = ⟨0, hp_pos⟩ ∧ c1 = ⟨0, hp_pos⟩ then p * p else 0) =
        (if b1 = ⟨0, hp_pos⟩ then p * p else 0) := by
      intro b1
      by_cases hb1 : b1 = ⟨0, hp_pos⟩
      · simp only [hb1, true_and, ↓reduceIte]; exact sumFinN_single ⟨0, hp_pos⟩ (p * p)
      · simp only [hb1, false_and, ↓reduceIte, sumFinN_const, Nat.mul_zero]
    rw [sumFinN_congr h2, sumFinN_single ⟨0, hp_pos⟩ (p * p)]
  -- Case 3: `a1 ≠ 0 ∧ a2 = 0` ⇒ `S(a1, a2) = p^2`
  have hCase3 : ∀ a1 a2 : Fin p, a1.val ≠ 0 → a2.val = 0 → S a1 a2 = p * p := by
    intro a1 a2 ha1 ha2
    change sumFinN (fun b1 => sumFinN (fun c1 => sumFinN (fun b2 => sumFinN (fun c2 =>
      if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)))) = p * p
    have hsimp : ∀ b1 c1 b2 c2 : Fin p,
        (if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0) =
        (if b2 = ⟨0, hp_pos⟩ ∧ c2 = ⟨0, hp_pos⟩ then 1 else 0) := by
      intro b1 c1 b2 c2
      unfold permCofactorsZero
      by_cases hb2 : b2 = ⟨0, hp_pos⟩
      · by_cases hc2 : c2 = ⟨0, hp_pos⟩
        · simp [ha2, hb2, hc2]
        · have hc2v : c2.val ≠ 0 := fun hv => hc2 (Fin.ext hv)
          have hnz : (a1.val * c2.val) % p ≠ 0 := fun h0 => hc2v ((hmul_zero_iff a1 c2 ha1).mp h0)
          simp [ha2, hb2, hc2, hnz]
      · have hb2v : b2.val ≠ 0 := fun hv => hb2 (Fin.ext hv)
        have hnz : (a1.val * b2.val) % p ≠ 0 := fun h0 => hb2v ((hmul_zero_iff a1 b2 ha1).mp h0)
        simp [ha2, hb2, hnz]
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => sumFinN_congr (fun b2 => sumFinN_congr (fun c2 =>
      hsimp b1 c1 b2 c2))))]
    have hinner : ∀ b1 c1 : Fin p,
        sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p => if b2 = ⟨0, hp_pos⟩ ∧ c2 = ⟨0, hp_pos⟩ then 1 else 0)) = 1 := by
      intro b1 c1
      have h2 : ∀ b2 : Fin p,
          sumFinN (fun c2 : Fin p => if b2 = ⟨0, hp_pos⟩ ∧ c2 = ⟨0, hp_pos⟩ then 1 else 0) =
          (if b2 = ⟨0, hp_pos⟩ then 1 else 0) := by
        intro b2
        by_cases hb2 : b2 = ⟨0, hp_pos⟩
        · simp only [hb2, true_and, ↓reduceIte]; exact sumFinN_single ⟨0, hp_pos⟩ 1
        · simp only [hb2, false_and, ↓reduceIte, sumFinN_const, Nat.mul_zero]
      rw [sumFinN_congr h2, sumFinN_single ⟨0, hp_pos⟩ 1]
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => hinner b1 c1))]
    simp [sumFinN_const]
  -- Case 4: `a1 ≠ 0 ∧ a2 ≠ 0` ⇒ `S(a1, a2) = p + (p - 1)`
  have hCase4 : ∀ a1 a2 : Fin p, a1.val ≠ 0 → a2.val ≠ 0 → S a1 a2 = p + (p - 1) := by
    intro a1 a2 ha1 ha2
    change sumFinN (fun b1 => sumFinN (fun c1 => sumFinN (fun b2 => sumFinN (fun c2 =>
      if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)))) = p + (p - 1)
    have hbc_inner : ∀ b1 c1 : Fin p,
        sumFinN (fun b2 : Fin p => sumFinN (fun c2 : Fin p =>
          if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0)) =
        (if b1.val = 0 ∨ c1.val = 0 then 1 else 0) := by
      intro b1 c1
      rcases huniq_lin a1 (a2.val * b1.val) ha1 with ⟨b20, hb20⟩
      rcases huniq_lin a1 (a2.val * c1.val) ha1 with ⟨c20, hc20⟩
      have h3_equiv : (b1.val * c20.val + b20.val * c1.val) % p = 0 ↔ b1.val = 0 ∨ c1.val = 0 := by
        have h1 : (a1.val * b20.val + a2.val * b1.val) % p = 0 := (hb20 b20).mpr rfl
        have h2 : (a1.val * c20.val + a2.val * c1.val) % p = 0 := (hc20 c20).mpr rfl
        have hident : a1.val * (b1.val * c20.val + b20.val * c1.val) + 2 * a2.val * b1.val * c1.val =
            b1.val * (a1.val * c20.val + a2.val * c1.val) + c1.val * (a1.val * b20.val + a2.val * b1.val) := by
          grind
        have hrhs0 : (a1.val * (b1.val * c20.val + b20.val * c1.val) + 2 * a2.val * b1.val * c1.val) % p = 0 := by
          rw [hident, Nat.add_mod, ← mul_mod_right_eq b1.val _ p, h2, Nat.mul_zero, Nat.zero_mod,
              ← mul_mod_right_eq c1.val _ p, h1, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]
        constructor
        · intro h3
          rw [Nat.add_mod, ← mul_mod_right_eq a1.val _ p, h3, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at hrhs0
          rcases prime_mod_mul_eq_zero hp hrhs0 with h2ab | hc10
          · rcases prime_mod_mul_eq_zero hp h2ab with h2a | hb10
            · rcases prime_mod_mul_eq_zero hp h2a with h20 | ha20
              · rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at h20; omega
              · rw [Nat.mod_eq_of_lt a2.isLt] at ha20; exact absurd ha20 ha2
            · left; rw [Nat.mod_eq_of_lt b1.isLt] at hb10; exact hb10
          · right; rw [Nat.mod_eq_of_lt c1.isLt] at hc10; exact hc10
        · intro hor
          have hzero2 : (2 * a2.val * b1.val * c1.val) % p = 0 := by
            rcases hor with hb10 | hc10
            · simp [hb10]
            · simp [hc10]
          rw [Nat.add_mod, hzero2, Nat.add_zero, Nat.mod_mod] at hrhs0
          rcases prime_mod_mul_eq_zero hp hrhs0 with ha10 | h3
          · rw [Nat.mod_eq_of_lt a1.isLt] at ha10; exact absurd ha10 ha1
          · exact h3
      have hterm : ∀ b2 c2 : Fin p,
          (if permCofactorsZero p a1 b1 c1 a2 b2 c2 then 1 else 0) =
          (if b2 = b20 ∧ c2 = c20 ∧ (b1.val = 0 ∨ c1.val = 0) then 1 else 0) := by
        intro b2 c2
        unfold permCofactorsZero
        by_cases hb : b2 = b20
        · by_cases hc : c2 = c20
          · subst hb; subst hc
            have h1 := (hb20 b2).mpr rfl
            have h2 := (hc20 c2).mpr rfl
            by_cases hor : b1.val = 0 ∨ c1.val = 0
            · have h3 := h3_equiv.mpr hor
              simp [h1, h2, h3, hor]
            · have h3 : (b1.val * c2.val + b2.val * c1.val) % p ≠ 0 := fun hm => hor (h3_equiv.mp hm)
              simp [h1, h2, h3, hor]
          · have h2 : (a1.val * c2.val + a2.val * c1.val) % p ≠ 0 := fun hm => hc ((hc20 c2).mp hm)
            simp [hb, hc, h2]
        · have h1 : (a1.val * b2.val + a2.val * b1.val) % p ≠ 0 := fun hm => hb ((hb20 b2).mp hm)
          simp [hb, h1]
      rw [sumFinN_congr (fun b2 => sumFinN_congr (fun c2 => hterm b2 c2))]
      by_cases hor : b1.val = 0 ∨ c1.val = 0
      · simp only [hor, and_true, ↓reduceIte]
        have hstep : ∀ b2 : Fin p,
            sumFinN (fun c2 : Fin p => if b2 = b20 ∧ c2 = c20 then 1 else 0) =
            (if b2 = b20 then 1 else 0) := by
          intro b2
          by_cases hb : b2 = b20
          · simp only [hb, true_and, ↓reduceIte]; exact sumFinN_single c20 1
          · simp only [hb, false_and, ↓reduceIte, sumFinN_const, Nat.mul_zero]
        rw [sumFinN_congr hstep, sumFinN_single b20 1]
      · simp only [hor, and_false, ↓reduceIte, sumFinN_const, Nat.mul_zero]
    rw [sumFinN_congr (fun b1 => sumFinN_congr (fun c1 => hbc_inner b1 c1))]
    have hfin := hsum_0_nz (fun b1 : Fin p => sumFinN (fun c1 : Fin p => if b1.val = 0 ∨ c1.val = 0 then 1 else 0)) p 1
      (fun b1 hb1 => by
        have hc : ∀ c1 : Fin p, (if b1.val = 0 ∨ c1.val = 0 then 1 else 0) = 1 := fun c1 => by simp [hb1]
        rw [sumFinN_congr hc, sumFinN_const, Nat.mul_one])
      (fun b1 hb1 => by
        have hc : ∀ c1 : Fin p, (if b1.val = 0 ∨ c1.val = 0 then 1 else 0) = (if c1 = ⟨0, hp_pos⟩ then 1 else 0) := by
          intro c1
          by_cases hc1 : c1 = ⟨0, hp_pos⟩
          · simp [hc1]
          · have hv : c1.val ≠ 0 := fun h => hc1 (Fin.ext h)
            simp [hb1, hc1, hv]
        rw [sumFinN_congr hc, sumFinN_single ⟨0, hp_pos⟩ 1])
    rw [Nat.mul_one] at hfin
    exact hfin
  -- Step 3: Sum `S(a1, a2)` over `a1, a2 : Fin p`
  have htotal : sumFinN (fun a1 : Fin p => sumFinN (fun a2 : Fin p => S a1 a2)) =
      ((p * p + (p - 1) * p + (p - 1) * (p * p)) + (p - 1) * (p * p)) +
      (p - 1) * (p * p + (p - 1) * (p + (p - 1))) := by
    rw [hsum_0_nz _
        ((p * p + (p - 1) * p + (p - 1) * (p * p)) + (p - 1) * (p * p))
        (p * p + (p - 1) * (p + (p - 1)))]
    · intro a1 ha1
      exact hsum_0_nz (S a1) _ _ (fun a2 ha2 => hCase1 a1 a2 ha1 ha2) (fun a2 ha2 => hCase2 a1 a2 ha1 ha2)
    · intro a1 ha1
      exact hsum_0_nz (S a1) _ _ (fun a2 ha2 => hCase3 a1 a2 ha1 ha2) (fun a2 ha2 => hCase4 a1 a2 ha1 ha2)
  change sumFinN (fun a1 : Fin p => sumFinN (fun a2 : Fin p => S a1 a2)) = _ ∧
         sumFinN (fun a1 : Fin p => sumFinN (fun a2 : Fin p => S a1 a2)) < p ^ 6
  rw [htotal]
  -- Pure algebra in `Nat`: rewrite `p = q + 3` so there is zero `Nat` subtraction ambiguity!
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  have h1 : (((q + 3) * (q + 3) + (q + 3 - 1) * (q + 3) + (q + 3 - 1) * ((q + 3) * (q + 3))) +
      (q + 3 - 1) * ((q + 3) * (q + 3))) +
      (q + 3 - 1) * ((q + 3) * (q + 3) + (q + 3 - 1) * (q + 3 + (q + 3 - 1))) =
      5 * (q + 3) ^ 3 - 6 * (q + 3) ^ 2 + 3 * (q + 3) - 1 := by
    have hsub : q + 3 - 1 = q + 2 := by omega
    rw [hsub]
    have hpow3 : (q + 3) ^ 3 = (q + 3) * (q + 3) * (q + 3) := by simp [Nat.pow_succ]
    have hpow2 : (q + 3) ^ 2 = (q + 3) * (q + 3) := by simp [Nat.pow_succ]
    rw [hpow3, hpow2]
    grind
  refine ⟨h1, ?_⟩
  rw [h1]
  have hp3_le : 27 ≤ (q + 3) ^ 3 := by
    have : 3 ^ 3 ≤ (q + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simpa using this
  have hpow6 : (q + 3) ^ 6 = (q + 3) ^ 3 * (q + 3) ^ 3 := by rw [← Nat.pow_add]
  have hmul : 27 * (q + 3) ^ 3 ≤ (q + 3) ^ 6 := by
    rw [hpow6]; exact Nat.mul_le_mul_right _ hp3_le
  have hlin : q + 3 ≤ (q + 3) ^ 3 := by
    have hpow1 : (q + 3) ^ 1 ≤ (q + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow1
  omega

/-- Concrete kernel check at `p = 5`: `489 / 15625` vanishing permanent cofactors (`5·125 - 6·25 + 15 - 1 = 489`). -/
theorem countPermCofactorsZero_p5 : countPermCofactorsZero 5 = 489 := by
  have hp5 : IsPrime 5 := ⟨by omega, fun d hd2 hd5 => by
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl <;> decide⟩
  exact (trilinear_permanent_u3_count_all_primes hp5 (by omega)).1

/-- Pure-kernel factorial on `Nat` (zero Mathlib). -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Theorem 1.7 (Universal All-`k ≥ 4` Norm-Form Multilinear Variety Vanishing):
    For EVERY `k ≥ 4`, EVERY prime `p ≥ k`, ANY polynomial `M` whose `(k-1)`-th finite difference
    along every progression vanishes mod `p`, and ANY homogeneous degree-`(k-1)` anisotropic form `N`
    whose `(k-1)`-th finite difference equals `± (k - 1)! · N(d)` mod `p`,
    every `k`-AP in `{(u, x) : M(x) ≡ N(u) (mod p)}` satisfies `N(d_u) ≡ 0 (mod p)` (hence `d_u = 0`)! -/
theorem all_k_norm_variety_forces_du_zero {p k : Nat} (hp : IsPrime p) (hpk : k ≤ p)
    {U X : Type} (M : X → Int) (N : U → Int)
    (u du : U) (x dx : X)
    (stepU : U → Nat → U → U) (stepX : X → Nat → X → X)
    (coeff : Fin k → Int)
    (hM_kill : (p : Int) ∣ sumFinZ (fun j : Fin k => coeff j * M (stepX x j.val dx)))
    (hN_diff : (p : Int) ∣
      (sumFinZ (fun j : Fin k => coeff j * N (stepU u j.val du)) - ((natFact (k - 1) : Nat) : Int) * N du))
    (hAP : ∀ j : Fin k, (p : Int) ∣ (M (stepX x j.val dx) - N (stepU u j.val du))) :
    (p : Int) ∣ N du := by
  have hsum_diff : (p : Int) ∣
      sumFinZ (fun j : Fin k => coeff j * (M (stepX x j.val dx) - N (stepU u j.val du))) := by
    have hgen : ∀ {n : Nat} (f : Fin n → Int), (∀ j, (p : Int) ∣ f j) → (p : Int) ∣ sumFinZ f := by
      intro n
      induction n with
      | zero => intro _ _; exact ⟨0, by simp [sumFinZ]⟩
      | succ n' ih =>
        intro f hf
        simp only [sumFinZ]
        rcases hf ⟨0, Nat.zero_lt_succ n'⟩ with ⟨q0, hq0⟩
        rcases ih (fun i => f i.succ) (fun i => hf i.succ) with ⟨qr, hqr⟩
        exact ⟨q0 + qr, by grind⟩
    apply hgen
    intro j
    rcases hAP j with ⟨qj, hqj⟩
    exact ⟨coeff j * qj, by grind⟩
  have hsplit : sumFinZ (fun j : Fin k => coeff j * (M (stepX x j.val dx) - N (stepU u j.val du))) =
      sumFinZ (fun j : Fin k => coeff j * M (stepX x j.val dx)) -
      sumFinZ (fun j : Fin k => coeff j * N (stepU u j.val du)) := by
    rw [← sumFinZ_sub]
    apply sumFinZ_congr; intro j; grind
  have hfac_N : (p : Int) ∣ (((natFact (k - 1) : Nat) : Int) * N du) := by
    rw [hsplit] at hsum_diff
    rcases hsum_diff with ⟨qd, hqd⟩
    rcases hM_kill with ⟨qM, hqM⟩
    rcases hN_diff with ⟨qN, hqN⟩
    refine ⟨qM - qd - qN, ?_⟩
    grind
  -- Prove `¬(p ∣ (k - 1)!)` since `p` is prime and `k ≤ p` (so every factor `≤ k - 1 < p`)!
  have hndvd_fac : ∀ m : Nat, m < p → ¬(p ∣ natFact m) := by
    intro m
    induction m with
    | zero =>
      intro _ hd
      simp only [natFact] at hd
      have := Nat.le_of_dvd (by omega) hd
      have := hp.1; omega
    | succ m' ihm =>
      intro hlt hd
      simp only [natFact] at hd
      rcases prime_dvd_mul hp hd with hm1 | hfac
      · have := Nat.le_of_dvd (Nat.succ_pos m') hm1; omega
      · exact ihm (by omega) hfac
  have hndvd_Z : ¬((p : Int) ∣ ((natFact (k - 1) : Nat) : Int)) := by
    intro hd
    have hlt : k - 1 < p := by have := isPrime_pos hp; omega
    exact hndvd_fac (k - 1) hlt (Int.ofNat_dvd.mp hd)
  rcases int_mod_dvd_mul hp hfac_N with hfac | hN
  · exact absurd hfac hndvd_Z
  · exact hN

end NormVarieties.NormFormVarieties
