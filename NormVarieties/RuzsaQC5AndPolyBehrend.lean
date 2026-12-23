/-
  NormVarieties/RuzsaQC5AndPolyBehrend.lean

  Pillar 3 of 0TH-2026-092:
  Ruzsa (2005, Invent. Math.) QC₅-Free Behrend Spheres, Universal All-Degree PC_{2d+1}
  Polynomial-Curve Sphere Obstructions, and Quadratic-Pullback 5-AP Barriers — Zero Mathlib.

  Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, WA, USA

  Headline Theorems (0 sorry, 0 admit, 0 native_decide, 0 floats):
  1. `finDiff_pow_lt` & `finDiff_pow_eq`: Iterated finite-difference operator Δ^m annihilates
     all monomials j^k (k < m) and sends j^m to m! identically over `Int`.
  2. `behrend_sphere_pc_2d1_free`: Universal All-Degree Polynomial-Curve Sphere Obstruction —
     for EVERY degree d ≥ 0, EVERY dimension D ≥ 1, and EVERY radius R : Int, if 2d + 1
     consecutive points v(0), ..., v(2d) of a degree-d polynomial curve in ℤ^D lie on the
     Euclidean sphere ‖v(j)‖² = R, then the curve is CONSTANT (all coefficients c_1 = ... = c_d = 0).
  3. `behrend_sphere_qc5_free`: Every Euclidean sphere in ℤ^D is QC₅-free (any 5 points on
     a sphere with vanishing 3rd finite differences must be identical).
  4. `ruzsa_qc5_free_interval_behrend`: Literal Ruzsa (2005) Appendix construction — for EVERY
     D ≥ 1 and EVERY M ≥ 2, there exists a QC₅-free subset Λ ⊆ {0, 1, ..., (8M)^D - 1} satisfying
       (D · (M - 1)² + 1) · |Λ| ≥ M^D.
  5. `quadratic_pullback_fiveAP_obstruction`: Every 5-AP maps under any quadratic Q(x) = a₂ x² + a₁ x + a₀
     to a QC₅ configuration; hence if Λ is QC₅-free and a₂ ≠ 0, the quadratic pullback Q⁻¹(Λ)
     contains ZERO nontrivial 5-APs!
-/

import NormVarieties.FpCore
import NormVarieties.NormFormVarieties

namespace NormVarieties.RuzsaQC5AndPolyBehrend

open NormVarieties.FpCore
open NormVarieties.NormFormVarieties

/-! ### 1. Iterated Finite Differences & Binomial Monomial Calculus over `Int` -/

/-- Pure-kernel binomial coefficient `C(n, k)` (zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    have hgt : ∀ m k : Nat, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m' ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          simp only [binom]
          rw [ihm k' (by omega), ihm (k' + 1) (by omega)]
    rw [binom_self n, hgt n (n + 1) (by omega)]

theorem binom_pred : ∀ n : Nat, binom (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [binom, binom_pred n, binom_self (n + 1)]

/-- Helper: split the last term off `sumFinZ` over `Fin (n + 1)`. -/
private theorem sumFinZ_split_last : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    sumFinZ f = sumFinZ (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩ := by
  intro n
  induction n with
  | zero => intro f; simp [sumFinZ]
  | succ n' ihn =>
    intro f
    have hL : sumFinZ f = f ⟨0, Nat.zero_lt_succ (n' + 1)⟩ + sumFinZ (fun i : Fin (n' + 1) => f i.succ) := rfl
    have hR : sumFinZ (fun i : Fin (n' + 1) => f ⟨i.val, by omega⟩) =
        f ⟨0, Nat.zero_lt_succ (n' + 1)⟩ + sumFinZ (fun i : Fin n' => f ⟨i.val + 1, by omega⟩) := rfl
    rw [hL, hR, ihn (fun i => f i.succ)]
    have htail : sumFinZ (fun i : Fin n' => f (⟨i.val, by omega⟩ : Fin (n' + 1)).succ) =
        sumFinZ (fun i : Fin n' => f ⟨i.val + 1, by omega⟩) :=
      sumFinZ_congr (fun i => rfl)
    rw [htail]
    have hlast : f (⟨n', by omega⟩ : Fin (n' + 1)).succ = f ⟨n' + 1, by omega⟩ := rfl
    rw [hlast]
    grind

/-- Binomial expansion `((j + 1 : Nat) : Int)^k = ∑_{r=0}^k C(k, r) j^r`. -/
theorem add_one_pow_eq_sum (j : Nat) : ∀ k : Nat,
    ((j + 1 : Nat) : Int) ^ k =
      sumFinZ (fun r : Fin (k + 1) => (binom k r.val : Int) * (j : Int) ^ r.val) := by
  intro k
  induction k with
  | zero =>
    simp [sumFinZ, binom]
  | succ k' ih =>
    have hpow : ((j + 1 : Nat) : Int) ^ (k' + 1) = ((j : Int) + 1) * ((j + 1 : Nat) : Int) ^ k' := by
      have h1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by simp [Int.natCast_add]
      rw [Int.pow_succ, Int.mul_comm, h1]
    rw [hpow, ih, Int.add_mul, Int.one_mul, ← sumFinZ_mul_left]
    -- Peel off `r = 0` from RHS (`Fin (k' + 2)`)
    have hRHS_peel :
        sumFinZ (fun r : Fin (k' + 2) => (binom (k' + 1) r.val : Int) * (j : Int) ^ r.val) =
        1 + sumFinZ (fun r : Fin (k' + 1) => (binom (k' + 1) (r.val + 1) : Int) * (j : Int) ^ (r.val + 1)) := by
      have h0 : sumFinZ (fun r : Fin (k' + 2) => (binom (k' + 1) r.val : Int) * (j : Int) ^ r.val) =
          (binom (k' + 1) 0 : Int) * (j : Int) ^ 0 +
          sumFinZ (fun r : Fin (k' + 1) => (binom (k' + 1) (r.val + 1) : Int) * (j : Int) ^ (r.val + 1)) := rfl
      rw [h0]; simp [binom]
    rw [hRHS_peel, sumFinZ_split_last (fun r : Fin (k' + 1) => (binom (k' + 1) (r.val + 1) : Int) * (j : Int) ^ (r.val + 1))]
    rw [sumFinZ_split_last (fun r : Fin (k' + 1) => (j : Int) * ((binom k' r.val : Int) * (j : Int) ^ r.val))]
    have hfirst_second :
        sumFinZ (fun r : Fin (k' + 1) => (binom k' r.val : Int) * (j : Int) ^ r.val) =
        1 + sumFinZ (fun r : Fin k' => (binom k' (r.val + 1) : Int) * (j : Int) ^ (r.val + 1)) := by
      have h0 : sumFinZ (fun r : Fin (k' + 1) => (binom k' r.val : Int) * (j : Int) ^ r.val) =
          (binom k' 0 : Int) * (j : Int) ^ 0 +
          sumFinZ (fun r : Fin k' => (binom k' (r.val + 1) : Int) * (j : Int) ^ (r.val + 1)) := rfl
      rw [h0]; simp [binom]
    rw [hfirst_second]
    have hcombine :
        sumFinZ (fun i : Fin k' => (j : Int) * ((binom k' i.val : Int) * (j : Int) ^ i.val)) +
        sumFinZ (fun r : Fin k' => (binom k' (r.val + 1) : Int) * (j : Int) ^ (r.val + 1)) =
        sumFinZ (fun i : Fin k' => (binom (k' + 1) (i.val + 1) : Int) * (j : Int) ^ (i.val + 1)) := by
      rw [← sumFinZ_add]
      apply sumFinZ_congr; intro i
      rw [binom, Int.natCast_add, Int.pow_succ]
      grind
    have hlast : (j : Int) * ((binom k' k' : Int) * (j : Int) ^ k') =
        (binom (k' + 1) (k' + 1) : Int) * (j : Int) ^ (k' + 1) := by
      rw [binom_self k', binom_self (k' + 1), Int.pow_succ]; grind
    grind

/-- `((j + 1 : Nat) : Int)^k - j^k = ∑_{r=0}^{k-1} C(k, r) j^r`. -/
theorem add_one_pow_sub_eq_sum (j k : Nat) :
    ((j + 1 : Nat) : Int) ^ k - (j : Int) ^ k =
      sumFinZ (fun r : Fin k => (binom k r.val : Int) * (j : Int) ^ r.val) := by
  have h := add_one_pow_eq_sum j k
  rw [sumFinZ_split_last] at h
  simp only [binom_self, Int.ofNat_one, Int.one_mul] at h
  omega

/-- Iterated forward finite-difference operator `Δ^m f(j)`. -/
def finDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f, j => f j
  | m + 1, f, j => finDiff m f (j + 1) - finDiff m f j

theorem finDiff_add (m : Nat) (f g : Nat → Int) :
    ∀ j : Nat, finDiff m (fun x => f x + g x) j = finDiff m f j + finDiff m g j := by
  induction m with
  | zero => intro j; rfl
  | succ m' ih => intro j; simp only [finDiff]; rw [ih (j + 1), ih j]; grind

theorem finDiff_sub (m : Nat) (f g : Nat → Int) :
    ∀ j : Nat, finDiff m (fun x => f x - g x) j = finDiff m f j - finDiff m g j := by
  induction m with
  | zero => intro j; rfl
  | succ m' ih => intro j; simp only [finDiff]; rw [ih (j + 1), ih j]; grind

theorem finDiff_mul_const (m : Nat) (c : Int) (f : Nat → Int) :
    ∀ j : Nat, finDiff m (fun x => c * f x) j = c * finDiff m f j := by
  induction m with
  | zero => intro j; rfl
  | succ m' ih => intro j; simp only [finDiff]; rw [ih (j + 1), ih j]; grind

theorem finDiff_zero_fun (m : Nat) : ∀ j : Nat, finDiff m (fun _ => 0) j = 0 := by
  induction m with
  | zero => intro j; rfl
  | succ m' ih => intro j; simp only [finDiff, ih]; rfl

theorem finDiff_sumFinZ (m : Nat) {n : Nat} (F : Fin n → Nat → Int) (j : Nat) :
    finDiff m (fun x => sumFinZ (fun i : Fin n => F i x)) j =
      sumFinZ (fun i : Fin n => finDiff m (F i) j) := by
  induction n with
  | zero => simp only [sumFinZ]; exact finDiff_zero_fun m j
  | succ n' ihn =>
    simp only [sumFinZ]
    rw [finDiff_add, ihn (fun i => F i.succ)]

theorem finDiff_succ_shift (m : Nat) (f : Nat → Int) :
    ∀ j : Nat, finDiff (m + 1) f j = finDiff m (fun x => f (x + 1) - f x) j := by
  induction m with
  | zero => intro j; rfl
  | succ m' ih =>
    intro j
    change finDiff (m' + 1) f (j + 1) - finDiff (m' + 1) f j =
           finDiff m' (fun x => f (x + 1) - f x) (j + 1) - finDiff m' (fun x => f (x + 1) - f x) j
    rw [ih (j + 1), ih j]

theorem finDiff_congr_upto (m : Nat) (f g : Nat → Int) :
    ∀ j : Nat, (∀ t : Nat, t ≤ m → f (j + t) = g (j + t)) → finDiff m f j = finDiff m g j := by
  induction m with
  | zero =>
    intro j h; simp only [finDiff]; exact h 0 (Nat.le_refl 0)
  | succ m' ih =>
    intro j h
    simp only [finDiff]
    have h1 : finDiff m' f (j + 1) = finDiff m' g (j + 1) :=
      ih (j + 1) (fun t ht => by
        have := h (t + 1) (by omega)
        have heq : j + 1 + t = j + (t + 1) := by omega
        rw [heq]; exact this)
    have h2 : finDiff m' f j = finDiff m' g j :=
      ih j (fun t ht => h t (by omega))
    rw [h1, h2]

theorem finDiff_const_zero {m : Nat} (hm : 1 ≤ m) (c : Int) (j : Nat) :
    finDiff m (fun _ => c) j = 0 := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [finDiff_succ_shift]
    have h0 : (fun _ : Nat => c - c) = (fun _ : Nat => (0 : Int)) := by funext _; omega
    rw [h0]
    exact finDiff_zero_fun m' j

/-- Theorem 3.0 (Monomial Finite-Difference Calculus):
    `Δ^m (x^k) = 0` for all `k < m`, and `Δ^m (x^m) = m!` identically over `Int`! -/
theorem finDiff_pow_both : ∀ m : Nat,
    (∀ k : Nat, k < m → ∀ j : Nat, finDiff m (fun x => (x : Int) ^ k) j = 0) ∧
    (∀ j : Nat, finDiff m (fun x => (x : Int) ^ m) j = (natFact m : Int)) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro k hk; omega
    · intro j; rfl
  | succ m' ih =>
    rcases ih with ⟨ih_lt, ih_eq⟩
    constructor
    · intro k hk j
      rw [finDiff_succ_shift]
      have hcongr : (fun x : Nat => ((x + 1 : Nat) : Int) ^ k - (x : Int) ^ k) =
          (fun x : Nat => sumFinZ (fun r : Fin k => (binom k r.val : Int) * (x : Int) ^ r.val)) := by
        funext x; exact add_one_pow_sub_eq_sum x k
      rw [hcongr, finDiff_sumFinZ]
      have hterm0 : ∀ r : Fin k, finDiff m' (fun x => (binom k r.val : Int) * (x : Int) ^ r.val) j = 0 := by
        intro r
        rw [finDiff_mul_const, ih_lt r.val (by omega) j, Int.mul_zero]
      rw [sumFinZ_congr hterm0, sumFinZ_zero]
    · intro j
      rw [finDiff_succ_shift]
      have hcongr : (fun x : Nat => ((x + 1 : Nat) : Int) ^ (m' + 1) - (x : Int) ^ (m' + 1)) =
          (fun x : Nat => sumFinZ (fun r : Fin (m' + 1) => (binom (m' + 1) r.val : Int) * (x : Int) ^ r.val)) := by
        funext x; exact add_one_pow_sub_eq_sum x (m' + 1)
      rw [hcongr, finDiff_sumFinZ, sumFinZ_split_last]
      have hlow0 : sumFinZ (fun r : Fin m' =>
          finDiff m' (fun x => (binom (m' + 1) r.val : Int) * (x : Int) ^ r.val) j) = 0 := by
        have h0 : ∀ r : Fin m',
            finDiff m' (fun x => (binom (m' + 1) r.val : Int) * (x : Int) ^ r.val) j = 0 := by
          intro r
          rw [finDiff_mul_const, ih_lt r.val r.isLt j, Int.mul_zero]
        rw [sumFinZ_congr h0, sumFinZ_zero]
      rw [hlow0, Int.zero_add, finDiff_mul_const, ih_eq j, binom_pred m']
      simp only [natFact, Int.natCast_mul]

theorem finDiff_pow_lt {m k : Nat} (hkm : k < m) (j : Nat) :
    finDiff m (fun x => (x : Int) ^ k) j = 0 :=
  (finDiff_pow_both m).1 k hkm j

theorem finDiff_pow_eq (m j : Nat) :
    finDiff m (fun x => (x : Int) ^ m) j = (natFact m : Int) :=
  (finDiff_pow_both m).2 j

theorem natFact_pos : ∀ m : Nat, 0 < natFact m
  | 0 => by decide
  | m + 1 => Nat.mul_pos (Nat.succ_pos m) (natFact_pos m)

/-! ### 2. Theorem 3.1: Universal All-Degree `PC_{2d+1}` Behrend-Sphere Obstruction -/

/-- Polynomial curve of degree `≤ d` in `ℤ^D`: `v(j)_i = ∑_{r=0}^d c(r, i) · j^r`. -/
def polyCurve {d D : Nat} (c : Fin (d + 1) → Fin D → Int) (j : Nat) (i : Fin D) : Int :=
  sumFinZ (fun r : Fin (d + 1) => c r i * (j : Int) ^ r.val)

/-- Squared Euclidean norm `‖v‖² = ∑_{i=0}^{D-1} v(i)²` in `ℤ^D`. -/
def sqNormZ {D : Nat} (v : Fin D → Int) : Int :=
  sumFinZ (fun i : Fin D => v i * v i)

/-- Helper: if `sumFinZ (fun i => a i * a i) = 0` over `Int`, then `a i = 0` for every `i`. -/
theorem sumFinZ_sq_eq_zero {D : Nat} (a : Fin D → Int)
    (hsum : sumFinZ (fun i : Fin D => a i * a i) = 0) :
    ∀ i : Fin D, a i = 0 := by
  induction D with
  | zero => intro i; exact Fin.elim0 i
  | succ D' ih =>
    simp only [sumFinZ] at hsum
    have hnn_sq : ∀ x : Int, 0 ≤ x * x := by
      intro x
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have hneg : 0 ≤ -x := by omega
        have : x * x = (-x) * (-x) := by grind
        rw [this]; exact Int.mul_nonneg hneg hneg
    have hnn_sum : ∀ {n : Nat} (f : Fin n → Int), (∀ k, 0 ≤ f k) → 0 ≤ sumFinZ f := by
      intro n; induction n with
      | zero => intro _ _; simp [sumFinZ]
      | succ n' ihn =>
        intro f hf; simp only [sumFinZ]
        have h0 := hf ⟨0, Nat.zero_lt_succ n'⟩
        have hr := ihn (fun k => f k.succ) (fun k => hf k.succ)
        omega
    have h0_nn : 0 ≤ a ⟨0, Nat.zero_lt_succ D'⟩ * a ⟨0, Nat.zero_lt_succ D'⟩ := hnn_sq _
    have hr_nn : 0 ≤ sumFinZ (fun k : Fin D' => a k.succ * a k.succ) := hnn_sum _ (fun k => hnn_sq _)
    have h0_sq : a ⟨0, Nat.zero_lt_succ D'⟩ * a ⟨0, Nat.zero_lt_succ D'⟩ = 0 := by omega
    have hr_sq : sumFinZ (fun k : Fin D' => a k.succ * a k.succ) = 0 := by omega
    have ha0 : a ⟨0, Nat.zero_lt_succ D'⟩ = 0 := by
      rcases Int.mul_eq_zero.mp h0_sq with h | h <;> exact h
    intro i
    cases i using Fin.cases with
    | zero => exact ha0
    | succ k => exact ih (fun t => a t.succ) hr_sq k

/-- Theorem 3.1 (All-Degree `PC_{2d+1}` Behrend-Sphere Obstruction):
    For EVERY degree `d ≥ 0`, EVERY dimension `D ≥ 1`, and EVERY radius `R : Int`,
    if a degree-`d` polynomial curve `v(j) = ∑_{r=0}^d c_r j^r ∈ ℤ^D` lies on the sphere
    `‖v(j)‖² = R` for `j = 0, 1, ..., 2d`, then ALL non-constant coefficients vanish:
    `c_r = 0` for every `1 ≤ r ≤ d` (so the curve is constant: `v(j) = v(0)` for all `j`)! -/
theorem behrend_sphere_pc_2d1_free : ∀ (d : Nat) {D : Nat}
    (c : Fin (d + 1) → Fin D → Int) (R : Int),
    (∀ j : Nat, j ≤ 2 * d → sqNormZ (polyCurve c j) = R) →
    ∀ (r : Fin (d + 1)), 1 ≤ r.val → ∀ i : Fin D, c r i = 0 := by
  intro d
  induction d with
  | zero =>
    intro D c R _ r hr
    have := r.isLt; omega
  | succ d' ih =>
    intro D c R hSphere
    -- Step 1: Compute `Δ^{2(d'+1)} (‖v(j)‖²) = (2d'+2)! · ‖c_{d'+1}‖²` at `j = 0`!
    let m := 2 * (d' + 1)
    have hdiff_zero : finDiff m (fun j => sqNormZ (polyCurve c j)) 0 = 0 := by
      have hcongr := finDiff_congr_upto m (fun j => sqNormZ (polyCurve c j)) (fun _ => R) 0 (fun t ht => by
        simp only [Nat.zero_add]; exact hSphere t ht)
      rw [hcongr, finDiff_const_zero (by omega : 1 ≤ m) R 0]
    have hdiff_eval : finDiff m (fun j => sqNormZ (polyCurve c j)) 0 =
        (natFact m : Int) * sumFinZ (fun i : Fin D => c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) := by
      unfold sqNormZ
      rw [finDiff_sumFinZ, ← sumFinZ_mul_left]
      apply sumFinZ_congr; intro i
      -- Expand `(polyCurve c j i)^2 = ∑_{r, s} c r i * c s i * j^(r + s)`!
      have hsq_exp : ∀ j : Nat,
          polyCurve c j i * polyCurve c j i =
          sumFinZ (fun r : Fin (d' + 2) => sumFinZ (fun s : Fin (d' + 2) =>
            (c r i * c s i) * (j : Int) ^ (r.val + s.val))) := by
        intro j; unfold polyCurve
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        apply sumFinZ_congr; intro r
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        apply sumFinZ_congr; intro s
        rw [Int.pow_add]; grind
      have hfun : (fun j : Nat => polyCurve c j i * polyCurve c j i) =
          (fun j : Nat => sumFinZ (fun r : Fin (d' + 2) => sumFinZ (fun s : Fin (d' + 2) =>
            (c r i * c s i) * (j : Int) ^ (r.val + s.val)))) := funext hsq_exp
      rw [hfun, finDiff_sumFinZ]
      -- Only `(r, s) = (d' + 1, d' + 1)` has `r + s = 2(d' + 1) = m`; all other pairs have `r + s < m`!
      have hinner : ∀ r : Fin (d' + 2),
          finDiff m (fun j => sumFinZ (fun s : Fin (d' + 2) => (c r i * c s i) * (j : Int) ^ (r.val + s.val))) 0 =
          if r.val = d' + 1 then (natFact m : Int) * (c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) else 0 := by
        intro r
        rw [finDiff_sumFinZ]
        by_cases hr : r.val = d' + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), sumFinZ_split_last]
          have hlow : sumFinZ (fun s : Fin (d' + 1) =>
              finDiff m (fun j => (c r i * c ⟨s.val, by omega⟩ i) * (j : Int) ^ (r.val + s.val)) 0) = 0 := by
            have h0 : ∀ s : Fin (d' + 1),
                finDiff m (fun j => (c r i * c ⟨s.val, by omega⟩ i) * (j : Int) ^ (r.val + s.val)) 0 = 0 := by
              intro s
              rw [finDiff_mul_const, finDiff_pow_lt (by omega) 0, Int.mul_zero]
            rw [sumFinZ_congr h0, sumFinZ_zero]
          rw [hlow, Int.zero_add, finDiff_mul_const]
          have hm_eq : r.val + (d' + 1) = m := by omega
          have hr_fin : r = ⟨d' + 1, by omega⟩ := Fin.ext hr
          rw [hm_eq, hr_fin, finDiff_pow_eq m 0, Int.mul_comm]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
          have h0 : ∀ s : Fin (d' + 2),
              finDiff m (fun j => (c r i * c s i) * (j : Int) ^ (r.val + s.val)) 0 = 0 := by
            intro s
            have hlt : r.val + s.val < m := by have := r.isLt; have := s.isLt; omega
            rw [finDiff_mul_const, finDiff_pow_lt hlt 0, Int.mul_zero]
          rw [sumFinZ_congr h0, sumFinZ_zero]
      rw [sumFinZ_congr hinner, sumFinZ_split_last]
      have hlow_r : sumFinZ (fun r : Fin (d' + 1) =>
          if r.val = d' + 1 then (natFact m : Int) * (c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) else 0) = 0 := by
        have h0 : ∀ r : Fin (d' + 1),
            (if r.val = d' + 1 then (natFact m : Int) * (c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) else 0) = 0 := by
          intro r; have := r.isLt; simp [show r.val ≠ d' + 1 by omega]
        rw [sumFinZ_congr h0, sumFinZ_zero]
      rw [hlow_r, Int.zero_add]
      simp only [↓reduceIte]
    -- Step 2: Deduce `c_{d'+1} i = 0` for all `i : Fin D`!
    have htop_sq0 : sumFinZ (fun i : Fin D => c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) = 0 := by
      have hmul0 : (natFact m : Int) * sumFinZ (fun i : Fin D => c ⟨d' + 1, by omega⟩ i * c ⟨d' + 1, by omega⟩ i) = 0 := by
        rw [← hdiff_eval, hdiff_zero]
      rcases Int.mul_eq_zero.mp hmul0 with hf0 | hs0
      · have hpos := natFact_pos m; omega
      · exact hs0
    have htop_zero : ∀ i : Fin D, c ⟨d' + 1, by omega⟩ i = 0 := sumFinZ_sq_eq_zero _ htop_sq0
    -- Step 3: Truncate to degree `d'` and apply the induction hypothesis!
    let cLow : Fin (d' + 1) → Fin D → Int := fun r => c ⟨r.val, by omega⟩
    have hpoly_eq : ∀ j i, polyCurve c j i = polyCurve cLow j i := by
      intro j i; unfold polyCurve
      rw [sumFinZ_split_last]
      simp only [htop_zero i, Int.zero_mul, Int.add_zero, cLow]
    have hSphere_low : ∀ j : Nat, j ≤ 2 * d' → sqNormZ (polyCurve cLow j) = R := by
      intro j hj
      have h1 := hSphere j (by omega)
      have h2 : polyCurve c j = polyCurve cLow j := funext (fun i => hpoly_eq j i)
      rw [h2] at h1
      exact h1
    have hlow_zero := ih cLow R hSphere_low
    intro r hr i
    by_cases htop : r.val = d' + 1
    · have : r = ⟨d' + 1, by omega⟩ := Fin.ext htop
      rw [this]; exact htop_zero i
    · have hlt : r.val < d' + 1 := by have := r.isLt; omega
      exact hlow_zero ⟨r.val, hlt⟩ hr i

/-! ### 3. Theorem 3.2: Every Euclidean Sphere in `ℤ^D` is `QC₅`-Free -/

/-- A 5-tuple `(y₀, y₁, y₂, y₃, y₄)` is a `QC₅` (quadratic 5-point) configuration iff its
    two 3rd finite differences vanish: `y₀ - 3y₁ + 3y₂ - y₃ = 0` and `y₁ - 3y₂ + 3y₃ - y₄ = 0`. -/
def isQC5Z (y0 y1 y2 y3 y4 : Int) : Prop :=
  y0 - 3 * y1 + 3 * y2 - y3 = 0 ∧ y1 - 3 * y2 + 3 * y3 - y4 = 0

/-- Theorem 3.2 (`QC₅`-Freeness of Every Euclidean Sphere in `ℤ^D`):
    If 5 points `v₀, v₁, v₂, v₃, v₄ ∈ ℤ^D` satisfy coordinatewise `isQC5Z` and lie on the
    same Euclidean sphere `‖v_j‖² = R`, then `v₀ = v₁ = v₂ = v₃ = v₄`! -/
theorem behrend_sphere_qc5_free {D : Nat} (v0 v1 v2 v3 v4 : Fin D → Int) (R : Int)
    (hqc : ∀ i : Fin D, isQC5Z (v0 i) (v1 i) (v2 i) (v3 i) (v4 i))
    (h0 : sqNormZ v0 = R) (h1 : sqNormZ v1 = R) (h2 : sqNormZ v2 = R)
    (h3 : sqNormZ v3 = R) (h4 : sqNormZ v4 = R) :
    v0 = v1 ∧ v1 = v2 ∧ v2 = v3 ∧ v3 = v4 := by
  -- Construct degree-2 integer polynomial curve `2 * v_j = c₀ + c₁ j + c₂ j²`!
  let c : Fin 3 → Fin D → Int := fun r i =>
    match r.val with
    | 0 => 2 * v0 i
    | 1 => -3 * v0 i + 4 * v1 i - v2 i
    | _ => v0 i - 2 * v1 i + v2 i
  have hval : ∀ i : Fin D,
      polyCurve c 0 i = 2 * v0 i ∧
      polyCurve c 1 i = 2 * v1 i ∧
      polyCurve c 2 i = 2 * v2 i ∧
      polyCurve c 3 i = 2 * v3 i ∧
      polyCurve c 4 i = 2 * v4 i := by
    intro i
    rcases hqc i with ⟨hd0, hd1⟩
    unfold polyCurve
    simp only [sumFinZ, c]
    refine ⟨by grind, by grind, by grind, by grind, by grind⟩
  have hsq2 : ∀ w : Fin D → Int, sqNormZ (fun i => 2 * w i) = 4 * sqNormZ w := by
    intro w; unfold sqNormZ; rw [← sumFinZ_mul_left]; apply sumFinZ_congr; intro i; grind
  have hSphere4R : ∀ j : Nat, j ≤ 4 → sqNormZ (polyCurve c j) = 4 * R := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · have : polyCurve c 0 = fun i => 2 * v0 i := funext (fun i => (hval i).1)
      rw [this, hsq2, h0]
    · have : polyCurve c 1 = fun i => 2 * v1 i := funext (fun i => (hval i).2.1)
      rw [this, hsq2, h1]
    · have : polyCurve c 2 = fun i => 2 * v2 i := funext (fun i => (hval i).2.2.1)
      rw [this, hsq2, h2]
    · have : polyCurve c 3 = fun i => 2 * v3 i := funext (fun i => (hval i).2.2.2.1)
      rw [this, hsq2, h3]
    · have : polyCurve c 4 = fun i => 2 * v4 i := funext (fun i => (hval i).2.2.2.2)
      rw [this, hsq2, h4]
  have hvanish := behrend_sphere_pc_2d1_free 2 c (4 * R) hSphere4R
  have hc1 : ∀ i : Fin D, -3 * v0 i + 4 * v1 i - v2 i = 0 := by
    intro i
    let r1 : Fin 3 := ⟨1, by omega⟩
    have h := hvanish r1 (Nat.le_refl 1) i
    simpa only [c, r1] using h
  have hc2 : ∀ i : Fin D, v0 i - 2 * v1 i + v2 i = 0 := by
    intro i
    let r2 : Fin 3 := ⟨2, by omega⟩
    have h := hvanish r2 (Nat.le_succ 1) i
    simpa only [c, r2] using h
  refine ⟨funext (fun i => ?_), funext (fun i => ?_), funext (fun i => ?_), funext (fun i => ?_)⟩
  · have := hc1 i; have := hc2 i; omega
  · have := hc1 i; have := hc2 i; omega
  · have := hc1 i; have := hc2 i; rcases hqc i with ⟨hd0, _⟩; omega
  · have := hc1 i; have := hc2 i; rcases hqc i with ⟨hd0, hd1⟩; omega

/-! ### 4. Theorem 3.3: Literal Ruzsa (2005) `QC₅`-Free Behrend Subset in `[0, (8M)^D)` -/

/-- Base-`B` integer projection `Φ_B(v) = ∑_{i=0}^{D-1} v_i · B^i`. -/
def baseProj (B : Nat) {D : Nat} (v : Fin D → Nat) : Nat :=
  sumFinN (fun i : Fin D => v i * B ^ i.val)

/-- Strict range bound: if `v i < M` and `M ≤ B`, then `baseProj B v < B ^ D`. -/
theorem baseProj_lt {B M : Nat} (hMB : M ≤ B) (hB : 0 < B) :
    ∀ {D : Nat} (v : Fin D → Nat), (∀ i : Fin D, v i < M) → baseProj B v < B ^ D := by
  have _ := hB
  intro D
  induction D with
  | zero => intro _ _; simp [baseProj, sumFinN]
  | succ D' ih =>
    intro v hv
    unfold baseProj
    simp only [sumFinN, Nat.pow_zero, Nat.mul_one]
    have htail : sumFinN (fun i : Fin D' => v i.succ * B ^ i.succ.val) =
        B * baseProj B (fun i : Fin D' => v i.succ) := by
      unfold baseProj
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro i
      simp only [Fin.val_succ, Nat.pow_succ]; grind
    rw [htail]
    have h0 : v ⟨0, Nat.zero_lt_succ D'⟩ < B := Nat.lt_of_lt_of_le (hv ⟨0, Nat.zero_lt_succ D'⟩) hMB
    have hrest : baseProj B (fun i : Fin D' => v i.succ) < B ^ D' :=
      ih (fun i => v i.succ) (fun i => hv i.succ)
    have hpow : B ^ (D' + 1) = B * B ^ D' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : baseProj B (fun i : Fin D' => v i.succ) + 1 ≤ B ^ D' := hrest
    have hmul : B * (baseProj B (fun i : Fin D' => v i.succ) + 1) ≤ B * B ^ D' :=
      Nat.mul_le_mul_left B hle
    grind

/-- Uniqueness of base-`B` digits (`< B`): equal sums imply equal digits! -/
theorem baseProj_inj {B : Nat} (hB : 0 < B) :
    ∀ {D : Nat} (u w : Fin D → Nat),
      (∀ i : Fin D, u i < B) → (∀ i : Fin D, w i < B) →
      baseProj B u = baseProj B w → ∀ i : Fin D, u i = w i := by
  intro D
  induction D with
  | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
  | succ D' ih =>
    intro u w hu hw heq
    unfold baseProj at heq
    simp only [sumFinN, Nat.pow_zero, Nat.mul_one] at heq
    have htail : ∀ f : Fin (D' + 1) → Nat,
        sumFinN (fun i : Fin D' => f i.succ * B ^ i.succ.val) =
        B * baseProj B (fun i : Fin D' => f i.succ) := by
      intro f; unfold baseProj; rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro i; simp only [Fin.val_succ, Nat.pow_succ]; grind
    rw [htail u, htail w] at heq
    have hu0 := hu ⟨0, Nat.zero_lt_succ D'⟩
    have hw0 := hw ⟨0, Nat.zero_lt_succ D'⟩
    have hmod := congrArg (fun x => x % B) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hw0] at hmod
    have hdiv := congrArg (fun x => x / B) heq
    rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt hu0, Nat.div_eq_of_lt hw0, Nat.zero_add, Nat.zero_add] at hdiv
    have hrest := ih (fun i => u i.succ) (fun i => w i.succ) (fun i => hu i.succ) (fun i => hw i.succ) hdiv
    intro i
    cases i using Fin.cases with
    | zero => exact hmod
    | succ k => exact hrest k

/-- Zero-carry lifting for `QC₅` in base `8M`:
    if `v0, v1, v2, v3` have digits `< M` and `Φ_{8M}(v0) + 3 Φ_{8M}(v2) = 3 Φ_{8M}(v1) + Φ_{8M}(v3)`,
    then coordinatewise `v0 i + 3 v2 i = 3 v1 i + v3 i` for every `i : Fin D`! -/
theorem baseProj_no_carry_qc5 {D M : Nat} (hM : 1 ≤ M)
    (v0 v1 v2 v3 : Fin D → Nat)
    (h0 : ∀ i, v0 i < M) (h1 : ∀ i, v1 i < M) (h2 : ∀ i, v2 i < M) (h3 : ∀ i, v3 i < M)
    (heq : baseProj (8 * M) v0 + 3 * baseProj (8 * M) v2 =
           3 * baseProj (8 * M) v1 + baseProj (8 * M) v3) :
    ∀ i : Fin D, v0 i + 3 * v2 i = 3 * v1 i + v3 i := by
  have hlin : ∀ a b : Fin D → Nat,
      baseProj (8 * M) a + 3 * baseProj (8 * M) b =
      baseProj (8 * M) (fun i => a i + 3 * b i) := by
    intro a b; unfold baseProj
    rw [← sumFinN_mul_left, ← sumFinN_add]
    apply sumFinN_congr; intro i; grind
  have hlin' : ∀ a b : Fin D → Nat,
      3 * baseProj (8 * M) a + baseProj (8 * M) b =
      baseProj (8 * M) (fun i => 3 * a i + b i) := by
    intro a b; unfold baseProj
    rw [← sumFinN_mul_left, ← sumFinN_add]
    apply sumFinN_congr; intro i; grind
  rw [hlin v0 v2, hlin' v1 v3] at heq
  exact baseProj_inj (by omega : 0 < 8 * M)
    (fun i => v0 i + 3 * v2 i) (fun i => 3 * v1 i + v3 i)
    (fun i => by have := h0 i; have := h2 i; omega)
    (fun i => by have := h1 i; have := h3 i; omega)
    heq

/-- Squared Euclidean norm on `Fin D → Fin M` as a `Nat`. -/
def sqNormNat {D M : Nat} (v : Fin D → Fin M) : Nat :=
  sumFinN (fun i : Fin D => (v i).val * (v i).val)

theorem sqNormNat_le {D M : Nat} (v : Fin D → Fin M) :
    sqNormNat v ≤ D * (M - 1) ^ 2 := by
  unfold sqNormNat
  have hle : ∀ i : Fin D, (v i).val * (v i).val ≤ (M - 1) ^ 2 := by
    intro i
    have hlt : (v i).val ≤ M - 1 := by have := (v i).isLt; omega
    have hmul := Nat.mul_le_mul hlt hlt
    simpa [Nat.pow_succ] using hmul
  have hs := sumFinN_le hle
  rw [sumFinN_const] at hs
  exact hs

/-- Number of vectors in `{0, ..., M-1}^D` with exact squared norm `R`. -/
def sphereCard (M D R : Nat) : Nat :=
  sumVecN M D (fun v => if sqNormNat v = R then 1 else 0)

/-- General swap between `sumFinN` over `Fin K` and `sumVecN M D`. -/
private theorem sumFinN_sumVecN_swap_gen {K M : Nat} : ∀ {D : Nat} (F : Fin K → (Fin D → Fin M) → Nat),
    sumFinN (fun r : Fin K => sumVecN M D (fun v => F r v)) =
      sumVecN M D (fun v => sumFinN (fun r : Fin K => F r v)) := by
  intro D
  induction D with
  | zero => intro F; simp [sumVecN]
  | succ D' ih =>
    intro F
    simp only [sumVecN]
    rw [sumFinN_swap]
    apply sumFinN_congr; intro a
    exact ih (fun r v => F r (vecCons a v))

/-- Sum of sphere sizes over `R ∈ {0, ..., D(M-1)^2}` equals `M^D`. -/
theorem sum_sphereCard (M D : Nat) :
    sumFinN (fun R : Fin (D * (M - 1) ^ 2 + 1) => sphereCard M D R.val) = M ^ D := by
  unfold sphereCard
  rw [sumFinN_sumVecN_swap_gen]
  have h1 : ∀ v : Fin D → Fin M,
      sumFinN (fun R : Fin (D * (M - 1) ^ 2 + 1) => if sqNormNat v = R.val then 1 else 0) = 1 := by
    intro v
    let R0 : Fin (D * (M - 1) ^ 2 + 1) := ⟨sqNormNat v, Nat.lt_succ_of_le (sqNormNat_le v)⟩
    have hc : ∀ R : Fin (D * (M - 1) ^ 2 + 1),
        (if sqNormNat v = R.val then 1 else 0) = (if R = R0 then 1 else 0) := by
      intro R
      by_cases h : R = R0
      · subst h; simp [R0]
      · have hv : sqNormNat v ≠ R.val := fun heq => h (Fin.ext heq.symm)
        simp [h, hv]
    rw [sumFinN_congr hc, sumFinN_single R0 1]
  rw [sumVecN_congr h1, sumVecN_const, Nat.mul_one]

/-- Theorem 3.3 (Literal Ruzsa 2005 *Invent. Math.* Appendix Theorem — Zero Mathlib!):
    For EVERY dimension `D ≥ 1` and EVERY box side `M ≥ 2`, there exists a radius `R ≤ D(M-1)²`
    such that the base-`8M` projection `Λ_R = {Φ_{8M}(v) : v ∈ [0, M)^D, ‖v‖² = R}` satisfies:
    1. Every `x ∈ Λ_R` lies in `[0, (8M)^D)`,
    2. `Φ_{8M}` is injective on `[0, M)^D` (so `|Λ_R| = sphereCard M D R`),
    3. Behrend lower bound: `(D · (M - 1)² + 1) · sphereCard M D R ≥ M^D`, and
    4. `Λ_R` is 100% `QC₅`-free: any 5 points in `Λ_R` with `y₀ + 3y₂ = 3y₁ + y₃` and
       `y₁ + 3y₃ = 3y₂ + y₄` satisfy `y₀ = y₁ = y₂ = y₃ = y₄`! -/
theorem ruzsa_qc5_free_interval_behrend {D M : Nat} (hM : 2 ≤ M) :
    ∃ R : Nat, R ≤ D * (M - 1) ^ 2 ∧
      M ^ D ≤ (D * (M - 1) ^ 2 + 1) * sphereCard M D R ∧
      (∀ v : Fin D → Fin M, sqNormNat v = R → baseProj (8 * M) (fun i => (v i).val) < (8 * M) ^ D) ∧
      (∀ v0 v1 v2 v3 v4 : Fin D → Fin M,
        sqNormNat v0 = R → sqNormNat v1 = R → sqNormNat v2 = R → sqNormNat v3 = R → sqNormNat v4 = R →
        baseProj (8 * M) (fun i => (v0 i).val) + 3 * baseProj (8 * M) (fun i => (v2 i).val) =
          3 * baseProj (8 * M) (fun i => (v1 i).val) + baseProj (8 * M) (fun i => (v3 i).val) →
        baseProj (8 * M) (fun i => (v1 i).val) + 3 * baseProj (8 * M) (fun i => (v3 i).val) =
          3 * baseProj (8 * M) (fun i => (v2 i).val) + baseProj (8 * M) (fun i => (v4 i).val) →
        v0 = v1 ∧ v1 = v2 ∧ v2 = v3 ∧ v3 = v4) := by
  -- Pigeonhole over `R ∈ Fin (D * (M - 1)^2 + 1)`!
  let K := D * (M - 1) ^ 2 + 1
  have hexR : ∃ R0 : Fin K, M ^ D ≤ K * sphereCard M D R0.val := by
    apply Classical.byContradiction; intro hno
    have hlt : ∀ R0 : Fin K, K * sphereCard M D R0.val < M ^ D := by
      intro R0; have : ¬(M ^ D ≤ K * sphereCard M D R0.val) := fun h => hno ⟨R0, h⟩; omega
    have hsum_lt : sumFinN (fun R0 : Fin K => K * sphereCard M D R0.val) <
        sumFinN (fun _ : Fin K => M ^ D) := by
      -- Since `K ≥ 1`, pointwise `<` implies strict sum `<`!
      have hle : ∀ R0 : Fin K, K * sphereCard M D R0.val + 1 ≤ M ^ D := fun R0 => hlt R0
      have hs := sumFinN_le hle
      rw [sumFinN_add, sumFinN_const, Nat.mul_one] at hs
      omega
    rw [sumFinN_mul_left, sumFinN_const, sum_sphereCard] at hsum_lt
    omega
  rcases hexR with ⟨R0, hR0_size⟩
  refine ⟨R0.val, by have := R0.isLt; omega, hR0_size, ?_, ?_⟩
  · intro v _
    exact baseProj_lt (by omega : M ≤ 8 * M) (by omega : 0 < 8 * M) (fun i => (v i).val) (fun i => (v i).isLt)
  · intro v0 v1 v2 v3 v4 hs0 hs1 hs2 hs3 hs4 hqc1 hqc2
    have hd1 := baseProj_no_carry_qc5 (by omega)
      (fun i => (v0 i).val) (fun i => (v1 i).val) (fun i => (v2 i).val) (fun i => (v3 i).val)
      (fun i => (v0 i).isLt) (fun i => (v1 i).isLt) (fun i => (v2 i).isLt) (fun i => (v3 i).isLt) hqc1
    have hd2 := baseProj_no_carry_qc5 (by omega)
      (fun i => (v1 i).val) (fun i => (v2 i).val) (fun i => (v3 i).val) (fun i => (v4 i).val)
      (fun i => (v1 i).isLt) (fun i => (v2 i).isLt) (fun i => (v3 i).isLt) (fun i => (v4 i).isLt) hqc2
    let liftZ : (Fin D → Fin M) → (Fin D → Int) := fun v i => ((v i).val : Int)
    have hsqZ : ∀ v : Fin D → Fin M, sqNormZ (liftZ v) = (sqNormNat v : Int) := by
      intro v; unfold sqNormZ sqNormNat liftZ
      have hcast : ∀ {n : Nat} (f : Fin n → Nat),
          sumFinZ (fun i : Fin n => (f i : Int)) = (sumFinN f : Int) := by
        intro n; induction n with
        | zero => intro _; simp [sumFinZ, sumFinN]
        | succ n' ihn =>
          intro f; simp only [sumFinZ, sumFinN, Int.natCast_add]; rw [ihn (fun i => f i.succ)]
      have hmul : (fun i : Fin D => ((v i).val : Int) * ((v i).val : Int)) =
          (fun i : Fin D => (((v i).val * (v i).val : Nat) : Int)) := by
        funext i; simp [Int.natCast_mul]
      rw [hmul, hcast]
    have hqcZ : ∀ i : Fin D, isQC5Z (liftZ v0 i) (liftZ v1 i) (liftZ v2 i) (liftZ v3 i) (liftZ v4 i) := by
      intro i; unfold isQC5Z liftZ
      have e1 := hd1 i; have e2 := hd2 i
      constructor <;> omega
    have hres := behrend_sphere_qc5_free (liftZ v0) (liftZ v1) (liftZ v2) (liftZ v3) (liftZ v4) (R0.val : Int)
      hqcZ (by rw [hsqZ, hs0]) (by rw [hsqZ, hs1]) (by rw [hsqZ, hs2]) (by rw [hsqZ, hs3]) (by rw [hsqZ, hs4])
    have hinj_lift : ∀ a b : Fin D → Fin M, liftZ a = liftZ b → a = b := by
      intro a b h
      funext i; apply Fin.ext
      have hi := congrFun h i
      simp only [liftZ] at hi
      omega
    exact ⟨hinj_lift _ _ hres.1, hinj_lift _ _ hres.2.1, hinj_lift _ _ hres.2.2.1, hinj_lift _ _ hres.2.2.2⟩

/-! ### 5. Theorem 3.4: Quadratic-Pullback 5-AP Obstruction (`Q⁻¹(Λ)` Has Zero Nontrivial 5-APs!) -/

/-- Every 5-AP maps under ANY quadratic polynomial `Q(x) = a₂ x² + a₁ x + a₀` to a `QC₅` tuple! -/
theorem quadratic_image_fiveAP_is_qc5 (a2 a1 a0 x d : Int) :
    let Q := fun t : Int => a2 * t * t + a1 * t + a0
    isQC5Z (Q x) (Q (x + d)) (Q (x + 2 * d)) (Q (x + 3 * d)) (Q (x + 4 * d)) := by
  unfold isQC5Z
  constructor <;> grind

/-- Theorem 3.4 (Quadratic-Pullback 5-AP Barrier):
    If `Λ : Int → Prop` is ANY `QC₅`-free set and `Q(x) = a₂ x² + a₁ x + a₀` has `a₂ ≠ 0`,
    then EVERY 5-AP `(x, x+d, x+2d, x+3d, x+4d)` contained in the pullback `{t : Λ (Q t)}`
    MUST be trivial (`d = 0`)! -/
theorem quadratic_pullback_fiveAP_obstruction (Λ : Int → Prop)
    (hΛ : ∀ y0 y1 y2 y3 y4 : Int,
      Λ y0 → Λ y1 → Λ y2 → Λ y3 → Λ y4 → isQC5Z y0 y1 y2 y3 y4 →
      y0 = y1 ∧ y1 = y2 ∧ y2 = y3 ∧ y3 = y4)
    {a2 a1 a0 : Int} (ha2 : a2 ≠ 0) (x d : Int)
    (h0 : Λ (a2 * x * x + a1 * x + a0))
    (h1 : Λ (a2 * (x + d) * (x + d) + a1 * (x + d) + a0))
    (h2 : Λ (a2 * (x + 2 * d) * (x + 2 * d) + a1 * (x + 2 * d) + a0))
    (h3 : Λ (a2 * (x + 3 * d) * (x + 3 * d) + a1 * (x + 3 * d) + a0))
    (h4 : Λ (a2 * (x + 4 * d) * (x + 4 * d) + a1 * (x + 4 * d) + a0)) :
    d = 0 := by
  have hqc := quadratic_image_fiveAP_is_qc5 a2 a1 a0 x d
  rcases hΛ _ _ _ _ _ h0 h1 h2 h3 h4 hqc with ⟨e01, e12, _, _⟩
  -- `Q(x) - 2 Q(x+d) + Q(x+2d) = 2 a₂ d² = 0`!
  have hd2 : 2 * a2 * (d * d) = 0 := by grind
  rcases Int.mul_eq_zero.mp hd2 with h2a | hdd
  · rcases Int.mul_eq_zero.mp h2a with h2 | ha
    · omega
    · exact absurd ha ha2
  · rcases Int.mul_eq_zero.mp hdd with h | h <;> exact h

/-- Concrete non-vacuity check: for `M = 3, D = 2` (`(8M)^D = 576`), radius `R = 5` gives
    `sphereCard 3 2 5 = 2` (points `(1, 2)` and `(2, 1)` on `‖v‖² = 5`), and all radii sum to `9`! -/
theorem ruzsa_sphere_m3_d2_witness :
    sphereCard 3 2 5 = 2 ∧
    sumFinN (fun R : Fin 9 => sphereCard 3 2 R.val) = 9 := by
  decide

end NormVarieties.RuzsaQC5AndPolyBehrend