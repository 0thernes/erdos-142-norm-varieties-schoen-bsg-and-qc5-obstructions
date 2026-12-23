/-
  NormVarieties/NonAbelianSchoenBSG.lean

  Pillar 2 of 0TH-2026-092:
  Sharp Non-Abelian Schoen (2015) K⁴ Balog–Szemerédi–Gowers Theorem &
  Non-Abelian Shao (2018) Almost-All BSG Theorem — Zero Mathlib, Pure Kernel.

  Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, WA, USA

  Key theorems:
  1. `mulEnergy_prod_le_quot`: For EVERY finite group `G` (abelian or non-abelian),
     the left and right quotient energies are equal (`E_L(A) = E_R(A)`) and dominate
     the standard multiplicative energy (`E_×(A) ≤ E_R(A)`).
  2. `shao_almost_all_bsg_nonabelian`: For EVERY finite group `G`, nonempty `A ⊆ G`
     with `K · E_R(A) ≥ |A|³`, and EVERY rational precision `ε = p / q > 0`, there
     exists a translate intersection `B = A ∩ A · t₀⁻¹ ⊆ A` with `4 K |B| > |A|`
     and `q · bad(B) < p · |B|²` (for pairs with `2 K q · r_{A A⁻¹}(u v⁻¹) < p |A|`).
  3. `schoen_sharp_k4_bsg_nonabelian`: For EVERY finite group `G` and nonempty `A ⊆ G`
     with `K · E_R(A) ≥ |A|³` (or `K · E_×(A) ≥ |A|³`), there exists `A' ⊆ A` with:
       `8 K |A'| > |A|`,
       `|A' · (A')⁻¹| ≤ 2048 K³ |A|`, and
       `|A' · (A')⁻¹| ≤ 16384 K⁴ |A'|`.
  4. Concrete non-abelian group witness `S₃` (`FinGroup 6`, verified non-abelian!)
     proving non-vacuity on genuinely non-commutative groups.
-/

import NormVarieties.FpCore

namespace NormVarieties.NonAbelianSchoenBSG

open NormVarieties.FpCore

/-! ### 1. Finite Groups (Arbitrary, Not Assuming Commutativity) -/

/-- A finite group structure on `Fin N` (`0 < N`), not assumed abelian. -/
structure FinGroup (N : Nat) where
  pos : 0 < N
  mul : Fin N → Fin N → Fin N
  one : Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c : Fin N, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin N, mul one a = a
  mul_one : ∀ a : Fin N, mul a one = a
  mul_inv : ∀ a : Fin N, mul a (inv a) = one
  inv_mul : ∀ a : Fin N, mul (inv a) a = one

section GroupBasic

variable {N : Nat} (G : FinGroup N)

theorem mul_left_cancel {a b c : Fin N} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : Fin N} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_inv (a : Fin N) : G.inv (G.inv a) = a := by
  apply mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

theorem inv_mul_rev (a b : Fin N) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv, G.one_mul, G.mul_inv]

theorem sumFinN_bij {N : Nat} (e eInv : Fin N → Fin N)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ y, e (eInv y) = y) (f : Fin N → Nat) :
    sumFinN (fun x => f (e x)) = sumFinN f := by
  have h1 : sumFinN (fun x => f (e x)) =
      sumFinN (fun x => sumFinN (fun y => if y = e x then f y else 0)) := by
    apply sumFinN_congr; intro x
    have hcon : ∀ y : Fin N, (if y = e x then f y else 0) = (if y = e x then f (e x) else 0) := by
      intro y; by_cases hy : y = e x <;> simp [hy]
    rw [sumFinN_congr hcon, sumFinN_single (e x) (f (e x))]
  rw [h1, sumFinN_swap]
  apply sumFinN_congr; intro y
  have hc : ∀ x, (if y = e x then f y else 0) = (if x = eInv y then f y else 0) := by
    intro x
    have hiff : y = e x ↔ x = eInv y :=
      ⟨fun h => by rw [h, hL], fun h => by rw [h, hR]⟩
    by_cases hx : x = eInv y
    · have hy : y = e x := hiff.mpr hx
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · have hy : y ≠ e x := fun h => hx (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hx)]
  rw [sumFinN_congr hc, sumFinN_single (eInv y) (f y)]

theorem sumFinN_mul_left_bij (a : Fin N) (f : Fin N → Nat) :
    sumFinN (fun x : Fin N => f (G.mul a x)) = sumFinN f := by
  exact sumFinN_bij (fun x => G.mul a x) (fun y => G.mul (G.inv a) y)
    (fun x => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
    (fun y => by rw [← G.mul_assoc, G.mul_inv, G.one_mul]) f

theorem sumFinN_mul_right_bij (a : Fin N) (f : Fin N → Nat) :
    sumFinN (fun x : Fin N => f (G.mul x a)) = sumFinN f := by
  exact sumFinN_bij (fun x => G.mul x a) (fun y => G.mul y (G.inv a))
    (fun x => by rw [G.mul_assoc, G.mul_inv, G.mul_one])
    (fun y => by rw [G.mul_assoc, G.inv_mul, G.mul_one]) f

end GroupBasic

/-! ### 2. Sets, Energies, and Quotient-vs-Product Dominance -/

/-- Cardinality of a boolean subset `A ⊆ Fin N`. -/
def cardSet {N : Nat} (A : Fin N → Bool) : Nat :=
  sumFinN (fun x : Fin N => if A x then 1 else 0)

/-- Right-quotient representation count `r_{A A⁻¹}(g) = #{(a₁, a₂) ∈ A² : a₁ a₂⁻¹ = g}`. -/
def repRightQuot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) (g : Fin N) : Nat :=
  sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N =>
    if A a1 && A a2 && (G.mul a1 (G.inv a2) == g) then 1 else 0))

/-- Left-quotient representation count `r_{A⁻¹ A}(g) = #{(a₁, a₂) ∈ A² : a₁⁻¹ a₂ = g}`. -/
def repLeftQuot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) (g : Fin N) : Nat :=
  sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N =>
    if A a1 && A a2 && (G.mul (G.inv a1) a2 == g) then 1 else 0))

/-- Right-quotient multiplicative energy `E_R(A) = ∑_{g ∈ G} r_{A A⁻¹}(g)²`. -/
def mulEnergyRightQuot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) : Nat :=
  sumFinN (fun g : Fin N => let r := repRightQuot G A g; r * r)

/-- Left-quotient multiplicative energy `E_L(A) = ∑_{g ∈ G} r_{A⁻¹ A}(g)²`. -/
def mulEnergyLeftQuot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) : Nat :=
  sumFinN (fun g : Fin N => let r := repLeftQuot G A g; r * r)

/-- Standard multiplicative energy `E_×(A) = #{(a₁, a₂, a₃, a₄) ∈ A⁴ : a₁ a₂ = a₃ a₄}`. -/
def mulEnergyProd {N : Nat} (G : FinGroup N) (A : Fin N → Bool) : Nat :=
  sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N =>
    sumFinN (fun a3 : Fin N => sumFinN (fun a4 : Fin N =>
      if A a1 && A a2 && A a3 && A a4 && (G.mul a1 a2 == G.mul a3 a4) then 1 else 0))))

/-- Translate intersection `A_t = {x ∈ A : x · t ∈ A}`. -/
def shiftInter {N : Nat} (G : FinGroup N) (A : Fin N → Bool) (t : Fin N) : Fin N → Bool :=
  fun x => A x && A (G.mul x t)

/-- Quotient set indicator `A · A⁻¹ = {g ∈ G : ∃ u v ∈ A, u v⁻¹ = g}`. -/
def quotSet {N : Nat} (G : FinGroup N) (A : Fin N → Bool) : Fin N → Bool :=
  fun g => decide (0 < repRightQuot G A g)

/-- Helper: `r_{A A⁻¹}(g) = #{a2 ∈ A : g · a2 ∈ A}`. -/
theorem repRightQuot_single_sum {N : Nat} (G : FinGroup N) (A : Fin N → Bool) (g : Fin N) :
    repRightQuot G A g = sumFinN (fun a2 : Fin N => if A (G.mul g a2) && A a2 then 1 else 0) := by
  unfold repRightQuot
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a2
  have heq : ∀ a1 : Fin N,
      (if A a1 && A a2 && (G.mul a1 (G.inv a2) == g) then 1 else 0) =
      (if a1 = G.mul g a2 then (if A (G.mul g a2) && A a2 then 1 else 0) else 0) := by
    intro a1
    have hiff : G.mul a1 (G.inv a2) = g ↔ a1 = G.mul g a2 := by
      constructor
      · intro h; rw [← h, G.mul_assoc, G.inv_mul, G.mul_one]
      · intro h; rw [h, G.mul_assoc, G.mul_inv, G.mul_one]
    by_cases ha : a1 = G.mul g a2
    · have hm := hiff.mpr ha
      subst ha
      simp only [hm, beq_self_eq_true, Bool.and_true, ↓reduceIte]
    · have hm : (G.mul a1 (G.inv a2) == g) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => ha (hiff.mp h)
      simp only [ha, hm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [sumFinN_congr heq, sumFinN_single (G.mul g a2)]

/-- Key identity 1: `∑_{t ∈ G} |A_t| = |A|²`. -/
theorem sum_card_shiftInter {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    sumFinN (fun t : Fin N => cardSet (shiftInter G A t)) = cardSet A * cardSet A := by
  unfold cardSet shiftInter
  rw [sumFinN_swap]
  have hinner : ∀ x : Fin N,
      sumFinN (fun t : Fin N => if A x && A (G.mul x t) then 1 else 0) =
      (if A x then 1 else 0) * sumFinN (fun y : Fin N => if A y then 1 else 0) := by
    intro x
    cases hAx : A x
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFinN_const, Nat.mul_zero, Nat.zero_mul]
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
      exact sumFinN_mul_left_bij G x (fun y => if A y then 1 else 0)
  rw [sumFinN_congr hinner]
  -- Pull right constant factor `cardSet A` out of `sumFinN`
  have hcomm : ∀ x : Fin N,
      (if A x then 1 else 0) * sumFinN (fun y : Fin N => if A y then 1 else 0) =
      sumFinN (fun y : Fin N => if A y then 1 else 0) * (if A x then 1 else 0) :=
    fun x => Nat.mul_comm _ _
  rw [sumFinN_congr hcomm, sumFinN_mul_left]

/-- Key identity 2: for EVERY `(u, v) ∈ A²`, `#{t ∈ G : u ∈ A_t ∧ v ∈ A_t} = r_{A A⁻¹}(u v⁻¹)`. -/
theorem count_shiftInter_pair {N : Nat} (G : FinGroup N) (A : Fin N → Bool) (u v : Fin N)
    (hu : A u = true) (hv : A v = true) :
    sumFinN (fun t : Fin N => if shiftInter G A t u && shiftInter G A t v then 1 else 0) =
      repRightQuot G A (G.mul u (G.inv v)) := by
  rw [repRightQuot_single_sum]
  -- Bijection `t ↦ v · t` (`a2 = v · t`, inverse `t = v⁻¹ · a2`):
  -- `(u · v⁻¹) · (v · t) = u · t`!
  have hbij := sumFinN_mul_left_bij G v (fun a2 => if A (G.mul (G.mul u (G.inv v)) a2) && A a2 then 1 else 0)
  rw [← hbij]
  apply sumFinN_congr; intro t
  have hsimp : G.mul (G.mul u (G.inv v)) (G.mul v t) = G.mul u t := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv v) v t, G.inv_mul, G.one_mul]
  rw [hsimp]
  unfold shiftInter
  simp only [hu, hv, Bool.true_and]

/-- Key identity 3: `E_R(A) = #{(a₁, a₂, a₃, a₄) ∈ A⁴ : a₁ a₂⁻¹ = a₃ a₄⁻¹}`. -/
theorem mulEnergyRightQuot_eq_quads {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    mulEnergyRightQuot G A =
      sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N =>
        sumFinN (fun a3 : Fin N => sumFinN (fun a4 : Fin N =>
          if A a1 && A a2 && A a3 && A a4 &&
             (G.mul a1 (G.inv a2) == G.mul a3 (G.inv a4)) then 1 else 0)))) := by
  unfold mulEnergyRightQuot repRightQuot
  -- Expand `(∑_{a1, a2} f) * (∑_{a3, a4} f)` as 4-fold sum, then swap `g` inward and collapse via `sumFinN_single`!
  have hexp : ∀ g : Fin N,
      (sumFinN (fun a1 => sumFinN (fun a2 => if A a1 && A a2 && (G.mul a1 (G.inv a2) == g) then 1 else 0))) *
      (sumFinN (fun a3 => sumFinN (fun a4 => if A a3 && A a4 && (G.mul a3 (G.inv a4) == g) then 1 else 0))) =
      sumFinN (fun a1 => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
        if (A a1 && A a2 && A a3 && A a4 && (G.mul a1 (G.inv a2) == g) && (G.mul a3 (G.inv a4) == g))
        then 1 else 0)))) := by
    intro g
    let R := sumFinN (fun a3 => sumFinN (fun a4 => if A a3 && A a4 && (G.mul a3 (G.inv a4) == g) then 1 else 0))
    rw [Nat.mul_comm, ← sumFinN_mul_left]
    apply sumFinN_congr; intro a1
    rw [← sumFinN_mul_left]
    apply sumFinN_congr; intro a2
    rw [Nat.mul_comm, ← sumFinN_mul_left]
    apply sumFinN_congr; intro a3
    rw [← sumFinN_mul_left]
    apply sumFinN_congr; intro a4
    cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;>
      cases (G.mul a1 (G.inv a2) == g) <;> cases (G.mul a3 (G.inv a4) == g) <;> rfl
  rw [sumFinN_congr hexp]
  -- Move `g` inside all four sums
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a1
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a2
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a3
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a4
  have hterm : ∀ g : Fin N,
      (if A a1 && A a2 && A a3 && A a4 && (G.mul a1 (G.inv a2) == g) && (G.mul a3 (G.inv a4) == g) then 1 else 0) =
      (if g = G.mul a1 (G.inv a2) then
        (if A a1 && A a2 && A a3 && A a4 && (G.mul a1 (G.inv a2) == G.mul a3 (G.inv a4)) then 1 else 0)
       else 0) := by
    intro g
    by_cases hg : g = G.mul a1 (G.inv a2)
    · subst hg
      have hsymm : (G.mul a3 (G.inv a4) == G.mul a1 (G.inv a2)) =
                   (G.mul a1 (G.inv a2) == G.mul a3 (G.inv a4)) := by
        by_cases h : G.mul a3 (G.inv a4) = G.mul a1 (G.inv a2)
        · rw [h]
        · have h' : G.mul a1 (G.inv a2) ≠ G.mul a3 (G.inv a4) := fun h2 => h h2.symm
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
      simp only [beq_self_eq_true, Bool.and_true, hsymm, ↓reduceIte]
    · have hne : (G.mul a1 (G.inv a2) == g) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => hg h.symm
      simp only [hg, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [sumFinN_congr hterm, sumFinN_single (G.mul a1 (G.inv a2))]

/-- Key identity 4: `∑_{t ∈ G} |A_t|² = E_R(A)`. -/
theorem sum_sq_card_shiftInter {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    sumFinN (fun t : Fin N => cardSet (shiftInter G A t) * cardSet (shiftInter G A t)) =
      mulEnergyRightQuot G A := by
  have hsq : ∀ t : Fin N,
      cardSet (shiftInter G A t) * cardSet (shiftInter G A t) =
      sumFinN (fun u : Fin N => sumFinN (fun v : Fin N =>
        if shiftInter G A t u && shiftInter G A t v then 1 else 0)) := by
    intro t; unfold cardSet
    rw [Nat.mul_comm, ← sumFinN_mul_left]
    apply sumFinN_congr; intro u
    rw [Nat.mul_comm, ← sumFinN_mul_left]
    apply sumFinN_congr; intro v
    cases shiftInter G A t u <;> cases shiftInter G A t v <;> rfl
  rw [sumFinN_congr hsq]
  rw [sumFinN_swap]
  have hinner : ∀ u : Fin N,
      sumFinN (fun t : Fin N => sumFinN (fun v : Fin N =>
        if shiftInter G A t u && shiftInter G A t v then 1 else 0)) =
      sumFinN (fun v : Fin N =>
        if A u && A v then repRightQuot G A (G.mul u (G.inv v)) else 0) := by
    intro u
    rw [sumFinN_swap]
    apply sumFinN_congr; intro v
    by_cases huv : A u = true ∧ A v = true
    · rcases huv with ⟨hu, hv⟩
      simp only [hu, hv, Bool.and_self, ↓reduceIte]
      exact count_shiftInter_pair G A u v hu hv
    · have hfalse : (A u && A v) = false := by
        cases h1 : A u <;> cases h2 : A v <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ t : Fin N, (if shiftInter G A t u && shiftInter G A t v then 1 else 0) = 0 := by
        intro t; unfold shiftInter
        cases h1 : A u <;> cases h2 : A v <;> simp_all
      rw [sumFinN_congr hz, sumFinN_const, Nat.mul_zero]
  rw [sumFinN_congr hinner]
  rw [mulEnergyRightQuot_eq_quads]
  apply sumFinN_congr; intro u
  apply sumFinN_congr; intro v
  unfold repRightQuot
  by_cases huv : (A u && A v) = true
  · simp only [huv, ↓reduceIte]
    apply sumFinN_congr; intro a1
    apply sumFinN_congr; intro a2
    have hsymm : (G.mul a1 (G.inv a2) == G.mul u (G.inv v)) =
                 (G.mul u (G.inv v) == G.mul a1 (G.inv a2)) := by
      by_cases h : G.mul a1 (G.inv a2) = G.mul u (G.inv v)
      · rw [h]
      · have h' : G.mul u (G.inv v) ≠ G.mul a1 (G.inv a2) := fun h2 => h h2.symm
        rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
    simp only [Bool.and_eq_true] at huv
    rw [hsymm]
    simp only [Bool.true_and]
  · have hfalse : (A u && A v) = false := by cases h : (A u && A v) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, Bool.false_and, ↓reduceIte, sumFinN_const, Nat.mul_zero]

/-- Theorem 2.1 (Non-Abelian Energy Dominance):
    In EVERY finite group `G` (abelian or non-abelian), the left and right quotient energies
    are EQUAL (`E_L(A) = E_R(A)`), AND they dominate the standard product energy (`E_×(A) ≤ E_R(A)`)! -/
theorem mulEnergy_left_eq_right {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    mulEnergyLeftQuot G A = mulEnergyRightQuot G A := by
  -- Express `E_L(A)` as quadruples `a1⁻¹ a2 = a3⁻¹ a4`
  have hEL : mulEnergyLeftQuot G A =
      sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N =>
        sumFinN (fun a3 : Fin N => sumFinN (fun a4 : Fin N =>
          if A a1 && A a2 && A a3 && A a4 &&
             (G.mul (G.inv a1) a2 == G.mul (G.inv a3) a4) then 1 else 0)))) := by
    unfold mulEnergyLeftQuot repLeftQuot
    have hexp : ∀ g : Fin N,
        (sumFinN (fun a1 => sumFinN (fun a2 => if A a1 && A a2 && (G.mul (G.inv a1) a2 == g) then 1 else 0))) *
        (sumFinN (fun a3 => sumFinN (fun a4 => if A a3 && A a4 && (G.mul (G.inv a3) a4 == g) then 1 else 0))) =
        sumFinN (fun a1 => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
          if A a1 && A a2 && A a3 && A a4 && (G.mul (G.inv a1) a2 == g) && (G.mul (G.inv a3) a4 == g)
          then 1 else 0)))) := by
      intro g
      rw [Nat.mul_comm, ← sumFinN_mul_left]
      apply sumFinN_congr; intro a1
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro a2
      rw [Nat.mul_comm, ← sumFinN_mul_left]
      apply sumFinN_congr; intro a3
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro a4
      cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;>
        cases (G.mul (G.inv a1) a2 == g) <;> cases (G.mul (G.inv a3) a4 == g) <;> rfl
    rw [sumFinN_congr hexp, sumFinN_swap]
    apply sumFinN_congr; intro a1
    rw [sumFinN_swap]; apply sumFinN_congr; intro a2
    rw [sumFinN_swap]; apply sumFinN_congr; intro a3
    rw [sumFinN_swap]; apply sumFinN_congr; intro a4
    have hterm : ∀ g : Fin N,
        (if A a1 && A a2 && A a3 && A a4 && (G.mul (G.inv a1) a2 == g) && (G.mul (G.inv a3) a4 == g) then 1 else 0) =
        (if g = G.mul (G.inv a1) a2 then
          (if A a1 && A a2 && A a3 && A a4 && (G.mul (G.inv a1) a2 == G.mul (G.inv a3) a4) then 1 else 0)
         else 0) := by
      intro g
      by_cases hg : g = G.mul (G.inv a1) a2
      · subst hg
        have hsymm : (G.mul (G.inv a3) a4 == G.mul (G.inv a1) a2) =
                     (G.mul (G.inv a1) a2 == G.mul (G.inv a3) a4) := by
          by_cases h : G.mul (G.inv a3) a4 = G.mul (G.inv a1) a2
          · rw [h]
          · have h' : G.mul (G.inv a1) a2 ≠ G.mul (G.inv a3) a4 := fun h2 => h h2.symm
            rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
        simp only [beq_self_eq_true, Bool.and_true, hsymm, ↓reduceIte]
      · have hne : (G.mul (G.inv a1) a2 == g) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => hg h.symm
        simp only [hg, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumFinN_congr hterm, sumFinN_single (G.mul (G.inv a1) a2)]
  rw [hEL, mulEnergyRightQuot_eq_quads]
  -- Algebraic equivalence: `a1⁻¹ a2 = a3⁻¹ a4 ↔ a2 a4⁻¹ = a1 a3⁻¹`!
  -- Swap `(a1, a2, a3, a4)` on LHS to `(a2, a4, a1, a3)`!
  -- Step 1: swap `a1` and `a2`
  rw [sumFinN_swap]
  -- Now order is `a2, a1, a3, a4`. Swap `a3` and `a4` inside `a1`, then swap `a1` and `a4`!
  apply sumFinN_congr; intro a2
  rw [sumFinN_congr (fun a1 => sumFinN_swap (fun a3 a4 =>
    if A a1 && A a2 && A a3 && A a4 && (G.mul (G.inv a1) a2 == G.mul (G.inv a3) a4) then 1 else 0))]
  rw [sumFinN_swap]
  apply sumFinN_congr; intro a4
  apply sumFinN_congr; intro a1
  apply sumFinN_congr; intro a3
  have hiff : G.mul (G.inv a1) a2 = G.mul (G.inv a3) a4 ↔ G.mul a2 (G.inv a4) = G.mul a1 (G.inv a3) := by
    constructor
    · intro h
      -- Multiply `a1⁻¹ a2 = a3⁻¹ a4` on left by `a1` and right by `a4⁻¹`:
      -- `a2 a4⁻¹ = a1 a3⁻¹`
      have h1 := congrArg (fun x => G.mul (G.mul a1 x) (G.inv a4)) h
      simp only [← G.mul_assoc, G.mul_inv, G.one_mul] at h1
      rw [G.mul_assoc (G.mul a1 (G.inv a3)) a4 (G.inv a4), G.mul_inv, G.mul_one] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun x => G.mul (G.inv a1) (G.mul x a4)) h
      rw [G.mul_assoc a2 (G.inv a4) a4, G.inv_mul, G.mul_one] at h1
      rw [← G.mul_assoc (G.inv a1) (G.mul a1 (G.inv a3)) a4, ← G.mul_assoc (G.inv a1) a1 (G.inv a3),
          G.inv_mul, G.one_mul] at h1
      exact h1
  have hbeq : (G.mul (G.inv a1) a2 == G.mul (G.inv a3) a4) =
              (G.mul a2 (G.inv a4) == G.mul a1 (G.inv a3)) := by
    by_cases h : G.mul (G.inv a1) a2 = G.mul (G.inv a3) a4
    · have h' := hiff.mp h; rw [h, h']; simp
    · have h' : G.mul a2 (G.inv a4) ≠ G.mul a1 (G.inv a3) := fun h2 => h (hiff.mpr h2)
      simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  rw [hbeq]
  cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;> rfl

theorem mulEnergy_prod_le_quot {N : Nat} (G : FinGroup N) (A : Fin N → Bool) :
    mulEnergyProd G A ≤ mulEnergyRightQuot G A := by
  -- Express `E_×(A) = ∑_g r_{A⁻¹ A}(g) * r_{A A⁻¹}(g)` via `a1 a2 = a3 a4 ↔ a3⁻¹ a1 = a4 a2⁻¹`!
  have hEprod_exact : mulEnergyProd G A =
      sumFinN (fun g : Fin N => repLeftQuot G A g * repRightQuot G A g) := by
    symm
    have hstep1 : sumFinN (fun g : Fin N => repLeftQuot G A g * repRightQuot G A g) =
        sumFinN (fun a3 => sumFinN (fun a1 => sumFinN (fun a4 => sumFinN (fun a2 =>
          if A a3 && A a1 && A a4 && A a2 && (G.mul a1 a2 == G.mul a3 a4) then 1 else 0)))) := by
      have hexp : ∀ g : Fin N,
          repLeftQuot G A g * repRightQuot G A g =
          sumFinN (fun a3 => sumFinN (fun a1 => sumFinN (fun a4 => sumFinN (fun a2 =>
            if A a3 && A a1 && A a4 && A a2 &&
               (G.mul (G.inv a3) a1 == g) && (G.mul a4 (G.inv a2) == g)
            then 1 else 0)))) := by
        intro g; unfold repLeftQuot repRightQuot
        rw [Nat.mul_comm, ← sumFinN_mul_left]
        apply sumFinN_congr; intro a3
        rw [← sumFinN_mul_left]
        apply sumFinN_congr; intro a1
        rw [Nat.mul_comm, ← sumFinN_mul_left]
        apply sumFinN_congr; intro a4
        rw [← sumFinN_mul_left]
        apply sumFinN_congr; intro a2
        cases A a3 <;> cases A a1 <;> cases A a4 <;> cases A a2 <;>
          cases (G.mul (G.inv a3) a1 == g) <;> cases (G.mul a4 (G.inv a2) == g) <;> rfl
      rw [sumFinN_congr hexp]
      rw [sumFinN_swap]; apply sumFinN_congr; intro a3
      rw [sumFinN_swap]; apply sumFinN_congr; intro a1
      rw [sumFinN_swap]; apply sumFinN_congr; intro a4
      rw [sumFinN_swap]; apply sumFinN_congr; intro a2
      have hterm : ∀ g : Fin N,
          (if A a3 && A a1 && A a4 && A a2 &&
              (G.mul (G.inv a3) a1 == g) && (G.mul a4 (G.inv a2) == g) then 1 else 0) =
          (if g = G.mul (G.inv a3) a1 then
            (if A a3 && A a1 && A a4 && A a2 && (G.mul a1 a2 == G.mul a3 a4) then 1 else 0)
           else 0) := by
        intro g
        have hiff : G.mul a4 (G.inv a2) = G.mul (G.inv a3) a1 ↔ G.mul a1 a2 = G.mul a3 a4 := by
          constructor
          · intro h
            have h1 := congrArg (fun x => G.mul (G.mul a3 x) a2) h
            rw [← G.mul_assoc a3 a4 (G.inv a2), G.mul_assoc (G.mul a3 a4) (G.inv a2) a2, G.inv_mul, G.mul_one] at h1
            rw [← G.mul_assoc a3 (G.inv a3) a1, G.mul_inv, G.one_mul] at h1
            exact h1.symm
          · intro h
            have h1 := congrArg (fun x => G.mul (G.inv a3) (G.mul x (G.inv a2))) h
            rw [G.mul_assoc a1 a2 (G.inv a2), G.mul_inv, G.mul_one] at h1
            rw [G.mul_assoc a3 a4 (G.inv a2), ← G.mul_assoc (G.inv a3) a3 (G.mul a4 (G.inv a2)), G.inv_mul, G.one_mul] at h1
            exact h1.symm
        by_cases hg : g = G.mul (G.inv a3) a1
        · subst hg
          have hbeq : (G.mul a4 (G.inv a2) == G.mul (G.inv a3) a1) =
                      (G.mul a1 a2 == G.mul a3 a4) := by
            by_cases h : G.mul a4 (G.inv a2) = G.mul (G.inv a3) a1
            · have h' := hiff.mp h; rw [h, h']; simp
            · have h' : G.mul a1 a2 ≠ G.mul a3 a4 := fun h2 => h (hiff.mpr h2)
              simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
          simp only [beq_self_eq_true, Bool.and_true, hbeq, ↓reduceIte]
        · have hne : (G.mul (G.inv a3) a1 == g) = false := by
            simp only [beq_eq_false_iff_ne]; exact fun h => hg h.symm
          simp only [hg, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [sumFinN_congr hterm, sumFinN_single (G.mul (G.inv a3) a1)]
    rw [hstep1]
    unfold mulEnergyProd
    -- Reorder `a3, a1, a4, a2` → `a1, a2, a3, a4`
    rw [sumFinN_swap]
    apply sumFinN_congr; intro a1
    rw [sumFinN_congr (fun a3 => sumFinN_swap (fun a4 a2 =>
      if A a3 && A a1 && A a4 && A a2 && (G.mul a1 a2 == G.mul a3 a4) then 1 else 0))]
    rw [sumFinN_swap]
    apply sumFinN_congr; intro a2
    apply sumFinN_congr; intro a3
    apply sumFinN_congr; intro a4
    cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;> rfl
  -- Now apply AM-GM (`2 * x * y ≤ x * x + y * y`) pointwise and sum over `g`!
  have hamgm : 2 * mulEnergyProd G A ≤ mulEnergyLeftQuot G A + mulEnergyRightQuot G A := by
    rw [hEprod_exact]
    unfold mulEnergyLeftQuot mulEnergyRightQuot
    rw [← sumFinN_mul_left, ← sumFinN_add]
    apply sumFinN_le; intro g
    have hamgm_nat : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
      intro x y
      by_cases hle : x ≤ y
      · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
        grind
      · obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
        grind
    exact hamgm_nat (repLeftQuot G A g) (repRightQuot G A g)
  rw [mulEnergy_left_eq_right G A] at hamgm
  omega

/-! ### 3. Theorem 2.2: Non-Abelian Shao (2018) Almost-All BSG Theorem -/

/-- Number of bad pairs `(u, v) ∈ B²` with `thresh · r_{A A⁻¹}(u v⁻¹) < num · |A|`. -/
def badPairCount {N : Nat} (G : FinGroup N) (A B : Fin N → Bool) (thresh num : Nat) : Nat :=
  sumFinN (fun u : Fin N => sumFinN (fun v : Fin N =>
    if B u && B v && decide (thresh * repRightQuot G A (G.mul u (G.inv v)) < num * cardSet A)
    then 1 else 0))

/-- Theorem 2.2 (Non-Abelian Shao 2018 Almost-All BSG — Exact Pure-Integer Version):
    For EVERY finite group `G` (abelian or non-abelian), EVERY nonempty subset `A ⊆ G` with
    `K · E_R(A) ≥ |A|³`, and EVERY rational accuracy `ε = p / q > 0` (`p, q ≥ 1`):
    there exists a right-translate intersection `B = A ∩ A · t₀⁻¹ ⊆ A` such that:
    1. `4 · K · |B| > |A|` (i.e. `|B| > |A| / (4 K)`), and
    2. `q · bad(B) < p · |B|²` (all but `< (p/q) |B|²` pairs `(u, v) ∈ B²` have
       `2 K q · r_{A A⁻¹}(u v⁻¹) ≥ p |A|`). -/
theorem shao_almost_all_bsg_nonabelian {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K p q : Nat} (hK : 0 < K) (hp : 0 < p) (hq : 0 < q) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyRightQuot G A) :
    ∃ t0 : Fin N,
      let B := shiftInter G A t0
      cardSet A < 4 * K * cardSet B ∧
      q * badPairCount G A B (2 * K * q) p < p * (cardSet B * cardSet B) := by
  have _ := hK
  have _ := hq
  -- Step 1: Bound `∑_t (4 K q · bad(A_t)) ≤ 2 p |A|³`
  have hbad_sum :
      sumFinN (fun t : Fin N => 4 * K * q * badPairCount G A (shiftInter G A t) (2 * K * q) p) ≤
      2 * p * cardSet A ^ 3 := by
    rw [sumFinN_mul_left]
    -- Swap `t` inside `badPairCount`
    have hswap_bad :
        sumFinN (fun t : Fin N => badPairCount G A (shiftInter G A t) (2 * K * q) p) =
        sumFinN (fun u : Fin N => sumFinN (fun v : Fin N =>
          if A u && A v && decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)
          then repRightQuot G A (G.mul u (G.inv v)) else 0)) := by
      unfold badPairCount
      rw [sumFinN_swap]
      apply sumFinN_congr; intro u
      rw [sumFinN_swap]
      apply sumFinN_congr; intro v
      by_cases hcond : (A u && A v &&
          decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨hu, hv⟩, hlt⟩
        have hc : ∀ t : Fin N,
            (if shiftInter G A t u && shiftInter G A t v &&
                decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)
             then 1 else 0) =
            (if shiftInter G A t u && shiftInter G A t v then 1 else 0) := by
          intro t; simp only [hlt, Bool.and_true]
        rw [sumFinN_congr hc]
        exact count_shiftInter_pair G A u v hu hv
      · have hf : (A u && A v &&
            decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)) = false := by
          cases h : (A u && A v && decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ t : Fin N,
            (if shiftInter G A t u && shiftInter G A t v &&
                decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)
             then 1 else 0) = 0 := by
          intro t; unfold shiftInter
          cases h1 : A u <;> cases h2 : A v <;>
            cases h3 : decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A) <;> simp_all
        rw [sumFinN_congr hz, sumFinN_const, Nat.mul_zero]
    rw [hswap_bad]
    -- Multiply inside: `4 K q * r = 2 * (2 K q * r) ≤ 2 * (p * |A|)` for every bad `(u, v) ∈ A²`!
    rw [← sumFinN_mul_left]
    have hle1 : sumFinN (fun u : Fin N =>
        4 * K * q * sumFinN (fun v : Fin N =>
          if A u && A v && decide (2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A)
          then repRightQuot G A (G.mul u (G.inv v)) else 0)) ≤
      sumFinN (fun u : Fin N => sumFinN (fun v : Fin N =>
        if A u && A v then 2 * p * cardSet A else 0)) := by
      apply sumFinN_le; intro u
      rw [← sumFinN_mul_left]
      apply sumFinN_le; intro v
      by_cases huv : (A u && A v) = true
      · simp only [huv, Bool.true_and, ↓reduceIte]
        by_cases hlt : 2 * K * q * repRightQuot G A (G.mul u (G.inv v)) < p * cardSet A
        · simp only [hlt, decide_true, ↓reduceIte]
          have : 4 * K * q * repRightQuot G A (G.mul u (G.inv v)) =
                 2 * (2 * K * q * repRightQuot G A (G.mul u (G.inv v))) := by grind
          grind
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
          exact Nat.zero_le _
      · have hf : (A u && A v) = false := by cases h : (A u && A v) <;> simp_all
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.le_refl]
    apply Nat.le_trans hle1
    have hcard_sq : sumFinN (fun u : Fin N => sumFinN (fun v : Fin N =>
        if A u && A v then 2 * p * cardSet A else 0)) = 2 * p * cardSet A ^ 3 := by
      have h1 : ∀ u v : Fin N,
          (if A u && A v then 2 * p * cardSet A else 0) =
          (2 * p * cardSet A) * (if A u then 1 else 0) * (if A v then 1 else 0) := by
        intro u v; cases A u <;> cases A v <;> simp
      rw [sumFinN_congr (fun u => sumFinN_congr (fun v => h1 u v))]
      have h2 : ∀ u : Fin N,
          sumFinN (fun v : Fin N => (2 * p * cardSet A) * (if A u then 1 else 0) * (if A v then 1 else 0)) =
          (2 * p * cardSet A) * (if A u then 1 else 0) * cardSet A := by
        intro u; rw [sumFinN_mul_left]; rfl
      rw [sumFinN_congr h2]
      have h3 : ∀ u : Fin N,
          (2 * p * cardSet A) * (if A u then 1 else 0) * cardSet A =
          (2 * p * cardSet A * cardSet A) * (if A u then 1 else 0) := fun u => by grind
      rw [sumFinN_congr h3, sumFinN_mul_left]
      change 2 * p * cardSet A * cardSet A * cardSet A = 2 * p * cardSet A ^ 3
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hcard_sq]; exact Nat.le_refl _
  -- Step 2: Compare global sums:
  -- `∑_t (4 K q bad(A_t) + p |A| |A_t|) ≤ 3 p |A|³ < 4 p |A|³ ≤ ∑_t (4 K p |A_t|²)`!
  let LHS : Fin N → Nat := fun t =>
    4 * K * q * badPairCount G A (shiftInter G A t) (2 * K * q) p +
    p * cardSet A * cardSet (shiftInter G A t)
  let RHS : Fin N → Nat := fun t =>
    4 * K * p * (cardSet (shiftInter G A t) * cardSet (shiftInter G A t))
  have hsum_strict : sumFinN LHS < sumFinN RHS := by
    have hLHS : sumFinN LHS ≤ 3 * (p * cardSet A ^ 3) := by
      simp only [LHS]
      rw [sumFinN_add, sumFinN_mul_left (p * cardSet A), sum_card_shiftInter]
      have hpow : p * cardSet A * (cardSet A * cardSet A) = p * cardSet A ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero]; grind
      have h2 : 2 * p * cardSet A ^ 3 = 2 * (p * cardSet A ^ 3) := by grind
      omega
    have hRHS : 4 * (p * cardSet A ^ 3) ≤ sumFinN RHS := by
      simp only [RHS]
      rw [sumFinN_mul_left, sum_sq_card_shiftInter]
      have hmul := Nat.mul_le_mul_left (4 * p) hE
      have h1 : 4 * p * (K * mulEnergyRightQuot G A) = 4 * K * p * mulEnergyRightQuot G A := by grind
      have h2 : 4 * p * cardSet A ^ 3 = 4 * (p * cardSet A ^ 3) := by grind
      omega
    have hA3_pos : 0 < p * cardSet A ^ 3 := by
      have hA3 : 0 < cardSet A ^ 3 := Nat.pow_pos hA
      exact Nat.mul_pos hp hA3
    omega
  -- Step 3: Pigeonhole `∃ t0, LHS t0 < RHS t0`!
  have hex : ∃ t0 : Fin N, LHS t0 < RHS t0 := by
    apply Classical.byContradiction
    intro hno
    have hle : ∀ t : Fin N, RHS t ≤ LHS t := by
      intro t
      have hnt : ¬(LHS t < RHS t) := fun h => hno ⟨t, h⟩
      omega
    have hsum_ge := sumFinN_le hle
    omega
  rcases hex with ⟨t0, ht0⟩
  refine ⟨t0, ?_, ?_⟩
  · -- From `p |A| |B| < 4 K p |B|²`, deduce `|A| < 4 K |B|`
    have h1 : p * cardSet A * cardSet (shiftInter G A t0) <
              4 * K * p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0)) := by
      simp only [LHS, RHS] at ht0; omega
    have hB_pos : 0 < cardSet (shiftInter G A t0) := by
      by_cases h0 : cardSet (shiftInter G A t0) = 0
      · rw [h0] at h1; simp at h1
      · omega
    have hmul : (p * cardSet (shiftInter G A t0)) * cardSet A <
                (p * cardSet (shiftInter G A t0)) * (4 * K * cardSet (shiftInter G A t0)) := by
      have hL : (p * cardSet (shiftInter G A t0)) * cardSet A =
                p * cardSet A * cardSet (shiftInter G A t0) := by grind
      have hR : (p * cardSet (shiftInter G A t0)) * (4 * K * cardSet (shiftInter G A t0)) =
                4 * K * p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0)) := by grind
      rw [hL, hR]; exact h1
    exact Nat.lt_of_mul_lt_mul_left hmul
  · -- From `4 K q bad(B) < 4 K p |B|²`, deduce `q bad(B) < p |B|²`
    have h1 : 4 * K * q * badPairCount G A (shiftInter G A t0) (2 * K * q) p <
              4 * K * p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0)) := by
      simp only [LHS, RHS] at ht0; omega
    have hmul : (4 * K) * (q * badPairCount G A (shiftInter G A t0) (2 * K * q) p) <
                (4 * K) * (p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0))) := by
      have hL : (4 * K) * (q * badPairCount G A (shiftInter G A t0) (2 * K * q) p) =
                4 * K * q * badPairCount G A (shiftInter G A t0) (2 * K * q) p := by grind
      have hR : (4 * K) * (p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0))) =
                4 * K * p * (cardSet (shiftInter G A t0) * cardSet (shiftInter G A t0)) := by grind
      rw [hL, hR]; exact h1
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### 4. Theorem 2.3: Non-Abelian Schoen (2015) Sharp `K⁴`-BSG Theorem -/

/-- Pure-arithmetic cancellation helper for Schoen's `K⁴`-BSG final step. -/
private theorem schoen_k4_final_arith {Q B A A' K : Nat} (hA : 0 < A)
    (hB_size : A < 4 * K * B) (hA'_size : A < 8 * K * A')
    (hlower : Q * B * (A * A) ≤ 512 * (K * K) * A ^ 4) :
    Q ≤ 2048 * K ^ 3 * A ∧ Q ≤ 16384 * K ^ 4 * A' := by
  have hQ_B : Q * B ≤ 512 * (K * K) * (A * A) := by
    have hA4 : 512 * (K * K) * A ^ 4 = (512 * (K * K) * (A * A)) * (A * A) := by
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hA4] at hlower
    exact Nat.le_of_mul_le_mul_right hlower (Nat.mul_pos hA hA)
  have hQ_A : Q ≤ 2048 * K ^ 3 * A := by
    have h1 : Q * A ≤ Q * (4 * K * B) := Nat.mul_le_mul_left Q (Nat.le_of_lt hB_size)
    have h2 : Q * (4 * K * B) = 4 * K * (Q * B) := by grind
    have h3 := Nat.mul_le_mul_left (4 * K) hQ_B
    have h4 : 4 * K * (512 * (K * K) * (A * A)) = (2048 * K ^ 3 * A) * A := by
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have h5 : Q * A ≤ (2048 * K ^ 3 * A) * A := by omega
    exact Nat.le_of_mul_le_mul_right h5 hA
  have hQ_A' : Q ≤ 16384 * K ^ 4 * A' := by
    have h1 := Nat.mul_le_mul_left (2048 * K ^ 3) (Nat.le_of_lt hA'_size)
    have h2 : 2048 * K ^ 3 * (8 * K * A') = 16384 * K ^ 4 * A' := by
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    omega
  exact ⟨hQ_A, hQ_A'⟩

/-- Theorem 2.3 (Sharp Non-Abelian Schoen 2015 `K⁴`-BSG Theorem — Zero Mathlib!):
    For EVERY finite group `G` (abelian or non-abelian), EVERY nonempty `A ⊆ G` with
    `K · E_R(A) ≥ |A|³`, there exists a subset `A' ⊆ A` such that:
    1. `8 · K · |A'| > |A|` (i.e. `|A'| > |A| / (8 K)`),
    2. `|A' · (A')⁻¹| ≤ 2048 · K³ · |A|`, and
    3. `|A' · (A')⁻¹| ≤ 16384 · K⁴ · |A'|`! -/
theorem schoen_sharp_k4_bsg_nonabelian {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K : Nat} (hK : 0 < K) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyRightQuot G A) :
    ∃ A' : Fin N → Bool,
      (∀ x : Fin N, A' x = true → A x = true) ∧
      cardSet A < 8 * K * cardSet A' ∧
      cardSet (quotSet G A') ≤ 2048 * K ^ 3 * cardSet A ∧
      cardSet (quotSet G A') ≤ 16384 * K ^ 4 * cardSet A' := by
  -- Step 1: Invoke Shao Almost-All BSG at `(p, q) = (1, 8)` (`ε = 1/8`, threshold `16 K`)!
  rcases shao_almost_all_bsg_nonabelian G A hK (by omega : 0 < 1) (by omega : 0 < 8) hA hE with
    ⟨t0, hB_size, hB_bad⟩
  let B : Fin N → Bool := shiftInter G A t0
  have hB_sub : ∀ x : Fin N, B x = true → A x = true := by
    intro x hx; simp only [B, shiftInter, Bool.and_eq_true] at hx; exact hx.1
  have hB_pos : 0 < cardSet B := by
    by_cases h0 : cardSet B = 0
    · change cardSet A < 4 * K * cardSet B at hB_size
      rw [h0] at hB_size; omega
    · omega
  -- Define good / bad pairs relative to threshold `16 K`
  let isBad : Fin N → Fin N → Bool := fun u v =>
    decide (16 * K * repRightQuot G A (G.mul u (G.inv v)) < cardSet A)
  let badDeg : Fin N → Nat := fun u =>
    sumFinN (fun v : Fin N => if B v && isBad u v then 1 else 0)
  -- Step 2: Prune high-bad-degree vertices: `A' = {u ∈ B : 4 · badDeg(u) ≤ |B|}`
  let A' : Fin N → Bool := fun u => B u && decide (4 * badDeg u ≤ cardSet B)
  have hA'_sub_B : ∀ x : Fin N, A' x = true → B x = true := by
    intro x hx; simp only [A', Bool.and_eq_true] at hx; exact hx.1
  have hA'_sub_A : ∀ x : Fin N, A' x = true → A x = true :=
    fun x hx => hB_sub x (hA'_sub_B x hx)
  -- Step 3: Prove `2 * |A'| > |B|` (hence `8 * K * |A'| > |A|`)!
  have hA'_half_B : cardSet B < 2 * cardSet A' := by
    -- Let `D = |B| - |A'| = #{u ∈ B : 4 * badDeg u > |B|}`
    let D := sumFinN (fun u : Fin N => if B u && !(decide (4 * badDeg u ≤ cardSet B)) then 1 else 0)
    have hpart : cardSet A' + D = cardSet B := by
      have hA'_def : cardSet A' = sumFinN (fun u : Fin N => if A' u then 1 else 0) := rfl
      have hB_def : cardSet B = sumFinN (fun u : Fin N => if B u then 1 else 0) := rfl
      rw [hA'_def, hB_def]
      simp only [A', D]
      rw [← sumFinN_add]
      apply sumFinN_congr; intro u
      by_cases h1 : B u = true <;> by_cases h2 : 4 * badDeg u ≤ cardSet B <;> simp [h1, h2]
    have hD_bound : D * cardSet B ≤ 4 * badPairCount G A B (2 * K * 8) 1 := by
      -- For every `u ∈ B \ A'`, `|B| ≤ 4 * badDeg u`
      have hsum_bad : sumFinN (fun u : Fin N => if B u then badDeg u else 0) =
          badPairCount G A B (2 * K * 8) 1 := by
        unfold badPairCount; apply sumFinN_congr; intro u
        cases hBu : B u
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFinN_const, Nat.mul_zero]
        · simp only [Bool.true_and, ↓reduceIte, badDeg, isBad]
          apply sumFinN_congr; intro v
          have h1 : 2 * K * 8 = 16 * K := by omega
          have h2 : 1 * cardSet A = cardSet A := Nat.one_mul _
          rw [h1, h2]
      rw [← hsum_bad, ← sumFinN_mul_left]
      have hDL : D * cardSet B = sumFinN (fun u : Fin N =>
          if B u && !(decide (4 * badDeg u ≤ cardSet B)) then cardSet B else 0) := by
        simp only [D]
        rw [Nat.mul_comm, ← sumFinN_mul_left]
        apply sumFinN_congr; intro u
        cases B u <;> cases decide (4 * badDeg u ≤ cardSet B) <;> simp
      rw [hDL]
      apply sumFinN_le; intro u
      cases hBu : B u
      · simp
      · by_cases hdeg : 4 * badDeg u ≤ cardSet B
        · simp [hdeg]
        · simp only [hdeg, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
          omega
    -- Combine: `2 * (D * |B|) ≤ 8 * bad(B) < |B|²` ⇒ `2 * D < |B|` ⇒ `|B| < 2 * |A'|`!
    have hbad_strict : 8 * badPairCount G A B (2 * K * 8) 1 < cardSet B * cardSet B := by
      have h1 : 1 * (cardSet B * cardSet B) = cardSet B * cardSet B := Nat.one_mul _
      change 8 * badPairCount G A B (2 * K * 8) 1 < 1 * (cardSet B * cardSet B) at hB_bad
      omega
    have h2D_lt : 2 * D * cardSet B < cardSet B * cardSet B := by
      have : 2 * D * cardSet B = 2 * (D * cardSet B) := by grind
      omega
    have h2D_lt' : cardSet B * (2 * D) < cardSet B * cardSet B := by
      have hL : cardSet B * (2 * D) = 2 * D * cardSet B := by grind
      rw [hL]; exact h2D_lt
    have h2D : 2 * D < cardSet B := Nat.lt_of_mul_lt_mul_left h2D_lt'
    omega
  have hA'_size : cardSet A < 8 * K * cardSet A' := by
    change cardSet A < 4 * K * cardSet B at hB_size
    have hmul : 4 * K * cardSet B < 4 * K * (2 * cardSet A') :=
      Nat.mul_lt_mul_of_pos_left hA'_half_B (by omega)
    have h8 : 4 * K * (2 * cardSet A') = 8 * K * cardSet A' := by grind
    omega
  -- Step 4: Every pair `(u, v) ∈ A' × A'` has `2 · bridges(u, v) ≥ |B|`!
  let bridges : Fin N → Fin N → Nat := fun u v =>
    sumFinN (fun w : Fin N => if B w && !(isBad u w) && !(isBad v w) then 1 else 0)
  have hbridges_lb : ∀ u v : Fin N, A' u = true → A' v = true →
      cardSet B ≤ 2 * bridges u v := by
    intro u v hu hv
    simp only [A', Bool.and_eq_true, decide_eq_true_eq] at hu hv
    have hcov : cardSet B ≤ bridges u v + badDeg u + badDeg v := by
      unfold cardSet; simp only [bridges, badDeg]
      rw [← sumFinN_add, ← sumFinN_add]
      apply sumFinN_le; intro w
      cases B w <;> cases isBad u w <;> cases isBad v w <;> simp
    omega
  -- Step 5: Pick one canonical witness `(u_g, v_g) ∈ A' × A'` for every `g ∈ A' (A')⁻¹`!
  have hex_wit : ∀ g : Fin N, quotSet G A' g = true →
      ∃ u v : Fin N, A' u = true ∧ A' v = true ∧ G.mul u (G.inv v) = g := by
    intro g hg
    simp only [quotSet, decide_eq_true_eq] at hg
    unfold repRightQuot at hg
    apply Classical.byContradiction; intro hno
    have hz : ∀ a1 a2 : Fin N, (if A' a1 && A' a2 && (G.mul a1 (G.inv a2) == g) then 1 else 0) = 0 := by
      intro a1 a2
      by_cases h : (A' a1 && A' a2 && (G.mul a1 (G.inv a2) == g)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact absurd ⟨a1, a2, h.1.1, h.1.2, h.2⟩ hno
      · simp [h]
    rw [sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => hz a1 a2))] at hg
    simp [sumFinN_const] at hg
  let witPair : Fin N → Fin N × Fin N := fun g =>
    if h : quotSet G A' g = true then
      let u := Classical.choose (hex_wit g h)
      let v := Classical.choose (Classical.choose_spec (hex_wit g h))
      (u, v)
    else (G.one, G.one)
  have hwit_spec : ∀ g : Fin N, quotSet G A' g = true →
      A' (witPair g).1 = true ∧ A' (witPair g).2 = true ∧
      G.mul (witPair g).1 (G.inv (witPair g).2) = g := by
    intro g hg
    simp only [witPair, hg, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_wit g hg))
  -- Step 6: Non-abelian injection double-counting bound!
  -- `∑_{g ∈ A'(A')⁻¹} ∑_{w good bridge for (u_g, v_g)} r(u_g w⁻¹) r(v_g w⁻¹) ≤ |A|⁴`!
  have hdouble_count :
      sumFinN (fun g : Fin N =>
        if quotSet G A' g then
          let u := (witPair g).1
          let v := (witPair g).2
          sumFinN (fun w : Fin N =>
            if B w && !(isBad u w) && !(isBad v w) then
              repRightQuot G A (G.mul u (G.inv w)) * repRightQuot G A (G.mul v (G.inv w))
            else 0)
        else 0) ≤ cardSet A ^ 4 := by
    -- Expand `r(u_g w⁻¹) * r(v_g w⁻¹)` into `(a1, a2, a3, a4) ∈ A⁴`, then swap `(g, w)` INSIDE `(a1, a2, a3, a4)`!
    let P : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Bool := fun g w a1 a2 a3 a4 =>
      quotSet G A' g && B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w) &&
      A a1 && A a2 && A a3 && A a4 &&
      (G.mul a1 (G.inv a2) == G.mul (witPair g).1 (G.inv w)) &&
      (G.mul a3 (G.inv a4) == G.mul (witPair g).2 (G.inv w))
    have hexp_gw : ∀ g : Fin N,
        (if quotSet G A' g then
          sumFinN (fun w : Fin N =>
            if B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w) then
              repRightQuot G A (G.mul (witPair g).1 (G.inv w)) *
              repRightQuot G A (G.mul (witPair g).2 (G.inv w))
            else 0)
         else 0) =
        sumFinN (fun w : Fin N =>
          sumFinN (fun a1 => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
            if P g w a1 a2 a3 a4 then 1 else 0))))) := by
      intro g
      by_cases hg : quotSet G A' g = true
      · simp only [hg, ↓reduceIte]
        apply sumFinN_congr; intro w
        by_cases hbw : (B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w)) = true
        · simp only [hbw, ↓reduceIte]
          unfold repRightQuot
          rw [Nat.mul_comm, ← sumFinN_mul_left]
          apply sumFinN_congr; intro a1
          rw [← sumFinN_mul_left]
          apply sumFinN_congr; intro a2
          rw [Nat.mul_comm, ← sumFinN_mul_left]
          apply sumFinN_congr; intro a3
          rw [← sumFinN_mul_left]
          apply sumFinN_congr; intro a4
          simp only [P, hg, Bool.true_and]
          simp only [Bool.and_eq_true] at hbw
          simp only [hbw.1.1, hbw.1.2, hbw.2, Bool.true_and]
          cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;>
            cases (G.mul a1 (G.inv a2) == G.mul (witPair g).1 (G.inv w)) <;>
            cases (G.mul a3 (G.inv a4) == G.mul (witPair g).2 (G.inv w)) <;> rfl
        · have hf : (B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w)) = false := by
            cases h : (B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w)) <;> simp_all
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ a1 a2 a3 a4, (if P g w a1 a2 a3 a4 then 1 else 0) = 0 := by
            intro a1 a2 a3 a4
            simp only [P, hg, Bool.true_and]
            have h3 : (B w && !(isBad (witPair g).1 w) && !(isBad (witPair g).2 w)) = false := hf
            cases hB : B w <;> cases hb1 : isBad (witPair g).1 w <;> cases hb2 : isBad (witPair g).2 w <;> simp_all
          rw [sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => sumFinN_congr (fun a3 => sumFinN_congr (fun a4 => hz a1 a2 a3 a4))))]
          simp [sumFinN_const]
      · have hf : quotSet G A' g = false := by cases h : quotSet G A' g <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ w a1 a2 a3 a4, (if P g w a1 a2 a3 a4 then 1 else 0) = 0 := by
          intro w a1 a2 a3 a4; simp only [P, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFinN_congr (fun w => sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => sumFinN_congr (fun a3 => sumFinN_congr (fun a4 => hz w a1 a2 a3 a4)))))]
        simp [sumFinN_const]
    rw [sumFinN_congr hexp_gw]
    -- Move `w` and `g` inside `(a1, a2, a3, a4)`!
    have hmove_w : ∀ g : Fin N,
        sumFinN (fun w => sumFinN (fun a1 => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
          if P g w a1 a2 a3 a4 then 1 else 0))))) =
        sumFinN (fun a1 => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
          sumFinN (fun w => if P g w a1 a2 a3 a4 then 1 else 0))))) := by
      intro g
      rw [sumFinN_swap]; apply sumFinN_congr; intro a1
      rw [sumFinN_swap]; apply sumFinN_congr; intro a2
      rw [sumFinN_swap]; apply sumFinN_congr; intro a3
      rw [sumFinN_swap]
    rw [sumFinN_congr hmove_w]
    -- Move `g` inside `a1, a2, a3, a4`!
    rw [sumFinN_swap]
    have hmove_g : ∀ a1 : Fin N,
        sumFinN (fun g => sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
          sumFinN (fun w => if P g w a1 a2 a3 a4 then 1 else 0))))) =
        sumFinN (fun a2 => sumFinN (fun a3 => sumFinN (fun a4 =>
          sumFinN (fun g => sumFinN (fun w => if P g w a1 a2 a3 a4 then 1 else 0))))) := by
      intro a1
      rw [sumFinN_swap]; apply sumFinN_congr; intro a2
      rw [sumFinN_swap]; apply sumFinN_congr; intro a3
      rw [sumFinN_swap]
    rw [sumFinN_congr hmove_g]
    -- For every `(a1, a2, a3, a4)`, at most ONE `(g, w)` satisfies `P g w a1 a2 a3 a4 = true`!
    -- Namely: `g₀ = a1 a2⁻¹ a4 a3⁻¹` and `w₀ = a2 a1⁻¹ (witPair g₀).1`!
    have hinj : ∀ a1 a2 a3 a4 : Fin N,
        sumFinN (fun g => sumFinN (fun w => if P g w a1 a2 a3 a4 then 1 else 0)) ≤
        (if A a1 && A a2 && A a3 && A a4 then 1 else 0) := by
      intro a1 a2 a3 a4
      by_cases hA4 : (A a1 && A a2 && A a3 && A a4) = true
      · simp only [hA4, ↓reduceIte]
        let g0 : Fin N := G.mul (G.mul a1 (G.inv a2)) (G.mul a4 (G.inv a3))
        let w0 : Fin N := G.mul (G.mul a2 (G.inv a1)) (witPair g0).1
        have hle_single : ∀ g w : Fin N,
            (if P g w a1 a2 a3 a4 then 1 else 0) ≤
            (if g = g0 ∧ w = w0 then 1 else 0) := by
          intro g w
          by_cases hP : P g w a1 a2 a3 a4 = true
          · simp only [hP, ↓reduceIte]
            simp only [P, Bool.and_eq_true, beq_iff_eq] at hP
            rcases hP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg_in, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, heq1⟩, heq2⟩
            have hwit := hwit_spec g hg_in
            -- Deduce `g = g0`!
            have hg_eq : g = g0 := by
              have hinv2 : G.inv (G.mul a3 (G.inv a4)) = G.mul a4 (G.inv a3) := by
                rw [inv_mul_rev, inv_inv]
              have hinv_vw : G.inv (G.mul (witPair g).2 (G.inv w)) = G.mul w (G.inv (witPair g).2) := by
                rw [inv_mul_rev, inv_inv]
              calc g = G.mul (witPair g).1 (G.inv (witPair g).2) := hwit.2.2.symm
                _ = G.mul (G.mul (witPair g).1 (G.inv w)) (G.mul w (G.inv (witPair g).2)) := by
                    rw [G.mul_assoc, ← G.mul_assoc (G.inv w) w, G.inv_mul, G.one_mul]
                _ = G.mul (G.mul (witPair g).1 (G.inv w)) (G.inv (G.mul (witPair g).2 (G.inv w))) := by
                    rw [hinv_vw]
                _ = G.mul (G.mul a1 (G.inv a2)) (G.inv (G.mul a3 (G.inv a4))) := by
                    rw [heq1, heq2]
                _ = g0 := by rw [hinv2]
            -- Deduce `w = w0`!
            have hw_eq : w = w0 := by
              subst hg_eq
              -- From `a1 a2⁻¹ = u w⁻¹`, take inverse: `a2 a1⁻¹ = w u⁻¹`, multiply right by `u`: `w = a2 a1⁻¹ u`!
              have hinv1 := congrArg G.inv heq1
              rw [inv_mul_rev, inv_inv, inv_mul_rev, inv_inv] at hinv1
              have hmul_u := congrArg (fun x => G.mul x (witPair g0).1) hinv1
              rw [G.mul_assoc w (G.inv (witPair g0).1) (witPair g0).1, G.inv_mul, G.mul_one] at hmul_u
              exact hmul_u.symm
            simp only [hg_eq, hw_eq, and_self, ↓reduceIte, Nat.le_refl]
          · simp only [hP, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
        have hsum := sumFinN_le (fun g => sumFinN_le (fun w => hle_single g w))
        have hcoll : sumFinN (fun g : Fin N => sumFinN (fun w : Fin N => if g = g0 ∧ w = w0 then 1 else 0)) = 1 := by
          have h1 : ∀ g : Fin N,
              sumFinN (fun w : Fin N => if g = g0 ∧ w = w0 then 1 else 0) = (if g = g0 then 1 else 0) := by
            intro g
            by_cases hg : g = g0
            · simp only [hg, true_and, ↓reduceIte]; exact sumFinN_single w0 1
            · simp only [hg, false_and, ↓reduceIte, sumFinN_const, Nat.mul_zero]
          rw [sumFinN_congr h1, sumFinN_single g0 1]
        omega
      · have hf : (A a1 && A a2 && A a3 && A a4) = false := by
          cases h : (A a1 && A a2 && A a3 && A a4) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ g w : Fin N, (if P g w a1 a2 a3 a4 then 1 else 0) = 0 := by
          intro g w
          have hPf : P g w a1 a2 a3 a4 = false := by
            simp only [P]
            cases h1 : A a1 <;> cases h2 : A a2 <;> cases h3 : A a3 <;> cases h4 : A a4 <;> simp_all
          simp only [hPf, Bool.false_eq_true, ↓reduceIte]
        rw [sumFinN_congr (fun g => sumFinN_congr (fun w => hz g w))]
        simp [sumFinN_const]
    have hsum4 := sumFinN_le (fun a1 => sumFinN_le (fun a2 => sumFinN_le (fun a3 => sumFinN_le (fun a4 => hinj a1 a2 a3 a4))))
    -- Evaluate `∑_{a1, a2, a3, a4} [A a1 ∧ A a2 ∧ A a3 ∧ A a4] = |A|⁴`
    have hcard4 :
        sumFinN (fun a1 : Fin N => sumFinN (fun a2 : Fin N => sumFinN (fun a3 : Fin N => sumFinN (fun a4 : Fin N =>
          if A a1 && A a2 && A a3 && A a4 then 1 else 0)))) = cardSet A ^ 4 := by
      have hprod : ∀ a1 a2 a3 a4 : Fin N,
          (if A a1 && A a2 && A a3 && A a4 then 1 else 0) =
          (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * ((if A a3 then 1 else 0) * (if A a4 then 1 else 0))) := by
        intro a1 a2 a3 a4; cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;> rfl
      rw [sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => sumFinN_congr (fun a3 => sumFinN_congr (fun a4 => hprod a1 a2 a3 a4))))]
      have hstep : ∀ (c : Nat), sumFinN (fun x : Fin N => c * (if A x then 1 else 0)) = c * cardSet A :=
        fun c => sumFinN_mul_left c (fun x => if A x then 1 else 0)
      have h3 : ∀ a1 a2 a3 : Fin N,
          sumFinN (fun a4 : Fin N => (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * ((if A a3 then 1 else 0) * (if A a4 then 1 else 0)))) =
          (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * ((if A a3 then 1 else 0) * cardSet A)) := by
        intro a1 a2 a3
        rw [sumFinN_mul_left, sumFinN_mul_left, sumFinN_mul_left]; rfl
      rw [sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => sumFinN_congr (fun a3 => h3 a1 a2 a3)))]
      have h2 : ∀ a1 a2 : Fin N,
          sumFinN (fun a3 : Fin N => (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * ((if A a3 then 1 else 0) * cardSet A))) =
          (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * (cardSet A * cardSet A)) := by
        intro a1 a2
        rw [sumFinN_mul_left, sumFinN_mul_left]
        congr 2
        rw [sumFinN_congr (fun a3 => Nat.mul_comm _ _), sumFinN_mul_left]; rfl
      rw [sumFinN_congr (fun a1 => sumFinN_congr (fun a2 => h2 a1 a2))]
      have h1 : ∀ a1 : Fin N,
          sumFinN (fun a2 : Fin N => (if A a1 then 1 else 0) * ((if A a2 then 1 else 0) * (cardSet A * cardSet A))) =
          (if A a1 then 1 else 0) * (cardSet A * (cardSet A * cardSet A)) := by
        intro a1
        rw [sumFinN_mul_left]
        congr 1
        rw [sumFinN_congr (fun a2 => Nat.mul_comm _ _), sumFinN_mul_left]
        change cardSet A * cardSet A * cardSet A = cardSet A * (cardSet A * cardSet A)
        grind
      rw [sumFinN_congr h1, sumFinN_congr (fun a1 => Nat.mul_comm _ _), sumFinN_mul_left]
      change cardSet A * (cardSet A * cardSet A) * cardSet A = cardSet A ^ 4
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    omega
  -- Step 7: Lower-bound the double sum by `|A' (A')⁻¹| · |B| · |A|² / (512 K²)`!
  have hlower : cardSet (quotSet G A') * cardSet B * (cardSet A * cardSet A) ≤
      512 * (K * K) * cardSet A ^ 4 := by
    have hmul := Nat.mul_le_mul_left (512 * (K * K)) hdouble_count
    apply Nat.le_trans _ hmul
    rw [← sumFinN_mul_left]
    have hLHS_eq : cardSet (quotSet G A') * cardSet B * (cardSet A * cardSet A) =
        sumFinN (fun g : Fin N => if quotSet G A' g then cardSet B * (cardSet A * cardSet A) else 0) := by
      have hQdef : cardSet (quotSet G A') = sumFinN (fun g : Fin N => if quotSet G A' g then 1 else 0) := rfl
      have hc : ∀ g : Fin N,
          (if quotSet G A' g then cardSet B * (cardSet A * cardSet A) else 0) =
          (cardSet B * (cardSet A * cardSet A)) * (if quotSet G A' g then 1 else 0) := by
        intro g; cases quotSet G A' g <;> simp
      rw [sumFinN_congr hc, sumFinN_mul_left, ← hQdef]
      grind
    rw [hLHS_eq]
    apply sumFinN_le; intro g
    by_cases hg : quotSet G A' g = true
    · simp only [hg, ↓reduceIte]
      have hwit := hwit_spec g hg
      let u := (witPair g).1
      let v := (witPair g).2
      -- For every good bridge `w`, `512 K² · r(u w⁻¹) r(v w⁻¹) ≥ 2 |A|²`!
      have hgood_pt : ∀ w : Fin N,
          (if B w && !(isBad u w) && !(isBad v w) then 2 * (cardSet A * cardSet A) else 0) ≤
          512 * (K * K) * (if B w && !(isBad u w) && !(isBad v w) then
            repRightQuot G A (G.mul u (G.inv w)) * repRightQuot G A (G.mul v (G.inv w)) else 0) := by
        intro w
        by_cases hbw : (B w && !(isBad u w) && !(isBad v w)) = true
        · simp only [hbw, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true', isBad, decide_eq_false_iff_not] at hbw
          have hru : cardSet A ≤ 16 * K * repRightQuot G A (G.mul u (G.inv w)) := by omega
          have hrv : cardSet A ≤ 16 * K * repRightQuot G A (G.mul v (G.inv w)) := by omega
          have hprod := Nat.mul_le_mul hru hrv
          have h2 := Nat.mul_le_mul_left 2 hprod
          have h512 : 2 * (16 * K * repRightQuot G A (G.mul u (G.inv w)) *
                           (16 * K * repRightQuot G A (G.mul v (G.inv w)))) =
                      512 * (K * K) * (repRightQuot G A (G.mul u (G.inv w)) *
                           repRightQuot G A (G.mul v (G.inv w))) := by grind
          omega
        · simp only [hbw, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.le_refl]
      have hsum_w := sumFinN_le hgood_pt
      rw [sumFinN_mul_left] at hsum_w
      have hbridge_sum :
          sumFinN (fun w : Fin N => if B w && !(isBad u w) && !(isBad v w) then 2 * (cardSet A * cardSet A) else 0) =
          (2 * bridges u v) * (cardSet A * cardSet A) := by
        have hc : ∀ w : Fin N,
            (if B w && !(isBad u w) && !(isBad v w) then 2 * (cardSet A * cardSet A) else 0) =
            (2 * (cardSet A * cardSet A)) * (if B w && !(isBad u w) && !(isBad v w) then 1 else 0) := by
          intro w; cases (B w && !(isBad u w) && !(isBad v w)) <;> simp
        rw [sumFinN_congr hc, sumFinN_mul_left]
        change 2 * (cardSet A * cardSet A) * bridges u v = (2 * bridges u v) * (cardSet A * cardSet A)
        grind
      rw [hbridge_sum] at hsum_w
      have hbr := hbridges_lb u v hwit.1 hwit.2.1
      have hbr_mul := Nat.mul_le_mul_right (cardSet A * cardSet A) hbr
      exact Nat.le_trans hbr_mul hsum_w
    · simp [hg]
  -- Step 8: Cancel `|A|²`, use `4 K |B| > |A|` and `8 K |A'| > |A|` via external arithmetic lemma!
  have hfinal := schoen_k4_final_arith hA hB_size hA'_size hlower
  exact ⟨A', hA'_sub_A, hA'_size, hfinal.1, hfinal.2⟩

/-- Corollary 2.3b: Sharp Non-Abelian Schoen `K⁴`-BSG under STANDARD multiplicative energy
    `K · E_×(A) ≥ |A|³` (`a₁ a₂ = a₃ a₄`) — follows immediately from `E_×(A) ≤ E_R(A)`! -/
theorem schoen_sharp_k4_bsg_of_prod_energy {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    {K : Nat} (hK : 0 < K) (hA : 0 < cardSet A)
    (hE : cardSet A ^ 3 ≤ K * mulEnergyProd G A) :
    ∃ A' : Fin N → Bool,
      (∀ x : Fin N, A' x = true → A x = true) ∧
      cardSet A < 8 * K * cardSet A' ∧
      cardSet (quotSet G A') ≤ 2048 * K ^ 3 * cardSet A ∧
      cardSet (quotSet G A') ≤ 16384 * K ^ 4 * cardSet A' := by
  have hdom := Nat.mul_le_mul_left K (mulEnergy_prod_le_quot G A)
  exact schoen_sharp_k4_bsg_nonabelian G A hK hA (Nat.le_trans hE hdom)

/-! ### 5. Non-Abelian Non-Vacuity Witness: The Symmetric Group `S₃` (`FinGroup 6`) -/

/-- Multiplication table of the non-abelian symmetric group `S₃` on `Fin 6`:
    `0 = id, 1 = (123), 2 = (132), 3 = (12), 4 = (23), 5 = (13)`. -/
def mulS3 (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | 1, 0 => ⟨1, by omega⟩ | 1, 1 => ⟨2, by omega⟩ | 1, 2 => ⟨0, by omega⟩
  | 1, 3 => ⟨5, by omega⟩ | 1, 4 => ⟨3, by omega⟩ | 1, 5 => ⟨4, by omega⟩
  | 2, 0 => ⟨2, by omega⟩ | 2, 1 => ⟨0, by omega⟩ | 2, 2 => ⟨1, by omega⟩
  | 2, 3 => ⟨4, by omega⟩ | 2, 4 => ⟨5, by omega⟩ | 2, 5 => ⟨3, by omega⟩
  | 3, 0 => ⟨3, by omega⟩ | 3, 1 => ⟨4, by omega⟩ | 3, 2 => ⟨5, by omega⟩
  | 3, 3 => ⟨0, by omega⟩ | 3, 4 => ⟨1, by omega⟩ | 3, 5 => ⟨2, by omega⟩
  | 4, 0 => ⟨4, by omega⟩ | 4, 1 => ⟨5, by omega⟩ | 4, 2 => ⟨3, by omega⟩
  | 4, 3 => ⟨2, by omega⟩ | 4, 4 => ⟨0, by omega⟩ | 4, 5 => ⟨1, by omega⟩
  | 5, 0 => ⟨5, by omega⟩ | 5, 1 => ⟨3, by omega⟩ | 5, 2 => ⟨4, by omega⟩
  | 5, 3 => ⟨1, by omega⟩ | 5, 4 => ⟨2, by omega⟩ | 5, 5 => ⟨0, by omega⟩
  | _, _ => ⟨0, by omega⟩

def invS3 (a : Fin 6) : Fin 6 :=
  match a.val with
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => a

def groupS3 : FinGroup 6 where
  pos := by omega
  mul := mulS3
  one := ⟨0, by omega⟩
  inv := invS3
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_inv := by decide
  inv_mul := by decide

/-- Proof that `groupS3` is genuinely non-abelian: `1 · 3 = 5 ≠ 4 = 3 · 1`! -/
theorem groupS3_nonabelian :
    groupS3.mul ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ groupS3.mul ⟨3, by omega⟩ ⟨1, by omega⟩ := by
  decide

/-- Concrete instantiation of `schoen_sharp_k4_bsg_nonabelian` on `S₃` for `A = {id, (123), (12), (23)}`
    (`|A| = 4`, `E_R(A) = 48`, `E_×(A) = 44`, strict separation `E_×(A) < E_R(A)`!). -/
def witnessSetS3 : Fin 6 → Bool := fun x => x.val == 0 || x.val == 1 || x.val == 3 || x.val == 4

theorem witnessSetS3_card_and_energy :
    cardSet witnessSetS3 = 4 ∧
    mulEnergyRightQuot groupS3 witnessSetS3 = 48 ∧
    mulEnergyProd groupS3 witnessSetS3 = 44 ∧
    mulEnergyProd groupS3 witnessSetS3 < mulEnergyRightQuot groupS3 witnessSetS3 := by
  decide

end NormVarieties.NonAbelianSchoenBSG