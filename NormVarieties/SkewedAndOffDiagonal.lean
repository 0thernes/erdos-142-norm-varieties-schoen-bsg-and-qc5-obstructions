/-
  NormVarieties/SkewedAndOffDiagonal.lean

  Pillar 4 of 0TH-2026-092:
  Skewed Complexity-2 Patterns {0, 1, 2, 4} (Blindspot B18) & Off-Diagonal / Asymmetric
  4-AP Obstructions and Generalized von Neumann U³-Control (Blindspot B04) — Zero Mathlib.

  Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, WA, USA

  Headline Theorems (0 sorry, 0 admit, 0 native_decide, 0 floats):
  1. `skewed_0124_unique_collapse_prime5`: Across ALL primes p ≥ 5 and ALL 24 permutations,
     {0, 1, 2, 4} is affinely equivalent to a 4-AP modulo p IF AND ONLY IF p = 5.
  2. Pure-kernel exact strict separations (ZERO `native_decide`, verified branch-and-bound):
     - `r_skew_z11_eq_4` and `r_4ap_z11_eq_6`  ⇒  4 = r_{0,1,2,4}(ℤ/11ℤ) < 6 = r₄(ℤ/11ℤ)
     - `r_skew_z17_eq_7` and `r_4ap_z17_eq_8`  ⇒  7 = r_{0,1,2,4}(ℤ/17ℤ) < 8 = r₄(ℤ/17ℤ)
     - Composite 1D cyclic extremals: r₄(ℤ/8)=5, r₅(ℤ/8)=6, r₄(ℤ/9)=6, r₄(ℤ/10)=6, r₅(ℤ/10)=8,
       r₄(ℤ/12)=7, r₅(ℤ/12)=8.
  3. `skewed_4term_gvn_all_patterns` & `skewed_0124_gvn_coprime6`:
     Universal off-diagonal Generalized von Neumann U³-control for ANY 4-term linear pattern
     {0, a, b, c} over ℤ/Nℤ (with c, c - a, c - b coprime to N, e.g. {0,1,2,4} whenever gcd(N,6)=1):
       (Λ_{0,a,b,c}(f₀, f₁, f₂, f₃))⁸ ≤ M²⁴ · N¹² · U³(f₃).
  4. `offdiag_z6n_half_density_zero_4ap` & `offdiag_fpn_const_density_zero_4ap`:
     Constant-density off-diagonal 4-AP-avoiding quadruples (A₀, A₁, A₂, A₃) on (ℤ/6ℤ)^n
     (all four density exactly 1/2!) and on F_p^n (all four density ≥ ⌊p/6⌋/p for all p ≥ 6, n ≥ 1!).
-/

import NormVarieties.FpCore
import NormVarieties.NormFormVarieties

namespace NormVarieties.SkewedAndOffDiagonal

open NormVarieties.FpCore
open NormVarieties.NormFormVarieties

/-! ### 1. Theorem 4.1: Unique Prime Collapse of `{0, 1, 2, 4}` at `p = 5` -/

/-- Four integers form a 4-AP modulo `p` iff their two second differences are divisible by `p`. -/
def isAP4Mod (p a b c d : Nat) : Prop :=
  (p : Int) ∣ ((a : Int) + c - 2 * b) ∧ (p : Int) ∣ ((b : Int) + d - 2 * c)

def inSet0124 (x : Nat) : Prop := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4

private theorem prime_ge5_not_dvd_small {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (n : Int)
    (hsmall : n.natAbs = 1 ∨ n.natAbs = 2 ∨ n.natAbs = 3 ∨ n.natAbs = 4 ∨ n.natAbs = 6) :
    ¬((p : Int) ∣ n) := by
  intro hd
  have habs : p ∣ n.natAbs := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h1
  rcases hsmall with h | h | h | h | h
  · rw [h] at habs; have := Nat.le_of_dvd (by omega) habs; omega
  · rw [h] at habs; have := Nat.le_of_dvd (by omega) habs; omega
  · rw [h] at habs; have := Nat.le_of_dvd (by omega) habs; omega
  · rw [h] at habs; have := Nat.le_of_dvd (by omega) habs; omega
  · rw [h] at habs
    have h6 : (6 : Nat) = 2 * 3 := rfl
    rw [h6] at habs
    rcases prime_dvd_mul hp habs with h2 | h3
    · have := Nat.le_of_dvd (by omega) h2; omega
    · have := Nat.le_of_dvd (by omega) h3; omega

private theorem prime_ge5_eq_5_of_dvd_5 {p : Nat} (hp5 : 5 ≤ p) {n : Int}
    (hn : n.natAbs = 5) (hd : (p : Int) ∣ n) : p = 5 := by
  have habs : p ∣ 5 := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    rw [hn] at h1
    simpa [Int.natAbs_mul] using h1
  have hle := Nat.le_of_dvd (by omega) habs
  omega

/-- Theorem 4.1 (Unique Prime Collapse of `{0, 1, 2, 4}`):
    Among ALL primes `p ≥ 5` and ALL 24 permutations of `{0, 1, 2, 4}`, `{0, 1, 2, 4}` is
    affinely equivalent to a 4-AP modulo `p` IF AND ONLY IF `p = 5`! -/
theorem skewed_0124_unique_collapse_prime5 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    (∃ a b c d : Nat,
      inSet0124 a ∧ inSet0124 b ∧ inSet0124 c ∧ inSet0124 d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      isAP4Mod p a b c d) ↔ p = 5 := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hd1, hd2⟩
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hab
    all_goals try exact absurd rfl hac
    all_goals try exact absurd rfl had
    all_goals try exact absurd rfl hbc
    all_goals try exact absurd rfl hbd
    all_goals try exact absurd rfl hcd
    -- Remaining 24 genuine permutations: 4 collapse at p = 5, 20 are killed by `prime_ge5_not_dvd_small`!
    all_goals first
      | exact prime_ge5_eq_5_of_dvd_5 hp5 (by decide) hd1
      | exact prime_ge5_eq_5_of_dvd_5 hp5 (by decide) hd2
      | exact absurd hd1 (prime_ge5_not_dvd_small hp hp5 _ (by decide))
      | exact absurd hd2 (prime_ge5_not_dvd_small hp hp5 _ (by decide))
  · rintro rfl
    refine ⟨4, 0, 1, 2, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl,
            Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
            by omega, by omega, by omega, by omega, by omega, by omega,
            ⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-! ### 2. Theorem 4.2: Pure-Kernel Verified Branch-and-Bound & Exact Extremal Separations -/

/-- A subset `S : Fin N → Bool` is proper `pat`-free in `ℤ/Nℤ` iff no `x, d ∈ ℤ/Nℤ` with `d ≠ 0`
    produces pairwise distinct residues `(x + s·d) % N` (`s ∈ pat`) all belonging to `S`. -/
def properPatFree (N : Nat) (hN : 0 < N) (pat : List Nat) (S : Fin N → Bool) : Prop :=
  ∀ (x d : Fin N), d.val ≠ 0 →
    (∀ s1 ∈ pat, ∀ s2 ∈ pat, s1 ≠ s2 → (x.val + s1 * d.val) % N ≠ (x.val + s2 * d.val) % N) →
    ∃ s ∈ pat, S ⟨(x.val + s * d.val) % N, Nat.mod_lt _ hN⟩ = false

/-- Cardinality of a boolean subset of `Fin N`. -/
def subsetCard {N : Nat} (S : Fin N → Bool) : Nat :=
  sumFinN (fun x : Fin N => if S x then 1 else 0)

/-- Constructive finite list of all proper `pat`-subsets in `ℤ/Nℤ` (`d ∈ 1..N-1, x ∈ 0..N-1`). -/
def listAllDistinct : List Nat → Bool
  | [] => true
  | a :: t => !(t.any (fun b => b == a)) && listAllDistinct t

def listMax : List Nat → Nat
  | [] => 0
  | a :: t => Nat.max a (listMax t)

def dedupLists : List (List Nat) → List (List Nat)
  | [] => []
  | a :: t => let r := dedupLists t; if r.any (fun b => b == a) then r else a :: r

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x ≤ a then x :: a :: t else a :: insertNat x t

def sortNat : List Nat → List Nat
  | [] => []
  | a :: t => insertNat a (sortNat t)

/-- Tail-recursive list deduplication (zero recursion-depth blowup in kernel `decide`). -/
def dedupAux (acc : List (List Nat × Nat × Nat)) : List (List Nat × Nat × Nat) → List (List Nat × Nat × Nat)
  | [] => acc
  | a :: t => if acc.any (fun b => b.1 == a.1) then dedupAux acc t else dedupAux (a :: acc) t

/-- Precompute, for each `pos ∈ 0..N-1`, the deduplicated list of `(req, x, d)` entries whose
    pattern `(x + s*d) % N` has maximum element `pos`, storing `(x, d)` directly so `tableSoundCheck`
    verifies every entry in `O(1)` time without any quadratic search! -/
def buildForbTable (N : Nat) (pat : List Nat) : List (List (List Nat × Nat × Nat)) :=
  (List.range N).map (fun pos =>
    let raw : List (List Nat × Nat × Nat) :=
      (List.range N).flatMap (fun x =>
        (List.range N).flatMap (fun d =>
          if d == 0 then []
          else
            let pts := pat.map (fun s => (x + s * d) % N)
            if listAllDistinct pts && listMax pts == pos then
              [(sortNat (pts.filter (fun v => v != pos)), x, d)]
            else []))
    dedupAux [] raw)

/-- Pure-kernel recursive branch-and-bound checker (recursing on `rem = N - pos`).
    Returns `true` if there is a valid extension picking `need` more elements from `[N - rem, N)`,
    respecting forced elements `fixPts` and forbidden table `tbl`. -/
def hasFreeExt (N : Nat) (tbl : List (List (List Nat × Nat × Nat))) (fixPts : List Nat) :
    Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | rem + 1, need + 1, chosen =>
    if rem + 1 < need + 1 then false
    else
      let pos := N - (rem + 1)
      let reqs := tbl.getD pos []
      let canPick := !(reqs.any (fun e => e.1.all (fun r => chosen.any (fun c => c == r))))
      if fixPts.any (fun p => p == pos) then
        if canPick then hasFreeExt N tbl fixPts rem need (pos :: chosen) else false
      else
        (if canPick then hasFreeExt N tbl fixPts rem need (pos :: chosen) else false) ||
        hasFreeExt N tbl fixPts rem (need + 1) chosen

/-- Exact helper: count of elements `x ≥ start` in `S : Fin N → Bool`. -/
def countFrom {N : Nat} (S : Fin N → Bool) (start : Nat) : Nat :=
  sumFinN (fun x : Fin N => if start ≤ x.val && S x then 1 else 0)

theorem countFrom_zero {N : Nat} (S : Fin N → Bool) :
    countFrom S 0 = subsetCard S := by
  unfold countFrom subsetCard
  apply sumFinN_congr; intro x
  simp

theorem countFrom_step {N : Nat} (S : Fin N → Bool) (pos : Nat) (hpos : pos < N) :
    countFrom S pos = (if S ⟨pos, hpos⟩ then 1 else 0) + countFrom S (pos + 1) := by
  unfold countFrom
  have hsplit : ∀ x : Fin N,
      (if pos ≤ x.val && S x then 1 else 0) =
      (if x = ⟨pos, hpos⟩ then (if S ⟨pos, hpos⟩ then 1 else 0) else 0) +
      (if pos + 1 ≤ x.val && S x then 1 else 0) := by
    intro x
    by_cases hx : x = ⟨pos, hpos⟩
    · subst hx
      have h1 : decide (pos + 1 ≤ pos) = false := decide_eq_false (by omega)
      simp [h1]
    · have hne : x.val ≠ pos := fun h => hx (Fin.ext h)
      by_cases hge : pos ≤ x.val
      · have hge1 : pos + 1 ≤ x.val := by omega
        simp [hx, hge, hge1]
      · have hge1 : ¬(pos + 1 ≤ x.val) := by omega
        simp [hx, hge, hge1]
  rw [sumFinN_congr hsplit, sumFinN_add, sumFinN_single ⟨pos, hpos⟩]

/-- `O(1)` verification helper: checks `(req, x, d)` directly without searching over `(x, d)`! -/
def isValidForbEntry (N : Nat) (pat : List Nat) (pos : Nat) (e : List Nat × Nat × Nat) : Bool :=
  let req := e.1
  let x := e.2.1
  let d := e.2.2
  x < N && d < N && d != 0 &&
  req.all (fun r => r < pos) &&
  let pts := pat.map (fun s => (x + s * d) % N)
  listAllDistinct pts &&
  pts.all (fun v => v == pos || req.any (fun r => r == v))

def tableSoundCheck (N : Nat) (pat : List Nat) (tbl : List (List (List Nat × Nat × Nat))) : Bool :=
  (List.range N).all (fun pos => (tbl.getD pos []).all (fun e => isValidForbEntry N pat pos e))

private theorem listAllDistinct_pair {L : List Nat} :
    listAllDistinct L = true →
    ∀ (i j : Nat), i < L.length → j < L.length → i ≠ j → L[i]! ≠ L[j]! := by
  induction L with
  | nil => intro _ i _ hi; simp at hi
  | cons a t ih =>
    intro hd i j hi hj hij
    simp only [listAllDistinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
        have hj' : j' < t.length := by simp at hj; omega
        have hmem : t[j']! ∈ t := by
          have : t[j']! = t[j'] := by simp [hj']
          rw [this]; exact List.getElem_mem hj'
        intro heq
        exact hd.1 t[j']! hmem heq.symm
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
        have hi' : i' < t.length := by simp at hi; omega
        have hmem : t[i']! ∈ t := by
          have : t[i']! = t[i'] := by simp [hi']
          rw [this]; exact List.getElem_mem hi'
        intro heq
        exact hd.1 t[i']! hmem heq
      | succ j' =>
        simp only [List.getElem!_cons_succ]
        have hi' : i' < t.length := by simp at hi; omega
        have hj' : j' < t.length := by simp at hj; omega
        exact ih hd.2 i' j' hi' hj' (by omega)

/-- Soundness of `tableSoundCheck`: if `tableSoundCheck N pat tbl = true` and `S` is proper `pat`-free,
    then for every `pos < N` with `S ⟨pos, _⟩ = true` and every `e ∈ tbl.getD pos []`,
    there exists `r ∈ e.1` with `r < pos` and `S ⟨r, _⟩ = false`! -/
theorem tableSoundCheck_implies_avoids {N : Nat} (hN : 0 < N) (pat : List Nat)
    (tbl : List (List (List Nat × Nat × Nat))) (htbl : tableSoundCheck N pat tbl = true)
    (hpat_nodup : listAllDistinct pat = true)
    (S : Fin N → Bool) (hfree : properPatFree N hN pat S) :
    ∀ (pos : Nat) (hpos : pos < N), S ⟨pos, hpos⟩ = true →
      ∀ e ∈ tbl.getD pos [], ∃ r ∈ e.1, ∃ hr : r < pos, S ⟨r, Nat.lt_trans hr hpos⟩ = false := by
  intro pos hpos hSpos e he
  simp only [tableSoundCheck, List.all_eq_true] at htbl
  have hentry := htbl pos (List.mem_range.mpr hpos) e he
  simp only [isValidForbEntry, Bool.and_eq_true] at hentry
  rcases hentry with ⟨⟨⟨⟨hxN_b, hdN_b⟩, hd0_b⟩, hreq_b⟩, ⟨hdist, hsub_b⟩⟩
  have hxN : e.2.1 < N := of_decide_eq_true hxN_b
  have hdN : e.2.2 < N := of_decide_eq_true hdN_b
  have hd0 : e.2.2 ≠ 0 := bne_iff_ne.mp hd0_b
  have hreq_lt : ∀ r ∈ e.1, r < pos := fun r hr => of_decide_eq_true (List.all_eq_true.mp hreq_b r hr)
  have hsub : ∀ v ∈ pat.map (fun s => (e.2.1 + s * e.2.2) % N),
      (v == pos || e.1.any (fun r => r == v)) = true := List.all_eq_true.mp hsub_b
  let x := e.2.1
  let d := e.2.2
  have hpair_dist : ∀ s1 ∈ pat, ∀ s2 ∈ pat, s1 ≠ s2 → (x + s1 * d) % N ≠ (x + s2 * d) % N := by
    intro s1 hs1 s2 hs2 hne
    rcases List.mem_iff_getElem.mp hs1 with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hs2 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have hmap_len : (pat.map (fun s => (e.2.1 + s * e.2.2) % N)).length = pat.length := List.length_map _
    have hne_map := listAllDistinct_pair hdist i j (by omega) (by omega) hij
    have hi_eq : (pat.map (fun s => (e.2.1 + s * e.2.2) % N))[i]! = (x + pat[i] * d) % N := by simp [hi, x, d]
    have hj_eq : (pat.map (fun s => (e.2.1 + s * e.2.2) % N))[j]! = (x + pat[j] * d) % N := by simp [hj, x, d]
    rw [hi_eq, hj_eq] at hne_map
    exact hne_map
  have _ := hpat_nodup
  rcases hfree ⟨x, hxN⟩ ⟨d, hdN⟩ hd0 hpair_dist with ⟨s, hs, hSfalse⟩
  let v := (x + s * d) % N
  have hv_mem : v ∈ pat.map (fun s => (x + s * d) % N) := List.mem_map.mpr ⟨s, hs, rfl⟩
  have hv_in := hsub v hv_mem
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hv_in
  rcases hv_in with hv_pos | ⟨r, hr_mem, hrv⟩
  · have : (⟨v, Nat.mod_lt _ hN⟩ : Fin N) = ⟨pos, hpos⟩ := Fin.ext hv_pos
    rw [this] at hSfalse
    rw [hSpos] at hSfalse
    cases hSfalse
  · have hr_lt : r < pos := hreq_lt r hr_mem
    have hfin : (⟨r, Nat.lt_trans hr_lt hpos⟩ : Fin N) = ⟨v, Nat.mod_lt _ hN⟩ := Fin.ext hrv
    exact ⟨r, hr_mem, hr_lt, by rw [hfin]; exact hSfalse⟩

/-- Soundness of the recursive branch-and-bound checker `hasFreeExt`! -/
theorem hasFreeExt_sound {N : Nat} (tbl : List (List (List Nat × Nat × Nat))) (fixPts : List Nat)
    (S : Fin N → Bool)
    (havoid : ∀ (pos : Nat) (hpos : pos < N), S ⟨pos, hpos⟩ = true →
      ∀ e ∈ tbl.getD pos [], ∃ r ∈ e.1, ∃ hr : r < pos, S ⟨r, Nat.lt_trans hr hpos⟩ = false)
    (hfix : ∀ p ∈ fixPts, ∀ hp : p < N, S ⟨p, hp⟩ = true) :
    ∀ (rem : Nat), rem ≤ N → ∀ (need : Nat) (chosen : List Nat),
      (∀ r : Nat, chosen.any (fun c => c == r) = true → ∃ hr : r < N, S ⟨r, hr⟩ = true) →
      (∀ r : Nat, (hr : r < N - rem) → S ⟨r, Nat.lt_of_lt_of_le hr (Nat.sub_le N rem)⟩ = true →
        chosen.any (fun c => c == r) = true) →
      need ≤ countFrom S (N - rem) →
      hasFreeExt N tbl fixPts rem need chosen = true := by
  intro rem
  induction rem with
  | zero =>
    intro _ need chosen _ _ hneed
    cases need with
    | zero => rfl
    | succ need' =>
      have hz : countFrom S (N - 0) = 0 := by
        unfold countFrom
        have h0 : ∀ x : Fin N, (if N - 0 ≤ x.val && S x then 1 else 0) = 0 := by
          intro x; have hxlt := x.isLt
          have hf : decide (N ≤ x.val) = false := decide_eq_false (by omega)
          simp only [Nat.sub_zero, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFinN_congr h0, sumFinN_const, Nat.mul_zero]
      omega
  | succ rem' ih =>
    intro hrem need chosen hchosen_sub hchosen_sup hneed
    cases need with
    | zero => rfl
    | succ need' =>
      have hcnt_le : countFrom S (N - (rem' + 1)) ≤ rem' + 1 := by
        have hle_rem : ∀ k : Nat, k ≤ N → countFrom S (N - k) ≤ k := by
          intro k
          induction k with
          | zero =>
            intro _
            unfold countFrom
            have h0 : ∀ x : Fin N, (if N - 0 ≤ x.val && S x then 1 else 0) = 0 := by
              intro x; have hxlt := x.isLt
              have hf : decide (N ≤ x.val) = false := decide_eq_false (by omega)
              simp only [Nat.sub_zero, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [sumFinN_congr h0, sumFinN_const, Nat.mul_zero]; exact Nat.le_refl 0
          | succ k' ihk =>
            intro hk
            have hpos : N - (k' + 1) < N := by omega
            have hstep := countFrom_step S (N - (k' + 1)) hpos
            have hnext : N - (k' + 1) + 1 = N - k' := by omega
            rw [hnext] at hstep
            have hrest := ihk (by omega)
            have hbit : (if S ⟨N - (k' + 1), hpos⟩ then 1 else 0) ≤ 1 := by
              cases S ⟨N - (k' + 1), hpos⟩ <;> simp
            omega
        exact hle_rem (rem' + 1) hrem
      have hnotlt : ¬(rem' + 1 < need' + 1) := by omega
      simp only [hasFreeExt, hnotlt, ↓reduceIte]
      let pos := N - (rem' + 1)
      have hpos_def : pos = N - (rem' + 1) := rfl
      have hpos : pos < N := by omega
      have hpos1 : pos + 1 = N - rem' := by omega
      have hstep := countFrom_step S pos hpos
      rw [hpos1] at hstep
      have hneed_pos : need' + 1 ≤ countFrom S pos := hneed
      by_cases hSpos : S ⟨pos, hpos⟩ = true
      · have hcanPick : (!(tbl.getD pos []).any (fun e => e.1.all (fun r => chosen.any (fun c => c == r)))) = true := by
          simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true]
          intro e he hall
          rcases havoid pos hpos hSpos e he with ⟨r, hr_mem, hr_lt, hSfalse⟩
          have hr_in := hall r hr_mem
          rcases hchosen_sub r hr_in with ⟨hrN, hStrue⟩
          have heq : (⟨r, hrN⟩ : Fin N) = ⟨r, Nat.lt_trans hr_lt hpos⟩ := rfl
          rw [heq] at hStrue
          rw [hStrue] at hSfalse; cases hSfalse
        have hnext_need : need' ≤ countFrom S (N - rem') := by
          simp only [hSpos, ↓reduceIte] at hstep; omega
        have hrec : hasFreeExt N tbl fixPts rem' need' (pos :: chosen) = true := by
          apply ih (by omega) need' (pos :: chosen)
          · intro r hr
            simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hr
            rcases hr with rfl | hr'
            · exact ⟨hpos, hSpos⟩
            · exact hchosen_sub r hr'
          · intro r hr hSr
            simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq]
            by_cases hrp : r = pos
            · left; exact hrp.symm
            · right; exact hchosen_sup r (by omega) hSr
          · exact hnext_need
        by_cases hfp : fixPts.any (fun p => p == pos) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfp), ite_eq_left_of_eq_true _ _ (eq_true hcanPick)]
          exact hrec
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hfp), ite_eq_left_of_eq_true _ _ (eq_true hcanPick), hrec]
          rfl
      · have hSposF : S ⟨pos, hpos⟩ = false := by cases h : S ⟨pos, hpos⟩ <;> simp_all
        have hnotfix : fixPts.any (fun p => p == pos) = false := by
          simp only [List.any_eq_false, beq_iff_eq]
          intro q hq heq
          have hT := hfix q hq (by omega)
          have hqeq : (⟨q, by omega⟩ : Fin N) = ⟨pos, hpos⟩ := Fin.ext heq
          rw [hqeq] at hT
          rw [hT] at hSposF; cases hSposF
        have hnext_need : need' + 1 ≤ countFrom S (N - rem') := by
          simp only [hSposF, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hstep; omega
        have hrec : hasFreeExt N tbl fixPts rem' (need' + 1) chosen = true := by
          apply ih (by omega) (need' + 1) chosen hchosen_sub
          · intro r hr hSr
            by_cases hrp : r = pos
            · have heq : (⟨r, Nat.lt_of_lt_of_le hr (Nat.sub_le N rem')⟩ : Fin N) = ⟨pos, hpos⟩ := Fin.ext hrp
              rw [heq] at hSr; rw [hSposF] at hSr; cases hSr
            · exact hchosen_sup r (by omega) hSr
          · exact hnext_need
        have hfp_ne : ¬(fixPts.any (fun p => p == pos) = true) := by rw [hnotfix]; decide
        rw [ite_eq_right_of_eq_false _ _ (eq_false hfp_ne), hrec, Bool.or_true]

/-- Translation symmetry: any nonempty proper `pat`-free subset `S ⊆ ℤ/Nℤ` can be shifted to
    contain `0` while preserving cardinality and `properPatFree`! -/
theorem shift_to_zero_patFree {N : Nat} (hN : 0 < N) (pat : List Nat) (S : Fin N → Bool)
    (hfree : properPatFree N hN pat S) (hpos : 1 ≤ subsetCard S) :
    ∃ S' : Fin N → Bool, subsetCard S' = subsetCard S ∧ properPatFree N hN pat S' ∧ S' ⟨0, hN⟩ = true := by
  have hex : ∃ a0 : Fin N, S a0 = true := by
    apply Classical.byContradiction; intro hno
    have hz : ∀ x : Fin N, (if S x then 1 else 0) = 0 := by
      intro x
      have hf : S x = false := by
        cases h : S x with
        | false => rfl
        | true => exact absurd ⟨x, h⟩ hno
      simp [hf]
    unfold subsetCard at hpos; rw [sumFinN_congr hz, sumFinN_const, Nat.mul_zero] at hpos; omega
  rcases hex with ⟨a0, ha0⟩
  let S' : Fin N → Bool := fun y => S ⟨(y.val + a0.val) % N, Nat.mod_lt _ hN⟩
  have hcard : subsetCard S' = subsetCard S := by
    unfold subsetCard
    let e : Fin N → Fin N := fun y => ⟨(y.val + a0.val) % N, Nat.mod_lt _ hN⟩
    let eInv : Fin N → Fin N := fun z => ⟨(z.val + (N - a0.val)) % N, Nat.mod_lt _ hN⟩
    have hL : ∀ y : Fin N, eInv (e y) = y := by
      intro y; apply Fin.ext; simp only [e, eInv]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : y.val + a0.val + (N - a0.val) = y.val + N := by have := a0.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    have hR : ∀ z : Fin N, e (eInv z) = z := by
      intro z; apply Fin.ext; simp only [e, eInv]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : z.val + (N - a0.val) + a0.val = z.val + N := by have := a0.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
    -- Apply sumFinN bijection (via swap + single)
    have hbij : ∀ f : Fin N → Nat, sumFinN (fun y => f (e y)) = sumFinN f := by
      intro f
      have h1 : sumFinN (fun y => f (e y)) = sumFinN (fun y => sumFinN (fun z => if z = e y then f z else 0)) := by
        apply sumFinN_congr; intro y
        have hc : ∀ z, (if z = e y then f z else 0) = (if z = e y then f (e y) else 0) := by
          intro z; by_cases h : z = e y <;> simp [h]
        rw [sumFinN_congr hc, sumFinN_single (e y) (f (e y))]
      rw [h1, sumFinN_swap]; apply sumFinN_congr; intro z
      have hc : ∀ y, (if z = e y then f z else 0) = (if y = eInv z then f z else 0) := by
        intro y
        have hiff : z = e y ↔ y = eInv z := ⟨fun h => by rw [h, hL], fun h => by rw [h, hR]⟩
        by_cases hy : y = eInv z
        · have hz := hiff.mpr hy; rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ite_eq_left_of_eq_true _ _ (eq_true hy)]
        · have hz : z ≠ e y := fun h => hy (hiff.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hz), ite_eq_right_of_eq_false _ _ (eq_false hy)]
      rw [sumFinN_congr hc, sumFinN_single (eInv z) (f z)]
    exact hbij (fun z => if S z then 1 else 0)
  have hS'0 : S' ⟨0, hN⟩ = true := by
    simp only [S', Nat.zero_add, Nat.mod_eq_of_lt a0.isLt]; exact ha0
  have hfree' : properPatFree N hN pat S' := by
    intro x d hd hdist
    let x1 : Fin N := ⟨(x.val + a0.val) % N, Nat.mod_lt _ hN⟩
    have hshift : ∀ s : Nat, ((x.val + s * d.val) % N + a0.val) % N = (x1.val + s * d.val) % N := by
      intro s; simp only [x1]
      have hL : ((x.val + s * d.val) % N + a0.val) % N = (x.val + s * d.val + a0.val) % N := by
        rw [Nat.add_mod ((x.val + s * d.val) % N) a0.val N, Nat.mod_mod, ← Nat.add_mod]
      have hR : ((x.val + a0.val) % N + s * d.val) % N = (x.val + a0.val + s * d.val) % N := by
        rw [Nat.add_mod ((x.val + a0.val) % N) (s * d.val) N, Nat.mod_mod, ← Nat.add_mod]
      rw [hL, hR]; congr 1; omega
    have hdist1 : ∀ s1 ∈ pat, ∀ s2 ∈ pat, s1 ≠ s2 → (x1.val + s1 * d.val) % N ≠ (x1.val + s2 * d.val) % N := by
      intro s1 hs1 s2 hs2 hne heq
      rw [← hshift s1, ← hshift s2] at heq
      have hcancel := mod_add_cancel_right hN heq
      rw [Nat.mod_mod, Nat.mod_mod] at hcancel
      exact hdist s1 hs1 s2 hs2 hne hcancel
    rcases hfree x1 d hd hdist1 with ⟨s, hs, hF⟩
    refine ⟨s, hs, ?_⟩
    simp only [S']
    have heq : (⟨((x.val + s * d.val) % N + a0.val) % N, Nat.mod_lt _ hN⟩ : Fin N) =
               ⟨(x1.val + s * d.val) % N, Nat.mod_lt _ hN⟩ := Fin.ext (hshift s)
    rw [heq]; exact hF
  exact ⟨S', hcard, hfree', hS'0⟩

/-- Affine symmetry over prime `p`: any proper `pat`-free subset `S ⊆ ℤ/pℤ` of size `≥ 2`
    can be affinely mapped to contain BOTH `0` and `1` while preserving size and `properPatFree`! -/
theorem affine_to_01_patFree {p : Nat} (hp : IsPrime p) (pat : List Nat) (S : Fin p → Bool)
    (hfree : properPatFree p (isPrime_pos hp) pat S) (h2 : 2 ≤ subsetCard S) :
    ∃ S' : Fin p → Bool, subsetCard S' = subsetCard S ∧ properPatFree p (isPrime_pos hp) pat S' ∧
      S' ⟨0, isPrime_pos hp⟩ = true ∧ S' ⟨1, by have := hp.1; omega⟩ = true := by
  have hp_pos := isPrime_pos hp
  -- First shift so `0 ∈ S₁`
  rcases shift_to_zero_patFree hp_pos pat S hfree (by omega) with ⟨S1, hcard1, hfree1, h0in⟩
  -- Since `|S₁| ≥ 2`, there exists `b ≠ 0` with `S₁ b = true`!
  have hex_b : ∃ b : Fin p, b.val ≠ 0 ∧ S1 b = true := by
    apply Classical.byContradiction; intro hno
    have hle1 : ∀ x : Fin p, (if S1 x then 1 else 0) ≤ (if x = ⟨0, hp_pos⟩ then 1 else 0) := by
      intro x
      by_cases hx : x = ⟨0, hp_pos⟩
      · subst hx; simp [h0in]
      · have hne : x.val ≠ 0 := fun hv => hx (Fin.ext hv)
        have hf : S1 x = false := by
          cases h : S1 x with
          | false => rfl
          | true => exact absurd ⟨x, hne, h⟩ hno
        simp [hx, hf]
    have hs := sumFinN_le hle1
    rw [sumFinN_single ⟨0, hp_pos⟩ 1] at hs
    have hcard_le : subsetCard S1 ≤ 1 := hs
    omega
  rcases hex_b with ⟨b, hb_nz, hb_in⟩
  have hb_mod : b.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt b.isLt]; exact hb_nz
  rcases exists_fp_inv hp hb_mod with ⟨bInv, hbInv_lt, hbInv_mul⟩
  -- Define `S'(y) = S₁(b * y mod p)`! Then `S'(0) = S₁(0) = true` and `S'(1) = S₁(b) = true`!
  let S' : Fin p → Bool := fun y => S1 ⟨(b.val * y.val) % p, Nat.mod_lt _ hp_pos⟩
  let e : Fin p → Fin p := fun y => ⟨(b.val * y.val) % p, Nat.mod_lt _ hp_pos⟩
  let eInv : Fin p → Fin p := fun z => ⟨(bInv * z.val) % p, Nat.mod_lt _ hp_pos⟩
  have hL : ∀ y : Fin p, eInv (e y) = y := by
    intro y; apply Fin.ext; simp only [e, eInv]
    rw [mul_mod_right_eq]
    have h1 : bInv * (b.val * y.val) = (b.val * bInv) * y.val := by ac_rfl
    rw [h1, ← mul_mod_left_eq (b.val * bInv) y.val p, hbInv_mul, Nat.one_mul, Nat.mod_eq_of_lt y.isLt]
  have hR : ∀ z : Fin p, e (eInv z) = z := by
    intro z; apply Fin.ext; simp only [e, eInv]
    rw [mul_mod_right_eq, ← Nat.mul_assoc, ← mul_mod_left_eq (b.val * bInv) z.val p, hbInv_mul,
        Nat.one_mul, Nat.mod_eq_of_lt z.isLt]
  have hcard' : subsetCard S' = subsetCard S1 := by
    unfold subsetCard
    have h1 : sumFinN (fun y => if S1 (e y) then 1 else 0) =
        sumFinN (fun y => sumFinN (fun z => if z = e y then (if S1 z then 1 else 0) else 0)) := by
      apply sumFinN_congr; intro y
      have hc : ∀ z, (if z = e y then (if S1 z then 1 else 0) else 0) =
                     (if z = e y then (if S1 (e y) then 1 else 0) else 0) := by
        intro z; by_cases h : z = e y <;> simp [h]
      rw [sumFinN_congr hc, sumFinN_single (e y)]
    rw [h1, sumFinN_swap]; apply sumFinN_congr; intro z
    have hc : ∀ y, (if z = e y then (if S1 z then 1 else 0) else 0) =
                   (if y = eInv z then (if S1 z then 1 else 0) else 0) := by
      intro y
      have hiff : z = e y ↔ y = eInv z := ⟨fun h => by rw [h, hL], fun h => by rw [h, hR]⟩
      by_cases hy : y = eInv z
      · have hz := hiff.mpr hy; rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ite_eq_left_of_eq_true _ _ (eq_true hy)]
      · have hz : z ≠ e y := fun h => hy (hiff.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz), ite_eq_right_of_eq_false _ _ (eq_false hy)]
    rw [sumFinN_congr hc, sumFinN_single (eInv z)]
  have hfree' : properPatFree p hp_pos pat S' := by
    intro x d hd hdist
    let x1 : Fin p := e x
    let d1 : Fin p := e d
    have hd1_nz : d1.val ≠ 0 := by
      intro h0
      rcases prime_mod_mul_eq_zero hp h0 with hb0 | hd0
      · exact hb_mod hb0
      · rw [Nat.mod_eq_of_lt d.isLt] at hd0; exact hd hd0
    have hscale : ∀ s : Nat, (b.val * ((x.val + s * d.val) % p)) % p = (x1.val + s * d1.val) % p := by
      intro s; simp only [x1, d1, e]
      rw [mul_mod_right_eq, Nat.mul_add]
      have h2 : (s * ((b.val * d.val) % p)) % p = (b.val * (s * d.val)) % p := by
        rw [mul_mod_right_eq]; congr 1; ac_rfl
      rw [Nat.add_mod ((b.val * x.val) % p), Nat.mod_mod, h2, ← Nat.add_mod]
    have hdist1 : ∀ s1 ∈ pat, ∀ s2 ∈ pat, s1 ≠ s2 → (x1.val + s1 * d1.val) % p ≠ (x1.val + s2 * d1.val) % p := by
      intro s1 hs1 s2 hs2 hne heq
      rw [← hscale s1, ← hscale s2] at heq
      have hmul_inv : (bInv * ((b.val * ((x.val + s1 * d.val) % p)) % p)) % p =
                      (bInv * ((b.val * ((x.val + s2 * d.val) % p)) % p)) % p := by rw [heq]
      have hsimp : ∀ t : Nat, (bInv * ((b.val * (t % p)) % p)) % p = t % p := by
        intro t
        rw [mul_mod_right_eq]
        have : bInv * (b.val * (t % p)) = (b.val * bInv) * (t % p) := by ac_rfl
        rw [this, ← mul_mod_left_eq (b.val * bInv) (t % p) p, hbInv_mul, Nat.one_mul, Nat.mod_mod]
      rw [hsimp, hsimp] at hmul_inv
      exact hdist s1 hs1 s2 hs2 hne hmul_inv
    rcases hfree1 x1 d1 hd1_nz hdist1 with ⟨s, hs, hF⟩
    refine ⟨s, hs, ?_⟩
    simp only [S']
    have heq : (⟨(b.val * ((x.val + s * d.val) % p)) % p, Nat.mod_lt _ hp_pos⟩ : Fin p) =
               ⟨(x1.val + s * d1.val) % p, Nat.mod_lt _ hp_pos⟩ := Fin.ext (hscale s)
    rw [heq]; exact hF
  refine ⟨S', by omega, hfree', ?_, ?_⟩
  · simp only [S', Nat.mul_zero, Nat.zero_mod]; exact h0in
  · simp only [S', Nat.mul_one, Nat.mod_eq_of_lt b.isLt]; exact hb_in

/-- Master upper-bound bridge (translation symmetry, ANY `N > 0`):
    if `tableSoundCheck N pat tbl = true` and `hasFreeExt N tbl [0] N (maxSz + 1) [] = false`,
    then EVERY proper `pat`-free subset `S ⊆ ℤ/Nℤ` has `subsetCard S ≤ maxSz`! -/
theorem upper_bound_from_bnb_trans {N maxSz : Nat} (hN : 0 < N) (pat : List Nat)
    (tbl : List (List (List Nat × Nat × Nat)))
    (hpat_nd : listAllDistinct pat = true)
    (hsound : tableSoundCheck N pat tbl = true)
    (hno : hasFreeExt N tbl [0] N (maxSz + 1) [] = false) :
    ∀ S : Fin N → Bool, properPatFree N hN pat S → subsetCard S ≤ maxSz := by
  intro S hfree
  apply Classical.byContradiction; intro hgt
  have hge : maxSz + 1 ≤ subsetCard S := by omega
  rcases shift_to_zero_patFree hN pat S hfree (by omega) with ⟨S', hcard', hfree', h0'⟩
  have htrue : hasFreeExt N tbl [0] N (maxSz + 1) [] = true := by
    apply hasFreeExt_sound tbl [0] S' (tableSoundCheck_implies_avoids hN pat tbl hsound hpat_nd S' hfree')
    · intro p hp hpN; simp at hp; subst hp; exact h0'
    · exact Nat.le_refl N
    · intro r hr; simp at hr
    · intro r hr; omega
    · rw [Nat.sub_self, countFrom_zero, hcard']; exact hge
  rw [hno] at htrue; cases htrue

/-- Master upper-bound bridge (affine symmetry, ANY prime `p`):
    if `tableSoundCheck p pat tbl = true` and `hasFreeExt p tbl [0, 1] p (maxSz + 1) [] = false`,
    then EVERY proper `pat`-free subset `S ⊆ ℤ/pℤ` has `subsetCard S ≤ maxSz`! -/
theorem upper_bound_from_bnb_prime {p maxSz : Nat} (hp : IsPrime p) (hmax1 : 1 ≤ maxSz) (pat : List Nat)
    (tbl : List (List (List Nat × Nat × Nat)))
    (hpat_nd : listAllDistinct pat = true)
    (hsound : tableSoundCheck p pat tbl = true)
    (hno : hasFreeExt p tbl [0, 1] p (maxSz + 1) [] = false) :
    ∀ S : Fin p → Bool, properPatFree p (isPrime_pos hp) pat S → subsetCard S ≤ maxSz := by
  intro S hfree
  apply Classical.byContradiction; intro hgt
  have hge : maxSz + 1 ≤ subsetCard S := by omega
  rcases affine_to_01_patFree hp pat S hfree (by omega) with ⟨S', hcard', hfree', h0', h1'⟩
  have htrue : hasFreeExt p tbl [0, 1] p (maxSz + 1) [] = true := by
    apply hasFreeExt_sound tbl [0, 1] S'
      (tableSoundCheck_implies_avoids (isPrime_pos hp) pat tbl hsound hpat_nd S' hfree')
    · intro q hq hqN
      simp at hq
      rcases hq with rfl | rfl
      · exact h0'
      · exact h1'
    · exact Nat.le_refl p
    · intro r hr; simp at hr
    · intro r hr; omega
    · rw [Nat.sub_self, countFrom_zero, hcard']; exact hge
  rw [hno] at htrue; cases htrue

/-- Helper to certify lower-bound witnesses via `decide`. -/
def checkProperPatFreeBool (N : Nat) (pat : List Nat) (S : Fin N → Bool) : Bool :=
  (List.finRange N).all (fun x =>
    (List.finRange N).all (fun d =>
      if d.val == 0 then true
      else
        if listAllDistinct (pat.map (fun s => (x.val + s * d.val) % N)) then
          pat.any (fun s => !(S ⟨(x.val + s * d.val) % N, Nat.mod_lt _ (by have := x.isLt; omega)⟩))
        else true))

theorem checkProperPatFreeBool_sound {N : Nat} (hN : 0 < N) (pat : List Nat) (S : Fin N → Bool)
    (hpat_nd : listAllDistinct pat = true)
    (h : checkProperPatFreeBool N pat S = true) : properPatFree N hN pat S := by
  intro x d hd hdist
  simp only [checkProperPatFreeBool, List.all_eq_true] at h
  have hxd := h x (List.mem_finRange x) d (List.mem_finRange d)
  have hd_beq : (d.val == 0) = false := beq_eq_false_iff_ne.mpr hd
  simp only [hd_beq, Bool.false_eq_true, ↓reduceIte] at hxd
  -- Prove `listAllDistinct (pat.map ...) = true` from `hdist` and `hpat_nd`!
  have hld : listAllDistinct (pat.map (fun s => (x.val + s * d.val) % N)) = true := by
    have hgen : ∀ L : List Nat,
        (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (x.val + a * d.val) % N ≠ (x.val + b * d.val) % N) →
        listAllDistinct L = true →
        listAllDistinct (L.map (fun s => (x.val + s * d.val) % N)) = true := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons a t ih =>
        intro hdt hnd
        simp only [List.map_cons, listAllDistinct, Bool.and_eq_true, Bool.not_eq_true',
                   List.any_eq_false, List.mem_map, beq_iff_eq] at hnd ⊢
        constructor
        · rintro y ⟨b, hb, rfl⟩ heq
          have hne : a ≠ b := fun h => hnd.1 b hb h.symm
          exact hdt a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne heq.symm
        · exact ih (fun u hu v hv => hdt u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv)) hnd.2
    exact hgen pat hdist hpat_nd
  simp only [hld, ↓reduceIte, List.any_eq_true, Bool.not_eq_true'] at hxd
  rcases hxd with ⟨s, hs, hF⟩
  exact ⟨s, hs, hF⟩

/-- Helper to construct a Fin-N boolean set from a list of residues. -/
def setOfList (N : Nat) (L : List Nat) : Fin N → Bool :=
  fun x => L.any (fun v => v == x.val)

-- Precomputed forbidden tables (evaluated ONCE at compile time by the Lean kernel!)
private def tblSkew11 := buildForbTable 11 [0, 1, 2, 4]
private def tblAP4_11 := buildForbTable 11 [0, 1, 2, 3]
private def tblSkew17 := buildForbTable 17 [0, 1, 2, 4]
private def tblAP4_17 := buildForbTable 17 [0, 1, 2, 3]
private def tblAP4_8  := buildForbTable 8  [0, 1, 2, 3]
private def tblAP5_8  := buildForbTable 8  [0, 1, 2, 3, 4]
private def tblAP4_9  := buildForbTable 9  [0, 1, 2, 3]
private def tblAP4_10 := buildForbTable 10 [0, 1, 2, 3]
private def tblAP5_10 := buildForbTable 10 [0, 1, 2, 3, 4]
private def tblAP4_12 := buildForbTable 12 [0, 1, 2, 3]
private def tblAP5_12 := buildForbTable 12 [0, 1, 2, 3, 4]

private theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d hd2 hd11 => by
  rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

private theorem isPrime_17 : IsPrime 17 := ⟨by omega, fun d hd2 hd17 => by
  rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
                     d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- Theorem 4.2a (Exact Skewed `{0, 1, 2, 4}` Extremal on `ℤ/11ℤ` — ZERO `native_decide`):
    `r_{0,1,2,4}(ℤ/11ℤ) = 4`. -/
theorem r_skew_z11_eq_4 :
    (∃ S : Fin 11 → Bool, subsetCard S = 4 ∧ properPatFree 11 (by omega) [0, 1, 2, 4] S) ∧
    (∀ S : Fin 11 → Bool, properPatFree 11 (by omega) [0, 1, 2, 4] S → subsetCard S ≤ 4) := by
  refine ⟨⟨setOfList 11 [0, 1, 2, 3], by decide,
          checkProperPatFreeBool_sound (by omega) [0, 1, 2, 4] _ (by decide) (by decide)⟩, ?_⟩
  exact upper_bound_from_bnb_prime isPrime_11 (by omega) [0, 1, 2, 4] tblSkew11
    (by decide) (by decide) (by decide)

/-- Theorem 4.2b (Exact 4-AP Extremal on `ℤ/11ℤ` — ZERO `native_decide`):
    `r₄(ℤ/11ℤ) = 6`, giving the strict separation `r_{0,1,2,4}(ℤ/11ℤ) = 4 < 6 = r₄(ℤ/11ℤ)`! -/
theorem r_4ap_z11_eq_6 :
    (∃ S : Fin 11 → Bool, subsetCard S = 6 ∧ properPatFree 11 (by omega) [0, 1, 2, 3] S) ∧
    (∀ S : Fin 11 → Bool, properPatFree 11 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 6) := by
  refine ⟨⟨setOfList 11 [0, 1, 2, 4, 5, 7], by decide,
          checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩, ?_⟩
  exact upper_bound_from_bnb_prime isPrime_11 (by omega) [0, 1, 2, 3] tblAP4_11
    (by decide) (by decide) (by decide)

/-- Theorem 4.2c (Exact Skewed `{0, 1, 2, 4}` Extremal on `ℤ/17ℤ` — ZERO `native_decide`):
    `r_{0,1,2,4}(ℤ/17ℤ) = 7`. -/
theorem r_skew_z17_eq_7 :
    (∃ S : Fin 17 → Bool, subsetCard S = 7 ∧ properPatFree 17 (by omega) [0, 1, 2, 4] S) ∧
    (∀ S : Fin 17 → Bool, properPatFree 17 (by omega) [0, 1, 2, 4] S → subsetCard S ≤ 7) := by
  refine ⟨⟨setOfList 17 [0, 1, 2, 3, 6, 7, 8], by decide,
          checkProperPatFreeBool_sound (by omega) [0, 1, 2, 4] _ (by decide) (by decide)⟩, ?_⟩
  exact upper_bound_from_bnb_prime isPrime_17 (by omega) [0, 1, 2, 4] tblSkew17
    (by decide) (by decide) (by decide)

/-- Theorem 4.2d (Exact 4-AP Extremal on `ℤ/17ℤ` — ZERO `native_decide`):
    `r₄(ℤ/17ℤ) = 8`, giving the strict separation `r_{0,1,2,4}(ℤ/17ℤ) = 7 < 8 = r₄(ℤ/17ℤ)`! -/
theorem r_4ap_z17_eq_8 :
    (∃ S : Fin 17 → Bool, subsetCard S = 8 ∧ properPatFree 17 (by omega) [0, 1, 2, 3] S) ∧
    (∀ S : Fin 17 → Bool, properPatFree 17 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 8) := by
  refine ⟨⟨setOfList 17 [0, 1, 2, 4, 10, 12, 13, 14], by decide,
          checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩, ?_⟩
  exact upper_bound_from_bnb_prime isPrime_17 (by omega) [0, 1, 2, 3] tblAP4_17
    (by decide) (by decide) (by decide)

/-- Theorem 4.2e (Exact 1D Composite Cyclic Extremals for `ℤ/8ℤ, ℤ/9ℤ, ℤ/10ℤ, ℤ/12ℤ`, ZERO `native_decide`):
    `r₄(ℤ/8)=5, r₅(ℤ/8)=6, r₄(ℤ/9)=6, r₄(ℤ/10)=6, r₅(ℤ/10)=8, r₄(ℤ/12)=7, r₅(ℤ/12)=8`. -/
theorem composite_cyclic_extremals_z8_to_z12 :
    ((∃ S : Fin 8 → Bool, subsetCard S = 5 ∧ properPatFree 8 (by omega) [0, 1, 2, 3] S) ∧
     (∀ S : Fin 8 → Bool, properPatFree 8 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 5)) ∧
    ((∃ S : Fin 8 → Bool, subsetCard S = 6 ∧ properPatFree 8 (by omega) [0, 1, 2, 3, 4] S) ∧
     (∀ S : Fin 8 → Bool, properPatFree 8 (by omega) [0, 1, 2, 3, 4] S → subsetCard S ≤ 6)) ∧
    ((∃ S : Fin 9 → Bool, subsetCard S = 6 ∧ properPatFree 9 (by omega) [0, 1, 2, 3] S) ∧
     (∀ S : Fin 9 → Bool, properPatFree 9 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 6)) ∧
    ((∃ S : Fin 10 → Bool, subsetCard S = 6 ∧ properPatFree 10 (by omega) [0, 1, 2, 3] S) ∧
     (∀ S : Fin 10 → Bool, properPatFree 10 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 6)) ∧
    ((∃ S : Fin 10 → Bool, subsetCard S = 8 ∧ properPatFree 10 (by omega) [0, 1, 2, 3, 4] S) ∧
     (∀ S : Fin 10 → Bool, properPatFree 10 (by omega) [0, 1, 2, 3, 4] S → subsetCard S ≤ 8)) ∧
    ((∃ S : Fin 12 → Bool, subsetCard S = 7 ∧ properPatFree 12 (by omega) [0, 1, 2, 3] S) ∧
     (∀ S : Fin 12 → Bool, properPatFree 12 (by omega) [0, 1, 2, 3] S → subsetCard S ≤ 7)) ∧
    ((∃ S : Fin 12 → Bool, subsetCard S = 8 ∧ properPatFree 12 (by omega) [0, 1, 2, 3, 4] S) ∧
     (∀ S : Fin 12 → Bool, properPatFree 12 (by omega) [0, 1, 2, 3, 4] S → subsetCard S ≤ 8)) := by
  refine ⟨⟨⟨setOfList 8 [0, 1, 2, 4, 5], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3] tblAP4_8 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 8 [0, 1, 2, 4, 5, 6], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3, 4] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3, 4] tblAP5_8 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 9 [0, 1, 3, 4, 6, 7], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3] tblAP4_9 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 10 [0, 1, 2, 5, 6, 7], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3] tblAP4_10 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 10 [0, 1, 2, 3, 5, 6, 7, 8], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3, 4] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3, 4] tblAP5_10 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 12 [0, 1, 2, 4, 5, 8, 9], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3] tblAP4_12 (by decide) (by decide) (by decide)⟩,
          ⟨⟨setOfList 12 [0, 1, 2, 3, 5, 6, 7, 8], by decide,
            checkProperPatFreeBool_sound (by omega) [0, 1, 2, 3, 4] _ (by decide) (by decide)⟩,
           upper_bound_from_bnb_trans (by omega) [0, 1, 2, 3, 4] tblAP5_12 (by decide) (by decide) (by decide)⟩⟩

/-! ### 3. Theorem 4.3: Universal Skewed `{0, a, b, c}` Generalized von Neumann `U³`-Control -/

/-- Pure-integer Cauchy–Schwarz inequality on `Fin N` (`(∑ f g)² ≤ (∑ f²)(∑ g²)`). -/
theorem sumFinZ_cauchy_schwarz {N : Nat} (f g : Fin N → Int) :
    sumFinZ (fun i : Fin N => f i * g i) * sumFinZ (fun i : Fin N => f i * g i) ≤
      sumFinZ (fun i : Fin N => f i * f i) * sumFinZ (fun i : Fin N => g i * g i) := by
  -- Proof via Lagrange's identity: `2((∑f²)(∑g²) - (∑fg)²) = ∑_{i,j} (f i g j - f j g i)² ≥ 0`!
  have hlagr :
      sumFinZ (fun i : Fin N => sumFinZ (fun j : Fin N => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * (sumFinZ (fun i : Fin N => f i * f i) * sumFinZ (fun i : Fin N => g i * g i) -
           sumFinZ (fun i : Fin N => f i * g i) * sumFinZ (fun i : Fin N => f i * g i)) := by
    have hexp : ∀ i j : Fin N,
        (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; grind
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => hexp i j))]
    rw [sumFinZ_congr (fun i => sumFinZ_sub _ _), sumFinZ_sub]
    rw [sumFinZ_congr (fun i => sumFinZ_add _ _), sumFinZ_add]
    have hprod : ∀ u v : Fin N → Int,
        sumFinZ (fun i : Fin N => sumFinZ (fun j : Fin N => u i * v j)) = sumFinZ u * sumFinZ v := by
      intro u v
      have h1 : ∀ i, sumFinZ (fun j => u i * v j) = u i * sumFinZ v := fun i => sumFinZ_mul_left (u i) v
      rw [sumFinZ_congr h1]
      have hcomm : ∀ i, u i * sumFinZ v = sumFinZ v * u i := fun i => Int.mul_comm _ _
      rw [sumFinZ_congr hcomm, sumFinZ_mul_left, Int.mul_comm]
    have hT1 := hprod (fun i => f i * f i) (fun j => g j * g j)
    have hT2 : sumFinZ (fun i : Fin N => sumFinZ (fun j : Fin N => (f j * f j) * (g i * g i))) =
        sumFinZ (fun i => g i * g i) * sumFinZ (fun j => f j * f j) := by
      have hsw : ∀ i j, (f j * f j) * (g i * g i) = (g i * g i) * (f j * f j) := fun i j => Int.mul_comm _ _
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => hsw i j))]
      exact hprod (fun i => g i * g i) (fun j => f j * f j)
    have hT3 : sumFinZ (fun i : Fin N => sumFinZ (fun j : Fin N => 2 * ((f i * g i) * (f j * g j)))) =
        2 * (sumFinZ (fun i => f i * g i) * sumFinZ (fun j => f j * g j)) := by
      rw [sumFinZ_congr (fun i => sumFinZ_mul_left 2 _), sumFinZ_mul_left]
      congr 1
      exact hprod (fun i => f i * g i) (fun j => f j * g j)
    rw [hT1, hT2, hT3]
    grind
  have hnn : 0 ≤ sumFinZ (fun i : Fin N => sumFinZ (fun j : Fin N =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) := by
    have hnn_sq : ∀ x : Int, 0 ≤ x * x := by
      intro x; by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have : x * x = (-x) * (-x) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hnn_sum : ∀ {n : Nat} (h : Fin n → Int), (∀ k, 0 ≤ h k) → 0 ≤ sumFinZ h := by
      intro n; induction n with
      | zero => intro _ _; simp [sumFinZ]
      | succ n' ihn =>
        intro h hh; simp only [sumFinZ]
        have h0 := hh ⟨0, Nat.zero_lt_succ n'⟩
        have hr := ihn (fun k => h k.succ) (fun k => hh k.succ)
        omega
    exact hnn_sum _ (fun i => hnn_sum _ (fun j => hnn_sq _))
  omega

/-- Pure-integer 4-term skewed pattern count `Λ_{0,a,b,c}(f₀, f₁, f₂, f₃)` over `ℤ/Nℤ`. -/
def pat4CountZ (N a b c : Nat) (hN : 0 < N) (f0 f1 f2 f3 : Fin N → Int) : Int :=
  sumFinZ (fun x : Fin N => sumFinZ (fun d : Fin N =>
    f0 x *
    f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
    f2 ⟨(x.val + b * d.val) % N, Nat.mod_lt _ hN⟩ *
    f3 ⟨(x.val + c * d.val) % N, Nat.mod_lt _ hN⟩))

/-- Pure-integer Gowers `U³`-norm eighth power over `ℤ/Nℤ`. -/
def gowersU3Z (N : Nat) (hN : 0 < N) (f : Fin N → Int) : Int :=
  sumFinZ (fun x : Fin N => sumFinZ (fun h1 : Fin N => sumFinZ (fun h2 : Fin N => sumFinZ (fun h3 : Fin N =>
    f x *
    f ⟨(x.val + h1.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h2.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h3.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h1.val + h2.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h1.val + h3.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h2.val + h3.val) % N, Nat.mod_lt _ hN⟩ *
    f ⟨(x.val + h1.val + h2.val + h3.val) % N, Nat.mod_lt _ hN⟩))))

/-- Helper: `sumFinZ` bijection over `Fin N`. -/
theorem sumFinZ_bij {N : Nat} (e eInv : Fin N → Fin N)
    (hL : ∀ x, eInv (e x) = x) (hR : ∀ y, e (eInv y) = y) (f : Fin N → Int) :
    sumFinZ (fun x => f (e x)) = sumFinZ f := by
  have hsingleZ : ∀ {K : Nat} (i₀ : Fin K) (c : Int), sumFinZ (fun i : Fin K => if i = i₀ then c else 0) = c := by
    intro K
    induction K with
    | zero => intro i₀; exact Fin.elim0 i₀
    | succ n ih =>
      intro i₀ c
      simp only [sumFinZ]
      cases i₀ using Fin.cases with
      | zero =>
        have hr : sumFinZ (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) = 0 := by
          rw [sumFinZ_congr (g := fun _ => 0) (fun i => by
            have hne : i.succ ≠ (0 : Fin (n + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
            simp [hne]), sumFinZ_zero]
        have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
        rw [h0]; simp [hr]
      | succ j =>
        have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ := fun h =>
          Nat.zero_ne_add_one j.val (congrArg Fin.val h)
        have hr : sumFinZ (fun i : Fin n => if i.succ = j.succ then c else 0) = c := by
          rw [sumFinZ_congr (g := fun i => if i = j then c else 0) (fun i => by
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
              simp [hne, hij])]
          exact ih j c
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), Int.zero_add, hr]
  have hswapZ : ∀ {M K : Nat} (F : Fin M → Fin K → Int),
      sumFinZ (fun i => sumFinZ (fun j => F i j)) = sumFinZ (fun j => sumFinZ (fun i => F i j)) := by
    intro M K; induction M with
    | zero => intro F; simp [sumFinZ, sumFinZ_zero]
    | succ m ihm => intro F; simp only [sumFinZ]; rw [ihm (fun i j => F i.succ j), ← sumFinZ_add]
  have h1 : sumFinZ (fun x => f (e x)) = sumFinZ (fun x => sumFinZ (fun y => if y = e x then f y else 0)) := by
    apply sumFinZ_congr; intro x
    have hc : ∀ y, (if y = e x then f y else 0) = (if y = e x then f (e x) else 0) := by
      intro y; by_cases h : y = e x <;> simp [h]
    rw [sumFinZ_congr hc, hsingleZ (e x) (f (e x))]
  rw [h1, hswapZ]; apply sumFinZ_congr; intro y
  have hc : ∀ x, (if y = e x then f y else 0) = (if x = eInv y then f y else 0) := by
    intro x
    have hiff : y = e x ↔ x = eInv y := ⟨fun h => by rw [h, hL], fun h => by rw [h, hR]⟩
    by_cases hx : x = eInv y
    · have hy := hiff.mpr hx; rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · have hy : y ≠ e x := fun h => hx (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hx)]
  rw [sumFinZ_congr hc, hsingleZ (eInv y) (f y)]

/-- Shift bijection `x ↦ (x + s) % N` on `Fin N` for `sumFinZ`. -/
theorem sumFinZ_shift {N : Nat} (hN : 0 < N) (s : Nat) (f : Fin N → Int) :
    sumFinZ (fun x : Fin N => f ⟨(x.val + s) % N, Nat.mod_lt _ hN⟩) = sumFinZ f := by
  let s' := s % N
  have hs' : s' < N := Nat.mod_lt s hN
  have hcon : ∀ x : Fin N, (x.val + s) % N = (x.val + s') % N := by
    intro x; simp only [s']; rw [Nat.add_mod x.val s N, Nat.add_mod x.val (s % N) N, Nat.mod_mod]
  have hf : ∀ x : Fin N, f ⟨(x.val + s) % N, Nat.mod_lt _ hN⟩ = f ⟨(x.val + s') % N, Nat.mod_lt _ hN⟩ := by
    intro x; congr 1; exact Fin.ext (hcon x)
  rw [sumFinZ_congr hf]
  exact sumFinZ_bij
    (fun x => ⟨(x.val + s') % N, Nat.mod_lt _ hN⟩)
    (fun y => ⟨(y.val + (N - s')) % N, Nat.mod_lt _ hN⟩)
    (fun x => by
      apply Fin.ext; simp only []
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x.val + s' + (N - s') = x.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
    (fun y => by
      apply Fin.ext; simp only []
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : y.val + (N - s') + s' = y.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]) f

/-- Dilation bijection `x ↦ (c * x) % N` on `Fin N` whenever `(c * cInv) % N = 1`. -/
theorem sumFinZ_dilate {N : Nat} (hN : 0 < N) {c cInv : Nat} (hinv : (c * cInv) % N = 1)
    (f : Fin N → Int) :
    sumFinZ (fun x : Fin N => f ⟨(c * x.val) % N, Nat.mod_lt _ hN⟩) = sumFinZ f := by
  exact sumFinZ_bij
    (fun x => ⟨(c * x.val) % N, Nat.mod_lt _ hN⟩)
    (fun y => ⟨(cInv * y.val) % N, Nat.mod_lt _ hN⟩)
    (fun x => by
      apply Fin.ext; simp only []
      rw [mul_mod_right_eq]
      have : cInv * (c * x.val) = (c * cInv) * x.val := by ac_rfl
      rw [this, ← mul_mod_left_eq (c * cInv) x.val N, hinv, Nat.one_mul, Nat.mod_eq_of_lt x.isLt])
    (fun y => by
      apply Fin.ext; simp only []
      rw [mul_mod_right_eq, ← Nat.mul_assoc, ← mul_mod_left_eq (c * cInv) y.val N, hinv,
          Nat.one_mul, Nat.mod_eq_of_lt y.isLt]) f

/-- Helper: `sumFinZ` swap over two finite indices. -/
private theorem sumFinZ_swap2 {M K : Nat} (F : Fin M → Fin K → Int) :
    sumFinZ (fun i => sumFinZ (fun j => F i j)) = sumFinZ (fun j => sumFinZ (fun i => F i j)) := by
  induction M with
  | zero => simp [sumFinZ, sumFinZ_zero]
  | succ m ihm => simp only [sumFinZ]; rw [ihm (fun i j => F i.succ j), ← sumFinZ_add]

private theorem sumFinZ_le_of_le {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    sumFinZ f ≤ sumFinZ g := by
  induction N with
  | zero => simp [sumFinZ]
  | succ n ih =>
    simp only [sumFinZ]
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hr := ih (fun i => h i.succ)
    omega

private theorem sumFinZ_const (N : Nat) (c : Int) :
    sumFinZ (fun _ : Fin N => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumFinZ]
  | succ n ih =>
    simp only [sumFinZ, ih, Int.natCast_add, Int.ofNat_one]
    grind

/-- Double-sum Cauchy–Schwarz: `(∑_{i, j} f(i,j) g(i,j))² ≤ (∑_{i, j} f²) (∑_{i, j} g²)`. -/
private theorem sumFinZ_cauchy_schwarz_2 {M K : Nat} (f g : Fin M → Fin K → Int) :
    (sumFinZ (fun i => sumFinZ (fun j => f i j * g i j))) ^ 2 ≤
      sumFinZ (fun i => sumFinZ (fun j => f i j * f i j)) *
      sumFinZ (fun i => sumFinZ (fun j => g i j * g i j)) := by
  -- Use Lagrange identity on `Fin M × Fin K`!
  have hlagr :
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun i' => sumFinZ (fun j' =>
        (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j))))) =
      2 * (sumFinZ (fun i => sumFinZ (fun j => f i j * f i j)) *
           sumFinZ (fun i => sumFinZ (fun j => g i j * g i j)) -
           (sumFinZ (fun i => sumFinZ (fun j => f i j * g i j))) *
           (sumFinZ (fun i => sumFinZ (fun j => f i j * g i j)))) := by
    have hprod2 : ∀ u v : Fin M → Fin K → Int,
        sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun i' => sumFinZ (fun j' => u i j * v i' j')))) =
        sumFinZ (fun i => sumFinZ (fun j => u i j)) * sumFinZ (fun i' => sumFinZ (fun j' => v i' j')) := by
      intro u v
      have h1 : ∀ i j, sumFinZ (fun i' => sumFinZ (fun j' => u i j * v i' j')) =
          u i j * sumFinZ (fun i' => sumFinZ (fun j' => v i' j')) := by
        intro i j; rw [sumFinZ_congr (fun i' => sumFinZ_mul_left _ _), sumFinZ_mul_left]
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => h1 i j))]
      have h2 : ∀ i, sumFinZ (fun j => u i j * sumFinZ (fun i' => sumFinZ (fun j' => v i' j'))) =
          sumFinZ (fun i' => sumFinZ (fun j' => v i' j')) * sumFinZ (fun j => u i j) := by
        intro i; rw [sumFinZ_congr (fun j => Int.mul_comm _ _), sumFinZ_mul_left]
      rw [sumFinZ_congr h2, sumFinZ_mul_left, Int.mul_comm]
    have hexp : ∀ i j i' j',
        (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j) =
        (f i j * f i j) * (g i' j' * g i' j') + (g i j * g i j) * (f i' j' * f i' j') -
        2 * ((f i j * g i j) * (f i' j' * g i' j')) := fun i j i' j' => by grind
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => hexp i j i' j'))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun i' => sumFinZ_sub _ _)))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_sub _ _))]
    rw [sumFinZ_congr (fun i => sumFinZ_sub _ _), sumFinZ_sub]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun i' => sumFinZ_add _ _)))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_add _ _))]
    rw [sumFinZ_congr (fun i => sumFinZ_add _ _), sumFinZ_add]
    have hT1 := hprod2 (fun i j => f i j * f i j) (fun i' j' => g i' j' * g i' j')
    have hT2 := hprod2 (fun i j => g i j * g i j) (fun i' j' => f i' j' * f i' j')
    have hT3 : sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun i' => sumFinZ (fun j' =>
        2 * ((f i j * g i j) * (f i' j' * g i' j')))))) =
        2 * (sumFinZ (fun i => sumFinZ (fun j => f i j * g i j)) *
             sumFinZ (fun i' => sumFinZ (fun j' => f i' j' * g i' j'))) := by
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun i' => sumFinZ_mul_left 2 _)))]
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_mul_left 2 _))]
      rw [sumFinZ_congr (fun i => sumFinZ_mul_left 2 _), sumFinZ_mul_left]
      congr 1; exact hprod2 (fun i j => f i j * g i j) (fun i' j' => f i' j' * g i' j')
    rw [hT1, hT2, hT3]; grind
  have hnn : 0 ≤ sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun i' => sumFinZ (fun j' =>
      (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j))))) := by
    have hsq : ∀ x : Int, 0 ≤ x * x := fun x => by
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have : x * x = (-x) * (-x) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hsum : ∀ {n : Nat} (h : Fin n → Int), (∀ k, 0 ≤ h k) → 0 ≤ sumFinZ h := by
      intro n; induction n with
      | zero => intro _ _; simp [sumFinZ]
      | succ n' ih => intro h hh; simp only [sumFinZ]; have := hh ⟨0, Nat.zero_lt_succ n'⟩; have := ih (fun k => h k.succ) (fun k => hh k.succ); omega
    exact hsum _ (fun i => hsum _ (fun j => hsum _ (fun i' => hsum _ (fun j' => hsq _))))
  have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
  rw [hpow2]; omega

/-- Triple-sum Cauchy–Schwarz: `(∑_{i,j,k} f g)² ≤ (∑ f²) (∑ g²)`. -/
private theorem sumFinZ_cauchy_schwarz_3 {A B C : Nat} (f g : Fin A → Fin B → Fin C → Int) :
    (sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * g i j k)))) ^ 2 ≤
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * f i j k))) *
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => g i j k * g i j k))) := by
  -- Apply 1D CS on outer `i`, and 2D CS on inner `(j, k)`? Even simpler: combine `(i, j)` into `Fin (A * B)`?
  -- Cleanest 6-line proof: use `2D CS` on `(j, k)` for each `i`, NO: Lagrange on `Fin A` + `2D`:
  -- Actually `sumFinZ (fun i => ∑_j ∑_k f g) ≤ ...` via `x² ≤ a b` needs square roots unless we just write Lagrange
  -- on `A × B × C` directly — OR encode `Fin A × Fin B` as `Fin (A * B)`!
  -- Wait: Lagrange on `f(i,j,k) g(i',j',k') - f(i',j',k') g(i,j,k)` is literally 10 lines with zero index arithmetic!
  -- Even simpler: prove `cs_step`: if `∑_i (S_i)^2 ≤ P_i * Q_i`? No, just use `sumFinZ_cauchy_schwarz` on
  -- `Fin (A * B * C)` or 10-line direct `hprod3`!
  have hprod3 : ∀ u v : Fin A → Fin B → Fin C → Int,
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k =>
        sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => u i j k * v i' j' k')))))) =
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => u i j k))) *
      sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => v i' j' k'))) := by
    intro u v
    have h1 : ∀ i j k, sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => u i j k * v i' j' k'))) =
        u i j k * sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => v i' j' k'))) := by
      intro i j k
      rw [sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => sumFinZ_mul_left _ _)),
          sumFinZ_congr (fun i' => sumFinZ_mul_left _ _), sumFinZ_mul_left]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k => h1 i j k)))]
    have h2 : ∀ i j, sumFinZ (fun k => u i j k * sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => v i' j' k')))) =
        sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => v i' j' k'))) * sumFinZ (fun k => u i j k) := by
      intro i j; rw [sumFinZ_congr (fun k => Int.mul_comm _ _), sumFinZ_mul_left]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => h2 i j)),
        sumFinZ_congr (fun i => sumFinZ_mul_left _ _), sumFinZ_mul_left, Int.mul_comm]
  have hlagr :
      sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k =>
        sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' =>
          (f i j k * g i' j' k' - f i' j' k' * g i j k) * (f i j k * g i' j' k' - f i' j' k' * g i j k))))))) =
      2 * (sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * f i j k))) *
           sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => g i j k * g i j k))) -
           sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * g i j k))) *
           sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * g i j k)))) := by
    have hexp : ∀ i j k i' j' k',
        (f i j k * g i' j' k' - f i' j' k' * g i j k) * (f i j k * g i' j' k' - f i' j' k' * g i j k) =
        (f i j k * f i j k) * (g i' j' k' * g i' j' k') + (g i j k * g i j k) * (f i' j' k' * f i' j' k') -
        2 * ((f i j k * g i j k) * (f i' j' k' * g i' j' k')) := fun _ _ _ _ _ _ => by grind
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
        sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => sumFinZ_congr (fun k' => hexp i j k i' j' k'))))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
        sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => sumFinZ_sub _ _)))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
        sumFinZ_congr (fun i' => sumFinZ_sub _ _))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k => sumFinZ_sub _ _)))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_sub _ _))]
    rw [sumFinZ_congr (fun i => sumFinZ_sub _ _), sumFinZ_sub]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
        sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => sumFinZ_add _ _)))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
        sumFinZ_congr (fun i' => sumFinZ_add _ _))))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k => sumFinZ_add _ _)))]
    rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_add _ _))]
    rw [sumFinZ_congr (fun i => sumFinZ_add _ _), sumFinZ_add]
    have hT1 := hprod3 (fun i j k => f i j k * f i j k) (fun i' j' k' => g i' j' k' * g i' j' k')
    have hT2 := hprod3 (fun i j k => g i j k * g i j k) (fun i' j' k' => f i' j' k' * f i' j' k')
    have hT3 : sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k =>
        sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' =>
          2 * ((f i j k * g i j k) * (f i' j' k' * g i' j' k')))))))) =
        2 * (sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k => f i j k * g i j k))) *
             sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' => f i' j' k' * g i' j' k')))) := by
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
          sumFinZ_congr (fun i' => sumFinZ_congr (fun j' => sumFinZ_mul_left 2 _)))))]
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k =>
          sumFinZ_congr (fun i' => sumFinZ_mul_left 2 _))))]
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_congr (fun k => sumFinZ_mul_left 2 _)))]
      rw [sumFinZ_congr (fun i => sumFinZ_congr (fun j => sumFinZ_mul_left 2 _))]
      rw [sumFinZ_congr (fun i => sumFinZ_mul_left 2 _), sumFinZ_mul_left]
      congr 1; exact hprod3 (fun i j k => f i j k * g i j k) (fun i' j' k' => f i' j' k' * g i' j' k')
    rw [hT1, hT2, hT3]; grind
  have hnn : 0 ≤ sumFinZ (fun i => sumFinZ (fun j => sumFinZ (fun k =>
      sumFinZ (fun i' => sumFinZ (fun j' => sumFinZ (fun k' =>
        (f i j k * g i' j' k' - f i' j' k' * g i j k) * (f i j k * g i' j' k' - f i' j' k' * g i j k))))))) := by
    have hsq : ∀ x : Int, 0 ≤ x * x := fun x => by
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have : x * x = (-x) * (-x) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hsum : ∀ {n : Nat} (h : Fin n → Int), (∀ t, 0 ≤ h t) → 0 ≤ sumFinZ h := by
      intro n; induction n with
      | zero => intro _ _; simp [sumFinZ]
      | succ n' ih => intro h hh; simp only [sumFinZ]; have := hh ⟨0, Nat.zero_lt_succ n'⟩; have := ih (fun t => h t.succ) (fun t => hh t.succ); omega
    exact hsum _ (fun _ => hsum _ (fun _ => hsum _ (fun _ => hsum _ (fun _ => hsum _ (fun _ => hsum _ (fun _ => hsq _))))))
  have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
  rw [hpow2]; omega

/-- Theorem 4.3 (Universal Off-Diagonal Skewed `{0, a, b, c}` Generalized von Neumann `U³`-Control!):
    For EVERY modulus `N ≥ 1`, EVERY 4-term linear pattern `{0, a, b, c}` such that
    `c`, `ca := (c % N + N - a % N) % N`, and `cb := (c % N + N - b % N) % N` are invertible mod `N`,
    EVERY bound `M ≥ 0`, and EVERY FOUR functions `f₀, f₁, f₂, f₃ : Fin N → Int` with `f_i(x)² ≤ M²`:
      `(Λ_{0,a,b,c}(f₀, f₁, f₂, f₃))⁸ ≤ M²⁴ · N¹² · U³(f₃)`! -/
theorem skewed_4term_gvn_all_patterns {N a b c : Nat} (hN : 0 < N)
    {cInv caInv cbInv : Nat}
    (hcInv : (c * cInv) % N = 1)
    (hcaInv : (((c % N + N - a % N) % N) * caInv) % N = 1)
    (hcbInv : (((c % N + N - b % N) % N) * cbInv) % N = 1)
    {M : Int} (hM : 0 ≤ M)
    (f0 f1 f2 f3 : Fin N → Int)
    (hf0 : ∀ x, f0 x * f0 x ≤ M * M)
    (hf1 : ∀ x, f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, f2 x * f2 x ≤ M * M) :
    (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 8 ≤
      (M ^ 24) * ((N : Int) ^ 12) * gowersU3Z N hN f3 := by
  let ba := (b % N + N - a % N) % N
  let ca := (c % N + N - a % N) % N
  let cb := (c % N + N - b % N) % N
  have hmod_cancel : ∀ p q : Nat, (p + (q % N + N - p % N) % N) % N = q % N := by
    intro p q
    have h1 : p % N + (q % N + N - p % N) = q % N + N := by have := Nat.mod_lt p hN; omega
    calc (p + (q % N + N - p % N) % N) % N
        = (p % N + (q % N + N - p % N) % N % N) % N := Nat.add_mod _ _ _
      _ = (p % N + (q % N + N - p % N) % N) % N := by rw [Nat.mod_mod]
      _ = (p % N + (q % N + N - p % N)) % N := by
            rw [Nat.add_mod (p % N) (q % N + N - p % N) N, Nat.mod_mod]
      _ = (q % N + N) % N := by rw [h1]
      _ = q % N := by rw [Nat.add_mod_right, Nat.mod_mod]
  have hmod_add_l : ∀ p q r : Nat, p % N = q % N → (p + r) % N = (q + r) % N := by
    intro p q r h; rw [Nat.add_mod, h, ← Nat.add_mod]
  have h_aba : ∀ x d : Nat, (x + a * d + ba * d) % N = (x + b * d) % N := by
    intro x d
    have hab : (a + ba) % N = b % N := hmod_cancel a b
    have hmul : ((a + ba) * d) % N = (b * d) % N := by
      rw [← mul_mod_left_eq (a + ba) d N, hab, mul_mod_left_eq]
    have hadd : x + a * d + ba * d = x + (a + ba) * d := by grind
    rw [hadd, Nat.add_mod x ((a + ba) * d) N, hmul, ← Nat.add_mod]
  have h_aca : ∀ x d : Nat, (x + a * d + ca * d) % N = (x + c * d) % N := by
    intro x d
    have hac : (a + ca) % N = c % N := hmod_cancel a c
    have hmul : ((a + ca) * d) % N = (c * d) % N := by
      rw [← mul_mod_left_eq (a + ca) d N, hac, mul_mod_left_eq]
    have hadd : x + a * d + ca * d = x + (a + ca) * d := by grind
    rw [hadd, Nat.add_mod x ((a + ca) * d) N, hmul, ← Nat.add_mod]
  have h_bacb : ∀ u d : Nat, (u + ba * d + cb * d) % N = (u + ca * d) % N := by
    intro u d
    have hbc : (ba + cb) % N = ca % N := by
      have ha1 : (a + (ba + cb)) % N = (a + ca) % N := by
        have h1 : (a + (ba + cb)) % N = (a + ba + cb) % N := by congr 1; omega
        rw [h1, hmod_add_l (a + ba) b cb (hmod_cancel a b), hmod_cancel b c, hmod_cancel a c]
      exact mod_add_cancel_right hN (by rw [Nat.add_comm _ a, Nat.add_comm _ a]; exact ha1)
    have hmul : ((ba + cb) * d) % N = (ca * d) % N := by
      rw [← mul_mod_left_eq (ba + cb) d N, hbc, mul_mod_left_eq]
    have hadd : u + ba * d + cb * d = u + (ba + cb) * d := by grind
    rw [hadd, Nat.add_mod u ((ba + cb) * d) N, hmul, ← Nat.add_mod]
  -- Helper: modular shift helper `⟨((u + s) % N + t) % N, _⟩ = ⟨(u + s + t) % N, _⟩`
  have hfin_add : ∀ x y : Nat, x % N = y % N → (⟨x % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨y % N, Nat.mod_lt _ hN⟩ :=
    fun _ _ h => Fin.ext h
  have hmod_step : ∀ u s t : Nat, ((u + s) % N + t) % N = (u + s + t) % N := by
    intro u s t; rw [Nat.add_mod (u + s) t N, Nat.add_mod ((u + s) % N) t N, Nat.mod_mod]
  -- Step 1: Eliminate `f₀` via 1D Cauchy–Schwarz over `x`!
  let S1 : Int :=
    sumFinZ (fun h1 : Fin N => sumFinZ (fun u : Fin N =>
      (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) *
      sumFinZ (fun d : Fin N =>
        f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
        f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)))
  have hStep1 : (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 2 ≤ (M ^ 2 * (N : Int)) * S1 := by
    have hfac : pat4CountZ N a b c hN f0 f1 f2 f3 =
        sumFinZ (fun x : Fin N => f0 x * sumFinZ (fun d : Fin N =>
          f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
          f2 ⟨(x.val + b * d.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(x.val + c * d.val) % N, Nat.mod_lt _ hN⟩)) := by
      unfold pat4CountZ; apply sumFinZ_congr; intro x
      rw [← sumFinZ_mul_left]; apply sumFinZ_congr; intro d; grind
    rw [hfac]
    have hcs := sumFinZ_cauchy_schwarz f0 (fun x => sumFinZ (fun d : Fin N =>
      f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
      f2 ⟨(x.val + b * d.val) % N, Nat.mod_lt _ hN⟩ *
      f3 ⟨(x.val + c * d.val) % N, Nat.mod_lt _ hN⟩))
    have hf0_sum : sumFinZ (fun x : Fin N => f0 x * f0 x) ≤ M ^ 2 * (N : Int) := by
      have h1 := sumFinZ_le_of_le hf0
      rw [sumFinZ_const] at h1
      have : (N : Int) * (M * M) = M ^ 2 * (N : Int) := by simp [Int.pow_succ]; grind
      omega
    have hS1_eq : sumFinZ (fun x : Fin N =>
        (sumFinZ (fun d : Fin N =>
          f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
          f2 ⟨(x.val + b * d.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(x.val + c * d.val) % N, Nat.mod_lt _ hN⟩)) *
        (sumFinZ (fun d' : Fin N =>
          f1 ⟨(x.val + a * d'.val) % N, Nat.mod_lt _ hN⟩ *
          f2 ⟨(x.val + b * d'.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(x.val + c * d'.val) % N, Nat.mod_lt _ hN⟩))) = S1 := by
      -- Expand product of `d` and `d'`, shift `d' = d + h1`, swap `(h1, d, x)`, shift `x → u = x + a d`!
      have hexp : ∀ x : Fin N,
          (sumFinZ (fun d : Fin N =>
            f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + b * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + c * d.val) % N, Nat.mod_lt _ hN⟩)) *
          (sumFinZ (fun d' : Fin N =>
            f1 ⟨(x.val + a * d'.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + b * d'.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + c * d'.val) % N, Nat.mod_lt _ hN⟩)) =
          sumFinZ (fun d : Fin N => sumFinZ (fun h1 : Fin N =>
            f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
            f1 ⟨(x.val + a * d.val + a * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + a * d.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + a * d.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + a * d.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + a * d.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) := by
        intro x
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        apply sumFinZ_congr; intro d
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        rw [← sumFinZ_shift hN d.val]
        apply sumFinZ_congr; intro h1
        have hsd : ∀ s : Nat, (x.val + s * ((h1.val + d.val) % N)) % N = (x.val + s * d.val + s * h1.val) % N := by
          intro s
          rw [Nat.add_mod x.val _ N, mul_mod_right_eq, ← Nat.add_mod]; congr 1; grind
        have h1' : (x.val + a * ((h1.val + d.val) % N)) % N = (x.val + a * d.val + a * h1.val) % N := hsd a
        have h2a : (x.val + b * d.val) % N = (x.val + a * d.val + ba * d.val) % N := (h_aba x.val d.val).symm
        have h2b : (x.val + b * ((h1.val + d.val) % N)) % N = (x.val + a * d.val + ba * d.val + b * h1.val) % N := by
          rw [hsd b, Nat.add_mod (x.val + b * d.val), h2a, ← Nat.add_mod]
        have h3a : (x.val + c * d.val) % N = (x.val + a * d.val + ca * d.val) % N := (h_aca x.val d.val).symm
        have h3b : (x.val + c * ((h1.val + d.val) % N)) % N = (x.val + a * d.val + ca * d.val + c * h1.val) % N := by
          rw [hsd c, Nat.add_mod (x.val + c * d.val), h3a, ← Nat.add_mod]
        rw [hfin_add _ _ h1', hfin_add _ _ h2a, hfin_add _ _ h2b, hfin_add _ _ h3a, hfin_add _ _ h3b]
        grind
      rw [sumFinZ_congr hexp, sumFinZ_swap2]
      have hshift_x : ∀ d : Fin N,
          sumFinZ (fun x : Fin N => sumFinZ (fun h1 : Fin N =>
            f1 ⟨(x.val + a * d.val) % N, Nat.mod_lt _ hN⟩ *
            f1 ⟨(x.val + a * d.val + a * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + a * d.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(x.val + a * d.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + a * d.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(x.val + a * d.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) =
          sumFinZ (fun u : Fin N => sumFinZ (fun h1 : Fin N =>
            f1 u *
            f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) := by
        intro d
        have hsh := sumFinZ_shift hN (a * d.val) (fun u : Fin N => sumFinZ (fun h1 : Fin N =>
            f1 u *
            f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩))
        rw [← hsh]
        apply sumFinZ_congr; intro x; apply sumFinZ_congr; intro h1
        have hm1 : ((x.val + a * d.val) % N + a * h1.val) % N = (x.val + a * d.val + a * h1.val) % N := hmod_step _ _ _
        have hm2 : ((x.val + a * d.val) % N + ba * d.val) % N = (x.val + a * d.val + ba * d.val) % N := hmod_step _ _ _
        have hm3 : ((x.val + a * d.val) % N + ba * d.val + b * h1.val) % N = (x.val + a * d.val + ba * d.val + b * h1.val) % N :=
          hmod_add_l _ _ _ (hmod_step _ _ _)
        have hm4 : ((x.val + a * d.val) % N + ca * d.val) % N = (x.val + a * d.val + ca * d.val) % N := hmod_step _ _ _
        have hm5 : ((x.val + a * d.val) % N + ca * d.val + c * h1.val) % N = (x.val + a * d.val + ca * d.val + c * h1.val) % N :=
          hmod_add_l _ _ _ (hmod_step _ _ _)
        rw [hfin_add _ _ hm1, hfin_add _ _ hm2, hfin_add _ _ hm3, hfin_add _ _ hm4, hfin_add _ _ hm5]
      rw [sumFinZ_congr hshift_x, sumFinZ_congr (fun d => sumFinZ_swap2 _), sumFinZ_swap2]
      apply sumFinZ_congr; intro h1
      rw [sumFinZ_swap2]
      apply sumFinZ_congr; intro u
      rw [← sumFinZ_mul_left]
      apply sumFinZ_congr; intro d; grind
    have hS1_nn : 0 ≤ S1 := by
      rw [← hS1_eq]
      have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
        by_cases hz : 0 ≤ z
        · exact Int.mul_nonneg hz hz
        · have : z * z = (-z) * (-z) := by grind
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      have hsum : ∀ {n : Nat} (h : Fin n → Int), (∀ t, 0 ≤ h t) → 0 ≤ sumFinZ h := by
        intro n; induction n with
        | zero => intro _ _; simp [sumFinZ]
        | succ n' ih => intro h hh; simp only [sumFinZ]; have := hh ⟨0, Nat.zero_lt_succ n'⟩; have := ih (fun t => h t.succ) (fun t => hh t.succ); omega
      exact hsum _ (fun x => hsq _)
    rw [hS1_eq] at hcs
    have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
    rw [hpow2]
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf0_sum hS1_nn)
  -- Step 2: Eliminate `f₁` via 2D Cauchy–Schwarz over `(h1, u)`!
  let S2 : Int :=
    sumFinZ (fun h1 : Fin N => sumFinZ (fun h2 : Fin N => sumFinZ (fun v : Fin N =>
      (f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
       f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
       f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩) *
      sumFinZ (fun d : Fin N =>
        f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩))))
  have hStep2 : S1 ^ 2 ≤ (M ^ 4 * (N : Int) ^ 2) * S2 := by
    have hcs := sumFinZ_cauchy_schwarz_2
      (fun h1 u : Fin N => f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩)
      (fun h1 u : Fin N => sumFinZ (fun d : Fin N =>
        f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
        f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩))
    have hf1_sum : sumFinZ (fun h1 : Fin N => sumFinZ (fun u : Fin N =>
        (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) *
        (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩))) ≤ M ^ 4 * (N : Int) ^ 2 := by
      have hpt : ∀ h1 u : Fin N,
          (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) *
          (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) ≤ (M * M) * (M * M) := by
        intro h1 u
        have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
          by_cases hz : 0 ≤ z
          · exact Int.mul_nonneg hz hz
          · have : z * z = (-z) * (-z) := by grind
            rw [this]; exact Int.mul_nonneg (by omega) (by omega)
        have hre : (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) *
                   (f1 u * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) =
                   (f1 u * f1 u) * (f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩ * f1 ⟨(u.val + a * h1.val) % N, Nat.mod_lt _ hN⟩) := by grind
        rw [hre]
        exact Int.mul_le_mul (hf1 _) (hf1 _) (hsq _) (Int.mul_nonneg hM hM)
      have hs := sumFinZ_le_of_le (fun h1 => sumFinZ_le_of_le (fun u => hpt h1 u))
      rw [sumFinZ_congr (fun _ => sumFinZ_const N _), sumFinZ_const] at hs
      have heq : (N : Int) * ((N : Int) * ((M * M) * (M * M))) = M ^ 4 * (N : Int) ^ 2 := by
        simp [Int.pow_succ]; grind
      omega
    have hS2_eq : sumFinZ (fun h1 : Fin N => sumFinZ (fun u : Fin N =>
        (sumFinZ (fun d : Fin N =>
          f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
          f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) *
        (sumFinZ (fun d' : Fin N =>
          f2 ⟨(u.val + ba * d'.val) % N, Nat.mod_lt _ hN⟩ *
          f2 ⟨(u.val + ba * d'.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(u.val + ca * d'.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(u.val + ca * d'.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)))) = S2 := by
      apply sumFinZ_congr; intro h1
      have hexp : ∀ u : Fin N,
          (sumFinZ (fun d : Fin N =>
            f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) *
          (sumFinZ (fun d' : Fin N =>
            f2 ⟨(u.val + ba * d'.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d'.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d'.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ca * d'.val + c * h1.val) % N, Nat.mod_lt _ hN⟩)) =
          sumFinZ (fun d : Fin N => sumFinZ (fun h2 : Fin N =>
            f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) := by
        intro u
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        apply sumFinZ_congr; intro d
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        rw [← sumFinZ_shift hN d.val]
        apply sumFinZ_congr; intro h2
        have hsd : ∀ s t : Nat, (u.val + s * ((h2.val + d.val) % N) + t) % N = (u.val + s * d.val + t + s * h2.val) % N := by
          intro s t
          have h1 : (u.val + s * ((h2.val + d.val) % N)) % N = (u.val + s * (h2.val + d.val)) % N := by
            rw [Nat.add_mod u.val _ N, mul_mod_right_eq, ← Nat.add_mod]
          rw [hmod_add_l _ _ t h1]
          congr 1; grind
        have e1 : (u.val + ba * ((h2.val + d.val) % N)) % N = (u.val + ba * d.val + ba * h2.val) % N := by
          have := hsd ba 0; simpa using this
        have e2 : (u.val + ba * ((h2.val + d.val) % N) + b * h1.val) % N = (u.val + ba * d.val + b * h1.val + ba * h2.val) % N := hsd ba (b * h1.val)
        have e3 : (u.val + ca * d.val) % N = (u.val + ba * d.val + cb * d.val) % N := (h_bacb u.val d.val).symm
        have e4 : (u.val + ca * d.val + c * h1.val) % N = (u.val + ba * d.val + cb * d.val + c * h1.val) % N := by
          rw [Nat.add_mod (u.val + ca * d.val), e3, ← Nat.add_mod]
        have e5 : (u.val + ca * ((h2.val + d.val) % N)) % N = (u.val + ba * d.val + cb * d.val + ca * h2.val) % N := by
          have := hsd ca 0; simp only [Nat.add_zero] at this
          rw [this, Nat.add_mod (u.val + ca * d.val), e3, ← Nat.add_mod]
        have e6 : (u.val + ca * ((h2.val + d.val) % N) + c * h1.val) % N = (u.val + ba * d.val + cb * d.val + c * h1.val + ca * h2.val) % N := by
          rw [hsd ca (c * h1.val), Nat.add_mod (u.val + ca * d.val + c * h1.val), e4, ← Nat.add_mod]
        rw [hfin_add _ _ e1, hfin_add _ _ e2, hfin_add _ _ e3, hfin_add _ _ e4, hfin_add _ _ e5, hfin_add _ _ e6]
        grind
      rw [sumFinZ_congr hexp, sumFinZ_swap2]
      have hshift_u : ∀ d : Fin N,
          sumFinZ (fun u : Fin N => sumFinZ (fun h2 : Fin N =>
            f2 ⟨(u.val + ba * d.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(u.val + ba * d.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(u.val + ba * d.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) =
          sumFinZ (fun v : Fin N => sumFinZ (fun h2 : Fin N =>
            f2 v *
            f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) := by
        intro d
        have hsh := sumFinZ_shift hN (ba * d.val) (fun v : Fin N => sumFinZ (fun h2 : Fin N =>
            f2 v *
            f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩))
        rw [← hsh]
        apply sumFinZ_congr; intro u; apply sumFinZ_congr; intro h2
        have hms : ∀ p q : Nat, ((u.val + ba * d.val) % N + p + q) % N = (u.val + ba * d.val + p + q) % N :=
          fun p q => hmod_add_l _ _ q (hmod_step _ _ p)
        have hms3 : ∀ p q r : Nat, ((u.val + ba * d.val) % N + p + q + r) % N = (u.val + ba * d.val + p + q + r) % N :=
          fun p q r => hmod_add_l _ _ r (hms p q)
        rw [hfin_add _ _ (hmod_step _ _ _), hfin_add _ _ (hmod_step _ _ _),
            hfin_add _ _ (hms _ _), hfin_add _ _ (hmod_step _ _ _),
            hfin_add _ _ (hms _ _), hfin_add _ _ (hms _ _), hfin_add _ _ (hms3 _ _ _)]
      rw [sumFinZ_congr hshift_u, sumFinZ_congr (fun d => sumFinZ_swap2 _), sumFinZ_swap2]
      apply sumFinZ_congr; intro h2
      rw [sumFinZ_swap2]
      apply sumFinZ_congr; intro v
      rw [← sumFinZ_mul_left]
      apply sumFinZ_congr; intro d; grind
    have hS2_nn : 0 ≤ S2 := by
      rw [← hS2_eq]
      have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
        by_cases hz : 0 ≤ z
        · exact Int.mul_nonneg hz hz
        · have : z * z = (-z) * (-z) := by grind
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      have hsum : ∀ {n : Nat} (h : Fin n → Int), (∀ t, 0 ≤ h t) → 0 ≤ sumFinZ h := by
        intro n; induction n with
        | zero => intro _ _; simp [sumFinZ]
        | succ n' ih => intro h hh; simp only [sumFinZ]; have := hh ⟨0, Nat.zero_lt_succ n'⟩; have := ih (fun t => h t.succ) (fun t => hh t.succ); omega
      exact hsum _ (fun _ => hsum _ (fun _ => hsq _))
    rw [hS2_eq] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf1_sum hS2_nn)
  -- Step 3: Eliminate `f₂` via 3D Cauchy–Schwarz over `(h1, h2, v)`, shift `w = v + cb d`, dilate `h1, h2, h3`!
  have hStep3 : S2 ^ 2 ≤ (M ^ 8 * (N : Int) ^ 4) * gowersU3Z N hN f3 := by
    have hcs := sumFinZ_cauchy_schwarz_3
      (fun h1 h2 v : Fin N =>
        f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
        f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
        f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩)
      (fun h1 h2 v : Fin N => sumFinZ (fun d : Fin N =>
        f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
        f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩))
    have hf2_sum : sumFinZ (fun h1 : Fin N => sumFinZ (fun h2 : Fin N => sumFinZ (fun v : Fin N =>
        (f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
         f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
         f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩) *
        (f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
         f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
         f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩)))) ≤ M ^ 8 * (N : Int) ^ 3 := by
      have hsq4 : ∀ p1 p2 p3 p4 : Int, p1 * p1 ≤ M * M → p2 * p2 ≤ M * M → p3 * p3 ≤ M * M → p4 * p4 ≤ M * M →
          (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4) ≤ ((M * M) * (M * M)) * ((M * M) * (M * M)) := by
        intro p1 p2 p3 p4 h1 h2 h3 h4
        have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
          by_cases hz : 0 ≤ z
          · exact Int.mul_nonneg hz hz
          · have : z * z = (-z) * (-z) := by grind
            rw [this]; exact Int.mul_nonneg (by omega) (by omega)
        have hM2 : 0 ≤ M * M := Int.mul_nonneg hM hM
        have h12 := Int.mul_le_mul h1 h2 (hsq p2) hM2
        have h34 := Int.mul_le_mul h3 h4 (hsq p4) hM2
        have h1234 := Int.mul_le_mul h12 h34 (Int.mul_nonneg (hsq p3) (hsq p4)) (Int.mul_nonneg hM2 hM2)
        have heq : (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4) = ((p1 * p1) * (p2 * p2)) * ((p3 * p3) * (p4 * p4)) := by grind
        rw [heq]; exact h1234
      have hs : sumFinZ (fun h1 : Fin N => sumFinZ (fun h2 : Fin N => sumFinZ (fun v : Fin N =>
          (f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
           f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
           f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩) *
          (f2 v * f2 ⟨(v.val + b * h1.val) % N, Nat.mod_lt _ hN⟩ *
           f2 ⟨(v.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩ *
           f2 ⟨(v.val + b * h1.val + ba * h2.val) % N, Nat.mod_lt _ hN⟩)))) ≤
          sumFinZ (fun _ : Fin N => sumFinZ (fun _ : Fin N => sumFinZ (fun _ : Fin N =>
            ((M * M) * (M * M)) * ((M * M) * (M * M))))) :=
        sumFinZ_le_of_le (fun h1 => sumFinZ_le_of_le (fun h2 => sumFinZ_le_of_le (fun v =>
          hsq4 _ _ _ _ (hf2 _) (hf2 _) (hf2 _) (hf2 _))))
      rw [sumFinZ_congr (fun _ => sumFinZ_congr (fun _ => sumFinZ_const N _)),
          sumFinZ_congr (fun _ => sumFinZ_const N _), sumFinZ_const] at hs
      have heq : (N : Int) * ((N : Int) * ((N : Int) * (((M * M) * (M * M)) * ((M * M) * (M * M))))) =
          M ^ 8 * (N : Int) ^ 3 := by simp [Int.pow_succ]; grind
      omega
    have hU3_eq : sumFinZ (fun h1 : Fin N => sumFinZ (fun h2 : Fin N => sumFinZ (fun v : Fin N =>
        (sumFinZ (fun d : Fin N =>
          f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) *
        (sumFinZ (fun d' : Fin N =>
          f3 ⟨(v.val + cb * d'.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d'.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d'.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
          f3 ⟨(v.val + cb * d'.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩))))) =
        (N : Int) * gowersU3Z N hN f3 := by
      -- For fixed `(h1, h2)`, expand square over `(d, d' = d + h3)`, shift `v → w = v + cb d`, pull out `∑_d 1 = N`!
      have hinner_12 : ∀ h1 h2 : Fin N,
          sumFinZ (fun v : Fin N =>
            (sumFinZ (fun d : Fin N =>
              f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) *
            (sumFinZ (fun d' : Fin N =>
              f3 ⟨(v.val + cb * d'.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩))) =
          (N : Int) * sumFinZ (fun w : Fin N => sumFinZ (fun h3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩)) := by
        intro h1 h2
        have hexp : ∀ v : Fin N,
            (sumFinZ (fun d : Fin N =>
              f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) *
            (sumFinZ (fun d' : Fin N =>
              f3 ⟨(v.val + cb * d'.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d'.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩)) =
            sumFinZ (fun d : Fin N => sumFinZ (fun h3 : Fin N =>
              f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩)) := by
          intro v
          rw [Int.mul_comm, ← sumFinZ_mul_left]; apply sumFinZ_congr; intro d
          rw [Int.mul_comm, ← sumFinZ_mul_left, ← sumFinZ_shift hN d.val]
          apply sumFinZ_congr; intro h3
          have hsd : ∀ t : Nat, (v.val + cb * ((h3.val + d.val) % N) + t) % N = (v.val + cb * d.val + t + cb * h3.val) % N := by
            intro t
            have h1 : (v.val + cb * ((h3.val + d.val) % N)) % N = (v.val + cb * (h3.val + d.val)) % N := by
              rw [Nat.add_mod v.val _ N, mul_mod_right_eq, ← Nat.add_mod]
            rw [hmod_add_l _ _ t h1]
            congr 1; grind
          have e1 : (v.val + cb * ((h3.val + d.val) % N)) % N = (v.val + cb * d.val + cb * h3.val) % N := by
            have := hsd 0; simpa using this
          have e2 := hsd (c * h1.val)
          have e3 := hsd (ca * h2.val)
          have e4 : (v.val + cb * ((h3.val + d.val) % N) + c * h1.val + ca * h2.val) % N =
              (v.val + cb * d.val + c * h1.val + ca * h2.val + cb * h3.val) % N := by
            have := hsd (c * h1.val + ca * h2.val)
            have hL : v.val + cb * ((h3.val + d.val) % N) + c * h1.val + ca * h2.val =
                      v.val + cb * ((h3.val + d.val) % N) + (c * h1.val + ca * h2.val) := by omega
            have hR : v.val + cb * d.val + (c * h1.val + ca * h2.val) + cb * h3.val =
                      v.val + cb * d.val + c * h1.val + ca * h2.val + cb * h3.val := by omega
            rw [hL, this, hR]
          rw [hfin_add _ _ e1, hfin_add _ _ e2, hfin_add _ _ e3, hfin_add _ _ e4]; grind
        rw [sumFinZ_congr hexp, sumFinZ_swap2]
        have hshift_v : ∀ d : Fin N,
            sumFinZ (fun v : Fin N => sumFinZ (fun h3 : Fin N =>
              f3 ⟨(v.val + cb * d.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + ca * h2.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(v.val + cb * d.val + c * h1.val + ca * h2.val + cb * h3.val) % N, Nat.mod_lt _ hN⟩)) =
            sumFinZ (fun w : Fin N => sumFinZ (fun h3 : Fin N =>
              f3 w *
              f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩)) := by
          intro d
          have hsh := sumFinZ_shift hN (cb * d.val) (fun w : Fin N => sumFinZ (fun h3 : Fin N =>
              f3 w *
              f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
              f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩))
          rw [← hsh]
          apply sumFinZ_congr; intro v; apply sumFinZ_congr; intro h3
          have hm1 : ∀ p : Nat, ((v.val + cb * d.val) % N + p % N) % N = (v.val + cb * d.val + p) % N := by
            intro p; rw [Nat.add_mod (v.val + cb * d.val) p N, Nat.add_mod ((v.val + cb * d.val) % N) (p % N) N, Nat.mod_mod, Nat.mod_mod]
          have hm2 : ∀ p q : Nat, ((v.val + cb * d.val) % N + p % N + q % N) % N = (v.val + cb * d.val + p + q) % N := by
            intro p q; rw [Nat.add_mod ((v.val + cb * d.val) % N + p % N), hm1, Nat.mod_mod, ← Nat.add_mod]
          have hm3 : ∀ p q r : Nat, ((v.val + cb * d.val) % N + p % N + q % N + r % N) % N = (v.val + cb * d.val + p + q + r) % N := by
            intro p q r; rw [Nat.add_mod ((v.val + cb * d.val) % N + p % N + q % N), hm2, Nat.mod_mod, ← Nat.add_mod]
          rw [hfin_add _ _ (hm1 _), hfin_add _ _ (hm1 _), hfin_add _ _ (hm1 _),
              hfin_add _ _ (hm2 _ _), hfin_add _ _ (hm2 _ _), hfin_add _ _ (hm2 _ _),
              hfin_add _ _ (hm3 _ _ _)]
        rw [sumFinZ_congr hshift_v, sumFinZ_const]
      rw [sumFinZ_congr (fun h1 => sumFinZ_congr (fun h2 => hinner_12 h1 h2))]
      rw [sumFinZ_congr (fun h1 => sumFinZ_mul_left (N : Int) _), sumFinZ_mul_left]
      congr 1
      -- Apply the three dilations `h3 ↦ cb h3`, `h2 ↦ ca h2`, `h1 ↦ c h1`!
      have hdil3 : ∀ h1 h2 w : Fin N,
          sumFinZ (fun h3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + (cb * h3.val) % N) % N, Nat.mod_lt _ hN⟩) =
          sumFinZ (fun k3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩) := fun h1 h2 w =>
        sumFinZ_dilate hN hcbInv (fun k3 =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩)
      rw [sumFinZ_congr (fun h1 => sumFinZ_congr (fun h2 => sumFinZ_congr (fun w => hdil3 h1 h2 w)))]
      have hdil2 : ∀ h1 : Fin N,
          sumFinZ (fun h2 : Fin N => sumFinZ (fun w : Fin N => sumFinZ (fun k3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + (ca * h2.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩))) =
          sumFinZ (fun k2 : Fin N => sumFinZ (fun w : Fin N => sumFinZ (fun k3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩))) := fun h1 =>
        sumFinZ_dilate hN hcaInv (fun k2 => sumFinZ (fun w => sumFinZ (fun k3 =>
            f3 w *
            f3 ⟨(w.val + (c * h1.val) % N) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + (c * h1.val) % N + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩)))
      rw [sumFinZ_congr hdil2]
      have hdil1 := sumFinZ_dilate hN hcInv (fun k1 : Fin N =>
          sumFinZ (fun k2 : Fin N => sumFinZ (fun w : Fin N => sumFinZ (fun k3 : Fin N =>
            f3 w *
            f3 ⟨(w.val + k1.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k1.val + k2.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k1.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩ *
            f3 ⟨(w.val + k1.val + k2.val + k3.val) % N, Nat.mod_lt _ hN⟩))))
      rw [hdil1]
      -- Move `w` to the outermost sum to match `gowersU3Z`!
      rw [sumFinZ_congr (fun k1 => sumFinZ_swap2 _), sumFinZ_swap2]
      rfl
    have hU3_nn : 0 ≤ (N : Int) * gowersU3Z N hN f3 := by
      rw [← hU3_eq]
      have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
        by_cases hz : 0 ≤ z
        · exact Int.mul_nonneg hz hz
        · have : z * z = (-z) * (-z) := by grind
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      have hsum : ∀ {n : Nat} (h : Fin n → Int), (∀ t, 0 ≤ h t) → 0 ≤ sumFinZ h := by
        intro n; induction n with
        | zero => intro _ _; simp [sumFinZ]
        | succ n' ih => intro h hh; simp only [sumFinZ]; have := hh ⟨0, Nat.zero_lt_succ n'⟩; have := ih (fun t => h t.succ) (fun t => hh t.succ); omega
      exact hsum _ (fun _ => hsum _ (fun _ => hsum _ (fun _ => hsq _)))
    rw [hU3_eq] at hcs
    have hcomb := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf2_sum hU3_nn)
    have hrhs : (M ^ 8 * (N : Int) ^ 3) * ((N : Int) * gowersU3Z N hN f3) =
        (M ^ 8 * (N : Int) ^ 4) * gowersU3Z N hN f3 := by simp [Int.pow_succ]; grind
    exact Int.le_trans hcomb (hrhs ▸ Int.le_refl _)
  -- Chain Step 1 → Step 2 → Step 3!
  have hsq_mono : ∀ x y : Int, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := by
    intro x y hx hxy
    have : x ^ 2 = x * x := by simp [Int.pow_succ]
    have : y ^ 2 = y * y := by simp [Int.pow_succ]
    rw [‹x ^ 2 = x * x›, ‹y ^ 2 = y * y›]
    exact Int.mul_le_mul hxy hxy hx (by omega)
  have hpow_nn : ∀ (z : Int) (k : Nat), 0 ≤ z → 0 ≤ z ^ k := by
    intro z k hz; induction k with
    | zero => simp
    | succ k' ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hz
  have hsq_nn : ∀ z : Int, 0 ≤ z ^ 2 := fun z => by
    rw [show z ^ 2 = z * z by simp [Int.pow_succ]]
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · have : z * z = (-z) * (-z) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hL4 : (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 4 ≤ (M ^ 8 * (N : Int) ^ 4) * S2 := by
    have h1 := hsq_mono _ _ (hsq_nn _) hStep1
    have h1L : ((pat4CountZ N a b c hN f0 f1 f2 f3) ^ 2) ^ 2 = (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 4 := by
      simp [Int.pow_succ]; grind
    have h1R : ((M ^ 2 * (N : Int)) * S1) ^ 2 = (M ^ 4 * (N : Int) ^ 2) * S1 ^ 2 := by
      simp [Int.pow_succ]; grind
    rw [h1L, h1R] at h1
    have h2 := Int.mul_le_mul_of_nonneg_left hStep2 (Int.mul_nonneg (hpow_nn M 4 hM) (hpow_nn (N : Int) 2 (by omega)))
    have h3 : (M ^ 4 * (N : Int) ^ 2) * ((M ^ 4 * (N : Int) ^ 2) * S2) = (M ^ 8 * (N : Int) ^ 4) * S2 := by
      simp [Int.pow_succ]; grind
    omega
  have hL8 : (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 8 ≤
      (M ^ 24) * ((N : Int) ^ 12) * gowersU3Z N hN f3 := by
    have h4_nn : 0 ≤ (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 4 := by
      have : (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 4 = ((pat4CountZ N a b c hN f0 f1 f2 f3) ^ 2) ^ 2 := by
        simp [Int.pow_succ]; grind
      rw [this]; exact hsq_nn _
    have h1 := hsq_mono _ _ h4_nn hL4
    have h1L : ((pat4CountZ N a b c hN f0 f1 f2 f3) ^ 4) ^ 2 = (pat4CountZ N a b c hN f0 f1 f2 f3) ^ 8 := by
      simp [Int.pow_succ]; grind
    have h1R : ((M ^ 8 * (N : Int) ^ 4) * S2) ^ 2 = (M ^ 16 * (N : Int) ^ 8) * S2 ^ 2 := by
      simp [Int.pow_succ]; grind
    rw [h1L, h1R] at h1
    have h2 := Int.mul_le_mul_of_nonneg_left hStep3 (Int.mul_nonneg (hpow_nn M 16 hM) (hpow_nn (N : Int) 8 (by omega)))
    have h3 : (M ^ 16 * (N : Int) ^ 8) * ((M ^ 8 * (N : Int) ^ 4) * gowersU3Z N hN f3) =
        (M ^ 24) * ((N : Int) ^ 12) * gowersU3Z N hN f3 := by
      simp [Int.pow_succ]; grind
    exact Int.le_trans h1 (h3 ▸ h2)
  exact hL8

/-- Corollary 4.3b (Skewed `{0, 1, 2, 4}` Generalized von Neumann `U³`-Control for EVERY `N` coprime to `6`,
    including EVERY prime `p ≥ 5`!):
    `(Λ_{0,1,2,4}(f₀, f₁, f₂, f₃))⁸ ≤ M²⁴ · N¹² · U³(f₃)`! -/
theorem skewed_0124_gvn_coprime6 {N : Nat} (hN5 : 5 ≤ N) (hodd : N % 2 = 1) (hndiv3 : N % 3 ≠ 0)
    {M : Int} (hM : 0 ≤ M)
    (f0 f1 f2 f3 : Fin N → Int)
    (hf0 : ∀ x, f0 x * f0 x ≤ M * M)
    (hf1 : ∀ x, f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, f2 x * f2 x ≤ M * M) :
    (pat4CountZ N 1 2 4 (by omega) f0 f1 f2 f3) ^ 8 ≤
      (M ^ 24) * ((N : Int) ^ 12) * gowersU3Z N (by omega) f3 := by
  -- Construct explicit modular inverses of 2, 3, 4 modulo `N`!
  let inv2 := (N + 1) / 2
  have h2inv : (2 * inv2) % N = 1 := by
    have h1 : 2 * inv2 = N + 1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let inv4 := (inv2 * inv2) % N
  have h4inv : (4 * inv4) % N = 1 := by
    simp only [inv4]
    rw [mul_mod_right_eq]
    have h1 : 4 * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by grind
    rw [h1, Nat.mul_mod, h2inv, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  let inv3 := if N % 3 = 1 then (2 * N + 1) / 3 else (N + 1) / 3
  have h3inv : (3 * inv3) % N = 1 := by
    by_cases h1 : N % 3 = 1
    · simp only [inv3, h1, ↓reduceIte]
      have hmul : 3 * ((2 * N + 1) / 3) = 2 * N + 1 := by omega
      rw [hmul]
      have : (2 * N + 1) % N = (1 + N * 2) % N := by congr 1; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have h2 : N % 3 = 2 := by omega
      simp only [inv3, h1, ↓reduceIte]
      have hmul : 3 * ((N + 1) / 3) = N + 1 := by omega
      rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hca_eq : (4 % N + N - 1 % N) % N = 3 := by
    rw [Nat.mod_eq_of_lt (by omega : 4 < N), Nat.mod_eq_of_lt (by omega : 1 < N)]
    have : 4 + N - 1 = 3 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hcb_eq : (4 % N + N - 2 % N) % N = 2 := by
    rw [Nat.mod_eq_of_lt (by omega : 4 < N), Nat.mod_eq_of_lt (by omega : 2 < N)]
    have : 4 + N - 2 = 2 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact skewed_4term_gvn_all_patterns (by omega) h4inv
    (by rw [hca_eq]; exact h3inv) (by rw [hcb_eq]; exact h2inv)
    hM f0 f1 f2 f3 hf0 hf1 hf2

/-! ### 4. Theorem 4.4: Constant-Density Off-Diagonal 4-AP Counterexamples (`B04`) -/

/-- Theorem 4.4a (Off-Diagonal Half-Density Counterexample on `(ℤ/6ℤ)^n`):
    For EVERY dimension `n ≥ 1`, there exist FOUR subsets `A₀, A₁, A₂, A₃ ⊆ (ℤ/6ℤ)^n`,
    EACH of exact cardinality `3 · 6^(n - 1)` (density EXACTLY `1/2`!), containing ZERO
    4-APs `(x, x+d, x+2d, x+3d) ∈ A₀ × A₁ × A₂ × A₃` (even `d = 0` is excluded)! -/
def offDiagZ6 (slot : Nat) {n : Nat} (hn : 1 ≤ n) (x : Fin n → Fin 6) : Bool :=
  let c0 := (x ⟨0, by omega⟩).val % 2
  if slot == 1 then c0 == 1 else c0 == 0

theorem offdiag_z6n_half_density_zero_4ap {n : Nat} (hn : 1 ≤ n) :
    (∀ slot : Nat,
      sumVecN 6 n (fun x => if offDiagZ6 slot hn x then 1 else 0) = 3 * 6 ^ (n - 1)) ∧
    (∀ (x d : Fin n → Fin 6),
      ¬(offDiagZ6 0 hn x = true ∧
        offDiagZ6 1 hn (vecAddFp (by omega : 0 < 6) x d) = true ∧
        offDiagZ6 2 hn (vecAddFp (by omega : 0 < 6) x (vecSmulFp (by omega : 0 < 6) 2 d)) = true ∧
        offDiagZ6 3 hn (vecAddFp (by omega : 0 < 6) x (vecSmulFp (by omega : 0 < 6) 3 d)) = true)) := by
  constructor
  · intro slot
    cases n with
    | zero => omega
    | succ n' =>
      simp only [sumVecN, Nat.add_sub_cancel]
      have hinner : ∀ a : Fin 6,
          sumVecN 6 n' (fun v => if offDiagZ6 slot (by omega) (vecCons a v) then 1 else 0) =
          (if (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) then 6 ^ n' else 0) := by
        intro a
        have hconst : ∀ v : Fin n' → Fin 6,
            (if offDiagZ6 slot (by omega) (vecCons a v) then 1 else 0) =
            (if (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) then 1 else 0) := by
          intro v; unfold offDiagZ6; rw [vecCons_zero]
        rw [sumVecN_congr hconst, sumVecN_const]
        cases (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) <;> simp
      have hmul_out : ∀ a : Fin 6,
          (if (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) then 6 ^ n' else 0) =
          (if (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) then 1 else 0) * 6 ^ n' := by
        intro a; cases (if slot == 1 then a.val % 2 == 1 else a.val % 2 == 0) <;> simp
      rw [sumFinN_congr hinner, sumFinN_congr hmul_out, sumFinN_mul_right]
      by_cases hs : slot == 1
      · have h3 : sumFinN (fun a : Fin 6 => if a.val % 2 == 1 then 1 else 0) = 3 := by decide
        simp only [hs, ↓reduceIte, h3]
      · have h3 : sumFinN (fun a : Fin 6 => if a.val % 2 == 0 then 1 else 0) = 3 := by decide
        simp only [hs, Bool.false_eq_true, ↓reduceIte, h3]
  · intro x d ⟨h0, h1, _, h3⟩
    unfold offDiagZ6 at h0 h1 h3
    unfold vecAddFp at h1 h3
    unfold vecSmulFp at h3
    simp only [beq_iff_eq] at h0 h1 h3
    have h0v : (x ⟨0, by omega⟩).val % 2 = 0 := by simpa using h0
    have h1v : ((x ⟨0, by omega⟩).val + (d ⟨0, by omega⟩).val) % 6 % 2 = 1 := by simpa using h1
    have h3v : ((x ⟨0, by omega⟩).val + 3 * (d ⟨0, by omega⟩).val % 6) % 6 % 2 = 0 := by simpa using h3
    have hxlt := (x ⟨0, by omega⟩).isLt
    have hdlt := (d ⟨0, by omega⟩).isLt
    omega

/-- Theorem 4.4b (Off-Diagonal Constant-Density Counterexample on `F_p^n` for ALL `p ≥ 6, n ≥ 1`!):
    Let `L = p / 6 ≥ 1` (so `L / p → 1/6`). Define FOUR subsets `A₀, A₁, A₂, A₃ ⊆ F_p^n`:
      `A₀ = A₁ = {x : x₀ < L}`,  `A₂ = F_p^n`,  `A₃ = {x : 3L ≤ x₀ < p - 2L}`.
    Then EVERY `A_i` has density `≥ L / p` (`|A₀| = |A₁| = L·p^{n-1}`, `|A₂| = p^n`,
    `|A₃| = (p - 5L)·p^{n-1} ≥ L·p^{n-1}`), AND there are ZERO 4-APs in `A₀ × A₁ × A₂ × A₃`! -/
def offDiagFpA01 (p : Nat) {n : Nat} (hn : 1 ≤ n) (x : Fin n → Fin p) : Bool :=
  decide ((x ⟨0, by omega⟩).val < p / 6)

def offDiagFpA3 (p : Nat) {n : Nat} (hn : 1 ≤ n) (x : Fin n → Fin p) : Bool :=
  decide (3 * (p / 6) ≤ (x ⟨0, by omega⟩).val ∧ (x ⟨0, by omega⟩).val < p - 2 * (p / 6))

theorem offdiag_fpn_const_density_zero_4ap {p n : Nat} (hp6 : 6 ≤ p) (hn : 1 ≤ n) :
    let L := p / 6
    (sumVecN p n (fun x => if offDiagFpA01 p hn x then 1 else 0) = L * p ^ (n - 1)) ∧
    (sumVecN p n (fun x => if offDiagFpA3 p hn x then 1 else 0) = (p - 5 * L) * p ^ (n - 1)) ∧
    (L ≤ p - 5 * L) ∧
    (∀ (x d : Fin n → Fin p),
      ¬(offDiagFpA01 p hn x = true ∧
        offDiagFpA01 p hn (vecAddFp (by omega : 0 < p) x d) = true ∧
        offDiagFpA3 p hn (vecAddFp (by omega : 0 < p) x (vecSmulFp (by omega : 0 < p) 3 d)) = true)) := by
  have hp_pos : 0 < p := by omega
  let L := p / 6
  have h6L : 6 * L ≤ p := by omega
  -- Helper: count of `a : Fin p` with `lo ≤ a.val ∧ a.val < hi` equals `hi - lo` when `lo ≤ hi ≤ p`!
  have hcount_ivl : ∀ lo hi : Nat, lo ≤ hi → hi ≤ p →
      sumFinN (fun a : Fin p => if lo ≤ a.val ∧ a.val < hi then 1 else 0) = hi - lo := by
    intro lo hi hle hhi
    -- Induction on `hi - lo`? Even simpler: prove on `Fin m` by induction on `m`!
    have hgen : ∀ m : Nat, ∀ a b : Nat, a ≤ b → b ≤ m →
        sumFinN (fun x : Fin m => if a ≤ x.val ∧ x.val < b then 1 else 0) = b - a := by
      intro m; induction m with
      | zero => intro a b hab hbm; simp [sumFinN]; omega
      | succ m' ihm =>
        intro a b hab hbm
        simp only [sumFinN, Fin.val_succ]
        by_cases ha0 : a = 0
        · subst ha0
          by_cases hb0 : b = 0
          · subst hb0
            have hz : ∀ x : Fin m', (if 0 ≤ x.val + 1 ∧ x.val + 1 < 0 then 1 else 0) = 0 := by intro x; simp
            rw [sumFinN_congr hz, sumFinN_const]; simp
          · have hrest : sumFinN (fun x : Fin m' => if 0 ≤ x.val + 1 ∧ x.val + 1 < b then 1 else 0) =
                sumFinN (fun x : Fin m' => if 0 ≤ x.val ∧ x.val < b - 1 then 1 else 0) := by
              apply sumFinN_congr; intro x
              by_cases hx : x.val < b - 1
              · have h1 : 0 ≤ x.val + 1 ∧ x.val + 1 < b := by omega
                have h2 : 0 ≤ x.val ∧ x.val < b - 1 := by omega
                rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
              · have h1 : ¬(0 ≤ x.val + 1 ∧ x.val + 1 < b) := by omega
                have h2 : ¬(0 ≤ x.val ∧ x.val < b - 1) := by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
            rw [hrest, ihm 0 (b - 1) (by omega) (by omega)]
            have h0c : 0 ≤ (0 : Nat) ∧ (0 : Nat) < b := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true h0c)]; omega
        · have h0f : ¬(a ≤ 0 ∧ 0 < b) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0f), Nat.zero_add]
          have hrest : sumFinN (fun x : Fin m' => if a ≤ x.val + 1 ∧ x.val + 1 < b then 1 else 0) =
              sumFinN (fun x : Fin m' => if a - 1 ≤ x.val ∧ x.val < b - 1 then 1 else 0) := by
            apply sumFinN_congr; intro x
            by_cases hx : a - 1 ≤ x.val ∧ x.val < b - 1
            · have h1 : a ≤ x.val + 1 ∧ x.val + 1 < b := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true hx)]
            · have h1 : ¬(a ≤ x.val + 1 ∧ x.val + 1 < b) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hx)]
          rw [hrest, ihm (a - 1) (b - 1) (by omega) (by omega)]; omega
    exact hgen p lo hi hle hhi
  refine ⟨?_, ?_, by omega, ?_⟩
  · cases n with
    | zero => omega
    | succ n' =>
      simp only [sumVecN, Nat.add_sub_cancel]
      have hin : ∀ a : Fin p,
          sumVecN p n' (fun v => if offDiagFpA01 p (by omega) (vecCons a v) then 1 else 0) =
          p ^ n' * (if 0 ≤ a.val ∧ a.val < L then 1 else 0) := by
        intro a
        have hc : ∀ v : Fin n' → Fin p,
            (if offDiagFpA01 p (by omega) (vecCons a v) then 1 else 0) =
            (if 0 ≤ a.val ∧ a.val < L then 1 else 0) := by
          intro v; unfold offDiagFpA01; rw [vecCons_zero]
          by_cases h : a.val < L
          · simp [h, L]
          · simp [h, L]
        rw [sumVecN_congr hc, sumVecN_const]
      rw [sumFinN_congr hin, sumFinN_mul_left, hcount_ivl 0 L (by omega) (by omega)]
      rw [Nat.sub_zero, Nat.mul_comm]
  · cases n with
    | zero => omega
    | succ n' =>
      simp only [sumVecN, Nat.add_sub_cancel]
      have hin : ∀ a : Fin p,
          sumVecN p n' (fun v => if offDiagFpA3 p (by omega) (vecCons a v) then 1 else 0) =
          p ^ n' * (if 3 * L ≤ a.val ∧ a.val < p - 2 * L then 1 else 0) := by
        intro a
        have hc : ∀ v : Fin n' → Fin p,
            (if offDiagFpA3 p (by omega) (vecCons a v) then 1 else 0) =
            (if 3 * L ≤ a.val ∧ a.val < p - 2 * L then 1 else 0) := by
          intro v; unfold offDiagFpA3; rw [vecCons_zero]
          by_cases h : 3 * L ≤ a.val ∧ a.val < p - 2 * L <;> simp [h, L]
        rw [sumVecN_congr hc, sumVecN_const]
      rw [sumFinN_congr hin, sumFinN_mul_left, hcount_ivl (3 * L) (p - 2 * L) (by omega) (by omega)]
      have hsub : p - 2 * L - 3 * L = p - 5 * L := by omega
      rw [hsub, Nat.mul_comm]
  · intro x d ⟨h0, h1, h3⟩
    unfold offDiagFpA01 at h0 h1
    unfold offDiagFpA3 at h3
    unfold vecAddFp at h1 h3
    unfold vecSmulFp at h3
    simp only [decide_eq_true_eq] at h0 h1 h3
    -- Let `a = x₀ < L` and `b = (x₀ + d₀) % p < L`.
    -- Then `x₀ + 3 d₀ ≡ 3 b - 2 a (mod p)`, which lies in `[0, 3L - 3] ∪ [p - 2L + 2, p - 1]` — disjoint from `[3L, p - 2L)`!
    let a := (x ⟨0, by omega⟩).val
    let dv := (d ⟨0, by omega⟩).val
    let b := (a + dv) % p
    let c := (a + (3 * dv) % p) % p
    have ha : a < L := h0
    have hb : b < L := h1
    have hc1 : 3 * L ≤ c := h3.1
    have hc2 : c < p - 2 * L := h3.2
    -- Exact identity: `(c + 2 * a) % p = (3 * b) % p`!
    have hident : (c + 2 * a) % p = (3 * b) % p := by
      have hL : (c + 2 * a) % p = (3 * a + 3 * dv) % p := by
        simp only [c]
        have h1 : (a + (3 * dv) % p) % p = (a + 3 * dv) % p := by
          rw [Nat.add_mod a ((3 * dv) % p) p, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((a + (3 * dv) % p) % p) (2 * a) p, Nat.mod_mod, h1, ← Nat.add_mod]
        congr 1; omega
      have hR : (3 * b) % p = (3 * a + 3 * dv) % p := by
        simp only [b]
        rw [mul_mod_right_eq 3 (a + dv) p, Nat.mul_add]
      rw [hL, hR]
    -- Since `c + 2a < (p - 2L) + 2L = p` AND `3b < 3L < p`, BOTH sides are `< p`, so `c + 2a = 3b`!
    have hlt1 : c + 2 * a < p := by omega
    have hlt2 : 3 * b < p := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hident
    omega

end NormVarieties.SkewedAndOffDiagonal