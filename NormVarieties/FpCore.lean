/-
  NormVarieties/FpCore.lean
  Zero-Mathlib Lean 4.36.0 foundations:
  - Constructive primality, Euclid's lemma, and modular inverses
  - Finite sums over `Fin N` (`sumFinN`, `sumFinZ`), swap, bijection reindexing,
    Markov/pigeonhole, and discrete Cauchy-Schwarz
  - Prime-field `Fin p` vector space arithmetic (`dotFp`) and exact linear/hyperbolic
    solution counts over `Fin m → Fin p`
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

namespace NormVarieties.FpCore

/-- Elementary primality predicate over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_ge2 {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

/-- Modular arithmetic helper: `((a % p) + (b % p)) % p = c % p` iff `a % p = (c % p + p - b % p) % p`. -/
theorem mod_add_eq_iff {p a b c : Nat} (hp : 0 < p) :
    (a + b) % p = c % p ↔ a % p = (c % p + p - b % p) % p := by
  have ha : a % p < p := Nat.mod_lt a hp
  have hb : b % p < p := Nat.mod_lt b hp
  have hc : c % p < p := Nat.mod_lt c hp
  rw [Nat.add_mod a b p]
  constructor
  · intro h
    by_cases h1 : a % p + b % p < p
    · rw [Nat.mod_eq_of_lt h1] at h
      have h2 : c % p + p - b % p = a % p + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have hlt2 : a % p + b % p - p < p := by omega
      have hsub : (a % p + b % p) % p = a % p + b % p - p := by
        have h1' : p ≤ a % p + b % p := by omega
        have heq : a % p + b % p = (a % p + b % p - p) + p := (Nat.sub_add_cancel h1').symm
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      rw [hsub] at h
      have h2 : c % p + p - b % p = a % p := by omega
      rw [h2, Nat.mod_eq_of_lt ha]
  · intro h
    rw [h]
    by_cases hcb : b % p ≤ c % p
    · have h1 : c % p + p - b % p = (c % p - b % p) + p := by omega
      have hlt : c % p - b % p < p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : c % p - b % p + b % p = c % p := by omega
      rw [h2, Nat.mod_eq_of_lt hc]
    · have hlt : c % p + p - b % p < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : c % p + p - b % p + b % p = c % p + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-- Modular cancellation on the right: `(a + c) % p = (b + c) % p → a % p = b % p`. -/
theorem mod_add_cancel_right {p a b c : Nat} (hp : 0 < p)
    (h : (a + c) % p = (b + c) % p) : a % p = b % p := by
  have h1 := (mod_add_eq_iff hp).mp h
  have h2 := (mod_add_eq_iff hp).mp (rfl : (b + c) % p = (b + c) % p)
  rw [h1, ← h2]

theorem mul_mod_left_eq (a b p : Nat) : ((a % p) * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_right_eq (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Every `a` with `0 < a < p` is coprime to prime `p`. -/
theorem coprime_of_prime_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.Coprime a p := by
  rw [Nat.Coprime]
  have hdvd_a : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  have hdvd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hg_pos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left p ha0
  have hg_le_a : Nat.gcd a p ≤ a := Nat.le_of_dvd ha0 hdvd_a
  have hg_lt_p : Nat.gcd a p < p := Nat.lt_of_le_of_lt hg_le_a hap
  by_cases h1 : Nat.gcd a p = 1
  · exact h1
  · exfalso
    have hge2 : 2 ≤ Nat.gcd a p := by omega
    have hmod : p % Nat.gcd a p = 0 := Nat.mod_eq_zero_of_dvd hdvd_p
    exact hp.2 (Nat.gcd a p) hge2 hg_lt_p hmod

/-- Euclid's lemma for `IsPrime`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hmod_pos : 0 < a % p := by
      have hne : a % p ≠ 0 := fun h0 => ha (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hmod_lt : a % p < p := Nat.mod_lt a (isPrime_pos hp)
    have hcop_mod : Nat.Coprime (a % p) p := coprime_of_prime_lt hp hmod_pos hmod_lt
    have hcop : Nat.Coprime p a := by
      have h1 : Nat.gcd a p = Nat.gcd (a % p) p := by
        rw [Nat.gcd_comm a p, Nat.gcd_rec p a, Nat.gcd_comm]
      rw [Nat.Coprime, Nat.gcd_comm, h1]
      exact hcop_mod
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_mod_mul_eq_zero {p a b : Nat} (hp : IsPrime p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases prime_dvd_mul hp hd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

private theorem sub_mod_zero_of_mod_eq {N u v : Nat} (huv : u ≤ v) (heq : u % N = v % N) :
    (v - u) % N = 0 := by
  have hdv : v = N * (v / N) + v % N := (Nat.div_add_mod v N).symm
  have hdu : u = N * (u / N) + u % N := (Nat.div_add_mod u N).symm
  have hsub : v - u = N * (v / N - u / N) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hsub, Nat.mul_mod_right]

private theorem nodup_sublist_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | hd :: tl, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hhd_mem : hd ∈ ys := hsub hd (List.mem_cons_self ..)
    have hsub_tl : ∀ z ∈ tl, z ∈ ys.erase hd := by
      intro z hz
      have hne : z ≠ hd := fun heq => hnd.1 (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem hd hz))
    have hih := nodup_sublist_length_le tl (ys.erase hd) hnd.2 hsub_tl
    have herase : (ys.erase hd).length = ys.length - 1 := List.length_erase_of_mem hhd_mem
    have hpos : 0 < ys.length := List.length_pos_of_mem hhd_mem
    simp only [List.length_cons]
    omega

/-- Constructive modular inverse for coprime `a` modulo `N > 0`. -/
theorem exists_mod_inv {N a : Nat} (hN : 0 < N) (hcop : Nat.Coprime a N) :
    ∃ inv : Nat, inv < N ∧ (a * inv) % N = 1 % N := by
  let f : Fin N → Fin N := fun k => ⟨(a * k.val) % N, Nat.mod_lt _ hN⟩
  have hinj : ∀ x y : Fin N, f x = f y → x = y := by
    intro x y hxy
    have hmod : (a * x.val) % N = (a * y.val) % N := congrArg Fin.val hxy
    apply Fin.ext
    by_cases hle : x.val ≤ y.val
    · have hsub : (a * y.val - a * x.val) % N = 0 :=
        sub_mod_zero_of_mod_eq (Nat.mul_le_mul_left a hle) hmod
      rw [← Nat.mul_sub_left_distrib] at hsub
      have hdvd : N ∣ y.val - x.val := hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
      have hlt : y.val - x.val < N := by omega
      rcases hdvd with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : N ≤ N * (k' + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos k')
        omega
    · have hle' : y.val ≤ x.val := by omega
      have hsub : (a * x.val - a * y.val) % N = 0 :=
        sub_mod_zero_of_mod_eq (Nat.mul_le_mul_left a hle') hmod.symm
      rw [← Nat.mul_sub_left_distrib] at hsub
      have hdvd : N ∣ x.val - y.val := hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
      have hlt : x.val - y.val < N := by omega
      rcases hdvd with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : N ≤ N * (k' + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos k')
        omega
  have hnodup_img : ((List.finRange N).map f).Nodup :=
    List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) (List.nodup_finRange N)
  have hlen : ((List.finRange N).map f).length = N := by simp [List.length_finRange]
  let target : Fin N := ⟨1 % N, Nat.mod_lt _ hN⟩
  have hmem : target ∈ (List.finRange N).map f := by
    by_cases hm : target ∈ (List.finRange N).map f
    · exact hm
    · exfalso
      have hnd : (target :: (List.finRange N).map f).Nodup := List.nodup_cons.mpr ⟨hm, hnodup_img⟩
      have hsub : ∀ z ∈ target :: (List.finRange N).map f, z ∈ List.finRange N :=
        fun z _ => List.mem_finRange z
      have hc := nodup_sublist_length_le _ _ hnd hsub
      simp only [List.length_cons, hlen, List.length_finRange] at hc
      omega
  rw [List.mem_map] at hmem
  rcases hmem with ⟨x, _, hx⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

/-- Prime field inverse for nonzero `a` modulo prime `p`. -/
theorem exists_fp_inv {p : Nat} (hp : IsPrime p) {a : Nat} (ha0 : a % p ≠ 0) :
    ∃ inv : Nat, inv < p ∧ (a * inv) % p = 1 := by
  have hp_pos : 0 < p := isPrime_pos hp
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  have hcop : Nat.Coprime (a % p) p :=
    coprime_of_prime_lt hp (by omega) (Nat.mod_lt a hp_pos)
  rcases exists_mod_inv hp_pos hcop with ⟨inv, hinv, hmul⟩
  refine ⟨inv, hinv, ?_⟩
  rw [h1mod] at hmul
  rw [← mul_mod_left_eq a inv p, hmul]

/-! ### Finite Sums over `Fin N` -/

/-- Sum over `Fin N` into `Nat`. -/
def sumFinN : ∀ {N : Nat}, (Fin N → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinN (fun i => f i.succ)

/-- Sum over `Fin N` into `Int`. -/
def sumFinZ : ∀ {N : Nat}, (Fin N → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinZ (fun i => f i.succ)

/-- Count of elements in `Fin N` satisfying a Boolean predicate. -/
def countFin {N : Nat} (P : Fin N → Bool) : Nat :=
  sumFinN (fun i => if P i then 1 else 0)

theorem sumFinN_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    sumFinN f = sumFinN g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinN, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => h i.succ)]

theorem sumFinN_zero (N : Nat) : sumFinN (fun _ : Fin N => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFinN, ih]

theorem sumFinN_const (N c : Nat) : sumFinN (fun _ : Fin N => c) = N * c := by
  induction N with
  | zero => simp [sumFinN]
  | succ n ih =>
    simp only [sumFinN, ih, Nat.succ_mul]
    omega

theorem sumFinN_add {N : Nat} (f g : Fin N → Nat) :
    sumFinN (fun i => f i + g i) = sumFinN f + sumFinN g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinN, ih]
    omega

theorem sumFinN_mul_left {N : Nat} (c : Nat) (f : Fin N → Nat) :
    sumFinN (fun i => c * f i) = c * sumFinN f := by
  induction N with
  | zero => simp [sumFinN]
  | succ n ih =>
    simp only [sumFinN, ih, Nat.mul_add]

theorem sumFinN_mul_right {N : Nat} (f : Fin N → Nat) (c : Nat) :
    sumFinN (fun i => f i * c) = sumFinN f * c := by
  induction N with
  | zero => simp [sumFinN]
  | succ n ih =>
    simp only [sumFinN, ih, Nat.add_mul]

theorem sumFinN_le {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinN f ≤ sumFinN g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinN]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => h i.succ))

theorem sumFinN_swap {M N : Nat} (f : Fin M → Fin N → Nat) :
    sumFinN (fun i => sumFinN (fun j => f i j)) =
      sumFinN (fun j => sumFinN (fun i => f i j)) := by
  induction M with
  | zero => simp [sumFinN, sumFinN_zero]
  | succ m ih =>
    simp only [sumFinN]
    rw [ih (fun i j => f i.succ j), ← sumFinN_add]

theorem sumFinN_single {N : Nat} (i₀ : Fin N) (c : Nat) :
    sumFinN (fun i => if i = i₀ then c else 0) = c := by
  induction N with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [sumFinN]
    cases i₀ using Fin.cases with
    | zero =>
      have hrest : sumFinN (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) = 0 := by
        rw [sumFinN_congr (g := fun _ => 0) (fun i => by
          have hne : i.succ ≠ (0 : Fin (n + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
          simp only [hne, ↓reduceIte])]
        exact sumFinN_zero n
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
      rw [h0]; simp only [↓reduceIte, hrest, Nat.add_zero]
    | succ j =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ := fun h =>
        Nat.zero_ne_add_one j.val (congrArg Fin.val h)
      have hrest : sumFinN (fun i : Fin n => if i.succ = j.succ then c else 0) = c := by
        rw [sumFinN_congr (g := fun i => if i = j then c else 0) (fun i => by
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            simp only [hne, hij, ↓reduceIte])]
        exact ih j
      simp only [h0, ↓reduceIte, Nat.zero_add, hrest]

theorem le_sumFinN_of_mem {N : Nat} (f : Fin N → Nat) (i₀ : Fin N) :
    f i₀ ≤ sumFinN f := by
  have h := sumFinN_le (f := fun i => if i = i₀ then f i₀ else 0) (g := f) (fun i => by
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi])
  rw [sumFinN_single] at h
  exact h

/-- Bijection reindexing of `sumFinN`. -/
theorem sumFinN_bijection {N : Nat} (e : Fin N → Fin N) (eInv : Fin N → Fin N)
    (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y) (f : Fin N → Nat) :
    sumFinN (fun x => f (e x)) = sumFinN f := by
  have h1 : sumFinN (fun x => f (e x)) =
      sumFinN (fun x => sumFinN (fun y => if e x = y then f y else 0)) := by
    apply sumFinN_congr; intro x
    have hs := sumFinN_single (e x) (f (e x))
    rw [sumFinN_congr (g := fun y => if y = e x then f (e x) else 0) (fun y => by
      by_cases h : e x = y
      · subst h; simp
      · have h' : y ≠ e x := fun h2 => h h2.symm
        simp only [h, h', ↓reduceIte])]
    exact hs.symm
  rw [h1, sumFinN_swap]
  apply sumFinN_congr; intro y
  rw [sumFinN_congr (g := fun x => if x = eInv y then f y else 0) (fun x => by
    by_cases h : e x = y
    · have hx : x = eInv y := by rw [← hl x, h]
      simp only [hx, hr, ↓reduceIte]
    · have hx : x ≠ eInv y := fun h2 => h (by rw [h2, hr y])
      simp only [h, hx, ↓reduceIte])]
  exact sumFinN_single (eInv y) (f y)

private theorem two_mul_le_sq_add_sq_nat (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hd : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    generalize b - a = d at hd
    subst hd
    have heq : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by grind
    omega
  · have h' : b ≤ a := by omega
    have hd : a = b + (a - b) := (Nat.add_sub_of_le h').symm
    generalize a - b = d at hd
    subst hd
    have heq : (b + d) * (b + d) + b * b = 2 * ((b + d) * b) + d * d := by grind
    omega

/-- Discrete Cauchy-Schwarz over `Fin N` in `Nat`. -/
theorem sumFinN_cauchy_schwarz {N : Nat} (f g : Fin N → Nat) :
    (sumFinN (fun i => f i * g i)) * (sumFinN (fun i => f i * g i)) ≤
      (sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)) := by
  have h2 : 2 * ((sumFinN (fun i => f i * g i)) * (sumFinN (fun i => f i * g i))) ≤
      2 * ((sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i))) := by
    have hL : (sumFinN (fun i => f i * g i)) * (sumFinN (fun i => f i * g i)) =
        sumFinN (fun i => sumFinN (fun j => (f i * g j) * (f j * g i))) := by
      rw [← sumFinN_mul_right]
      apply sumFinN_congr; intro i
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro j
      ac_rfl
    have hA : (sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)) =
        sumFinN (fun i => sumFinN (fun j => (f i * g j) * (f i * g j))) := by
      rw [← sumFinN_mul_right]
      apply sumFinN_congr; intro i
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro j
      ac_rfl
    have hB : (sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)) =
        sumFinN (fun i => sumFinN (fun j => (f j * g i) * (f j * g i))) := by
      rw [Nat.mul_comm, ← sumFinN_mul_right]
      apply sumFinN_congr; intro i
      rw [← sumFinN_mul_left]
      apply sumFinN_congr; intro j
      ac_rfl
    have hR : 2 * ((sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i))) =
        sumFinN (fun i => sumFinN (fun j => (f i * g j) * (f i * g j) + (f j * g i) * (f j * g i))) := by
      calc 2 * ((sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)))
          = (sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)) +
            (sumFinN (fun i => f i * f i)) * (sumFinN (fun i => g i * g i)) := by omega
        _ = sumFinN (fun i => sumFinN (fun j => (f i * g j) * (f i * g j))) +
            sumFinN (fun i => sumFinN (fun j => (f j * g i) * (f j * g i))) := by
            rw [← hA, ← hB]
        _ = sumFinN (fun i => sumFinN (fun j => (f i * g j) * (f i * g j) + (f j * g i) * (f j * g i))) := by
            rw [← sumFinN_add]
            apply sumFinN_congr; intro i
            rw [← sumFinN_add]
    rw [hL, hR, ← sumFinN_mul_left]
    apply sumFinN_le; intro i
    rw [← sumFinN_mul_left]
    apply sumFinN_le; intro j
    exact two_mul_le_sq_add_sq_nat (f i * g j) (f j * g i)
  omega

/-- Special case of Cauchy-Schwarz: `(∑ f)^2 ≤ N * ∑ f^2`. -/
theorem sumFinN_sq_le_mul_sum_sq {N : Nat} (f : Fin N → Nat) :
    (sumFinN f) * (sumFinN f) ≤ N * sumFinN (fun i => f i * f i) := by
  have h := sumFinN_cauchy_schwarz (fun _ : Fin N => 1) f
  simp only [Nat.one_mul, sumFinN_const, Nat.mul_one] at h
  exact h

/-- Pigeonhole principle on `sumFinN`: if `sumFinN f > sumFinN g` then `∃ i, f i > g i`. -/
theorem exists_gt_of_sumFinN_gt {N : Nat} {f g : Fin N → Nat}
    (h : sumFinN g < sumFinN f) : ∃ i : Fin N, g i < f i := by
  apply Classical.byContradiction
  intro hall
  have hle : ∀ i : Fin N, f i ≤ g i := by
    intro i
    apply Classical.byContradiction
    intro hgt
    exact hall ⟨i, by omega⟩
  have hsum := sumFinN_le hle
  omega

/-- Pigeonhole principle on `sumFinN`: if `N > 0` and `sumFinN f ≥ N * c`, some `f i ≥ c`. -/
theorem exists_ge_of_sumFinN_ge {N c : Nat} (hN : 0 < N) {f : Fin N → Nat}
    (h : N * c ≤ sumFinN f) : ∃ i : Fin N, c ≤ f i := by
  apply Classical.byContradiction
  intro hall
  have hlt : ∀ i : Fin N, f i + 1 ≤ c := by
    intro i
    apply Classical.byContradiction
    intro hge
    exact hall ⟨i, by omega⟩
  have hsum := sumFinN_le hlt
  rw [sumFinN_add, sumFinN_const, sumFinN_const, Nat.mul_one] at hsum
  omega

theorem countFin_le (N : Nat) (P : Fin N → Bool) : countFin P ≤ N := by
  unfold countFin
  have h := sumFinN_le (f := fun i => if P i then 1 else 0) (g := fun _ => 1) (fun i => by
    cases P i <;> simp)
  rw [sumFinN_const, Nat.mul_one] at h
  exact h

theorem sumFinN_filter_le {N : Nat} (P : Fin N → Bool) (f : Fin N → Nat) :
    sumFinN (fun i => if P i then f i else 0) ≤ sumFinN f :=
  sumFinN_le (fun i => by cases P i <;> simp)

theorem sumFinN_split_bool {N : Nat} (P : Fin N → Bool) (f : Fin N → Nat) :
    sumFinN f =
      sumFinN (fun i => if P i then f i else 0) +
      sumFinN (fun i => if P i then 0 else f i) := by
  rw [← sumFinN_add]
  apply sumFinN_congr; intro i
  cases P i <;> simp

/-! ### `sumFinZ` Linearity & Integer Cauchy-Schwarz -/

theorem sumFinZ_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    sumFinZ f = sumFinZ g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinZ, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => h i.succ)]

theorem sumFinZ_zero (N : Nat) : sumFinZ (fun _ : Fin N => (0 : Int)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFinZ, ih]

theorem sumFinZ_const (N : Nat) (c : Int) : sumFinZ (fun _ : Fin N => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumFinZ]
  | succ n ih =>
    simp only [sumFinZ, ih]
    grind

theorem sumFinZ_add {N : Nat} (f g : Fin N → Int) :
    sumFinZ (fun i => f i + g i) = sumFinZ f + sumFinZ g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinZ, ih]
    omega

theorem sumFinZ_sub {N : Nat} (f g : Fin N → Int) :
    sumFinZ (fun i => f i - g i) = sumFinZ f - sumFinZ g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinZ, ih]
    omega

theorem sumFinZ_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    sumFinZ (fun i => c * f i) = c * sumFinZ f := by
  induction N with
  | zero => simp [sumFinZ]
  | succ n ih =>
    simp only [sumFinZ, ih]
    grind

theorem sumFinZ_swap {M N : Nat} (f : Fin M → Fin N → Int) :
    sumFinZ (fun i => sumFinZ (fun j => f i j)) =
      sumFinZ (fun j => sumFinZ (fun i => f i j)) := by
  induction M with
  | zero => simp [sumFinZ, sumFinZ_zero]
  | succ m ih =>
    simp only [sumFinZ]
    rw [ih (fun i j => f i.succ j), ← sumFinZ_add]

theorem sumFinZ_single {N : Nat} (i₀ : Fin N) (c : Int) :
    sumFinZ (fun i => if i = i₀ then c else 0) = c := by
  induction N with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [sumFinZ]
    cases i₀ using Fin.cases with
    | zero =>
      have hrest : sumFinZ (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) = 0 := by
        rw [sumFinZ_congr (g := fun _ => 0) (fun i => by
          have hne : i.succ ≠ (0 : Fin (n + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
          simp only [hne, ↓reduceIte])]
        exact sumFinZ_zero n
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
      rw [h0]; simp only [↓reduceIte, hrest, Int.add_zero]
    | succ j =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ := fun h =>
        Nat.zero_ne_add_one j.val (congrArg Fin.val h)
      have hrest : sumFinZ (fun i : Fin n => if i.succ = j.succ then c else 0) = c := by
        rw [sumFinZ_congr (g := fun i => if i = j then c else 0) (fun i => by
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            simp only [hne, hij, ↓reduceIte])]
        exact ih j
      simp only [h0, ↓reduceIte, Int.zero_add, hrest]

theorem sumFinZ_bijection {N : Nat} (e : Fin N → Fin N) (eInv : Fin N → Fin N)
    (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y) (f : Fin N → Int) :
    sumFinZ (fun x => f (e x)) = sumFinZ f := by
  have h1 : sumFinZ (fun x => f (e x)) =
      sumFinZ (fun x => sumFinZ (fun y => if e x = y then f y else 0)) := by
    apply sumFinZ_congr; intro x
    have hs := sumFinZ_single (e x) (f (e x))
    rw [sumFinZ_congr (g := fun y => if y = e x then f (e x) else 0) (fun y => by
      by_cases h : e x = y
      · subst h; simp
      · have h' : y ≠ e x := fun h2 => h h2.symm
        simp only [h, h', ↓reduceIte])]
    exact hs.symm
  rw [h1, sumFinZ_swap]
  apply sumFinZ_congr; intro y
  rw [sumFinZ_congr (g := fun x => if x = eInv y then f y else 0) (fun x => by
    by_cases h : e x = y
    · have hx : x = eInv y := by rw [← hl x, h]
      simp only [hx, hr, ↓reduceIte]
    · have hx : x ≠ eInv y := fun h2 => h (by rw [h2, hr y])
      simp only [h, hx, ↓reduceIte])]
  exact sumFinZ_single (eInv y) (f y)

theorem sumFinZ_sq_le_mul_sum_sq {N : Nat} (f : Fin N → Int) :
    (sumFinZ f) * (sumFinZ f) ≤ (N : Int) * sumFinZ (fun i => f i * f i) := by
  have hpair : ∀ a b : Int, 2 * (a * b) ≤ a * a + b * b := by
    intro a b
    have hsq : 0 ≤ (a - b) * (a - b) := by
      by_cases h : 0 ≤ a - b
      · exact Int.mul_nonneg h h
      · have h' : 0 ≤ -(a - b) := by omega
        have heq : (a - b) * (a - b) = (-(a - b)) * (-(a - b)) := by grind
        rw [heq]; exact Int.mul_nonneg h' h'
    have hexp : a * a + b * b - 2 * (a * b) = (a - b) * (a - b) := by grind
    omega
  have hsum_le : ∀ {M : Nat} (u v : Fin M → Int), (∀ i, u i ≤ v i) → sumFinZ u ≤ sumFinZ v := by
    intro M
    induction M with
    | zero => intro _ _ _; exact Int.le_refl 0
    | succ m ih =>
      intro u v huv
      simp only [sumFinZ]
      have h0 := huv ⟨0, Nat.zero_lt_succ m⟩
      have h1 := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => huv i.succ)
      omega
  have hL : 2 * ((sumFinZ f) * (sumFinZ f)) =
      sumFinZ (fun i => sumFinZ (fun j => 2 * (f i * f j))) := by
    have hmul : (sumFinZ f) * (sumFinZ f) = sumFinZ (fun i => sumFinZ (fun j => f i * f j)) := by
      have h1 : (sumFinZ f) * (sumFinZ f) = sumFinZ (fun i => f i * sumFinZ f) := by
        rw [Int.mul_comm, ← sumFinZ_mul_left]
        apply sumFinZ_congr; intro i; exact Int.mul_comm _ _
      rw [h1]
      apply sumFinZ_congr; intro i
      rw [← sumFinZ_mul_left]
    rw [hmul, ← sumFinZ_mul_left]
    apply sumFinZ_congr; intro i
    rw [← sumFinZ_mul_left]
  have hA : (N : Int) * sumFinZ (fun i => f i * f i) =
      sumFinZ (fun i => sumFinZ (fun _ : Fin N => f i * f i)) := by
    rw [← sumFinZ_mul_left]
    apply sumFinZ_congr; intro i
    rw [sumFinZ_const]
  have hB : (N : Int) * sumFinZ (fun i => f i * f i) =
      sumFinZ (fun _ : Fin N => sumFinZ (fun j => f j * f j)) := by
    rw [sumFinZ_const]
  have hR : 2 * ((N : Int) * sumFinZ (fun i => f i * f i)) =
      sumFinZ (fun i => sumFinZ (fun j => f i * f i + f j * f j)) := by
    calc 2 * ((N : Int) * sumFinZ (fun i => f i * f i))
        = (N : Int) * sumFinZ (fun i => f i * f i) + (N : Int) * sumFinZ (fun i => f i * f i) := by omega
      _ = sumFinZ (fun i => sumFinZ (fun _ : Fin N => f i * f i)) +
          sumFinZ (fun _ : Fin N => sumFinZ (fun j => f j * f j)) := by rw [← hA, ← hB]
      _ = sumFinZ (fun i => sumFinZ (fun j => f i * f i + f j * f j)) := by
          rw [← sumFinZ_add]
          apply sumFinZ_congr; intro i
          rw [← sumFinZ_add]
  have hle : sumFinZ (fun i => sumFinZ (fun j => 2 * (f i * f j))) ≤
      sumFinZ (fun i => sumFinZ (fun j => f i * f i + f j * f j)) :=
    hsum_le _ _ (fun i => hsum_le _ _ (fun j => hpair (f i) (f j)))
  rw [← hL, ← hR] at hle
  omega

/-! ### Vector Sums over `Fin m → Fin p` and Exact Linear/Hyperbolic Solution Counts -/

/-- Cons a head element onto a `Fin m → α` vector (zero-Mathlib). -/
def vecCons {α : Type} {m : Nat} (a : α) (v : Fin m → α) : Fin (m + 1) → α :=
  fun i => if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩

theorem vecCons_zero {α : Type} {m : Nat} (a : α) (v : Fin m → α) :
    vecCons a v ⟨0, Nat.zero_lt_succ m⟩ = a := by
  simp [vecCons]

theorem vecCons_succ {α : Type} {m : Nat} (a : α) (v : Fin m → α) (i : Fin m) :
    vecCons a v i.succ = v i := by
  simp [vecCons]

/-- Vector sum over `Fin m → Fin p` via recursive induction on `m`. -/
def sumVecN (p : Nat) : ∀ (m : Nat), ((Fin m → Fin p) → Nat) → Nat
  | 0, f => f Fin.elim0
  | m + 1, f => sumFinN (fun a : Fin p => sumVecN p m (fun v => f (vecCons a v)))

theorem sumVecN_congr {p m : Nat} {f g : (Fin m → Fin p) → Nat} (h : ∀ v, f v = g v) :
    sumVecN p m f = sumVecN p m g := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [sumVecN]
    apply sumFinN_congr; intro a
    exact ih (fun v => h (vecCons a v))

theorem sumVecN_const (p m c : Nat) : sumVecN p m (fun _ => c) = p ^ m * c := by
  induction m with
  | zero => simp [sumVecN]
  | succ m ih =>
    simp only [sumVecN, ih, sumFinN_const, Nat.pow_succ]
    ac_rfl

theorem sumVecN_add {p m : Nat} (f g : (Fin m → Fin p) → Nat) :
    sumVecN p m (fun v => f v + g v) = sumVecN p m f + sumVecN p m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumVecN]
    rw [← sumFinN_add]
    apply sumFinN_congr; intro a
    exact ih (fun v => f (vecCons a v)) (fun v => g (vecCons a v))

theorem sumVecN_mul_left {p m : Nat} (c : Nat) (f : (Fin m → Fin p) → Nat) :
    sumVecN p m (fun v => c * f v) = c * sumVecN p m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumVecN]
    rw [← sumFinN_mul_left]
    apply sumFinN_congr; intro a
    exact ih (fun v => f (vecCons a v))

theorem sumVecN_le {p m : Nat} {f g : (Fin m → Fin p) → Nat} (h : ∀ v, f v ≤ g v) :
    sumVecN p m f ≤ sumVecN p m g := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [sumVecN]
    apply sumFinN_le; intro a
    exact ih (fun v => h (vecCons a v))

theorem sumFinN_sumVecN_swap {p m : Nat} (F : Fin p → (Fin m → Fin p) → Nat) :
    sumFinN (fun a => sumVecN p m (fun v => F a v)) =
      sumVecN p m (fun v => sumFinN (fun a => F a v)) := by
  induction m with
  | zero => simp [sumVecN]
  | succ m' ih =>
    simp only [sumVecN]
    rw [sumFinN_swap]
    apply sumFinN_congr; intro b
    exact ih (fun a v => F a (vecCons b v))

theorem sumVecN_swap {p m₁ m₂ : Nat} (f : (Fin m₁ → Fin p) → (Fin m₂ → Fin p) → Nat) :
    sumVecN p m₁ (fun u => sumVecN p m₂ (fun v => f u v)) =
      sumVecN p m₂ (fun v => sumVecN p m₁ (fun u => f u v)) := by
  induction m₁ with
  | zero => simp only [sumVecN]
  | succ m₁ ih =>
    simp only [sumVecN]
    have h1 : ∀ a : Fin p,
        sumVecN p m₁ (fun u => sumVecN p m₂ (fun v => f (vecCons a u) v)) =
        sumVecN p m₂ (fun v => sumVecN p m₁ (fun u => f (vecCons a u) v)) :=
      fun a => ih (fun u v => f (vecCons a u) v)
    rw [sumFinN_congr h1, sumFinN_sumVecN_swap]

theorem sumVecN_split_bool {p m : Nat} (P : (Fin m → Fin p) → Bool)
    (f : (Fin m → Fin p) → Nat) :
    sumVecN p m f =
      sumVecN p m (fun v => if P v then f v else 0) +
      sumVecN p m (fun v => if P v then 0 else f v) := by
  rw [← sumVecN_add]
  apply sumVecN_congr; intro v
  cases P v <;> simp

/-- Dot product modulo `p` on `Fin m → Fin p`. -/
def dotFp {p m : Nat} (x y : Fin m → Fin p) : Nat :=
  (sumFinN (fun i => (x i).val * (y i).val)) % p

/-- Exact count of solutions `y ∈ F_p^m` to a single nonzero linear equation `x · y ≡ c (mod p)`. -/
theorem count_linear_eq_fp {p m : Nat} (hp : IsPrime p)
    (x : Fin m → Fin p) (hx : ∃ i : Fin m, (x i).val ≠ 0) (c : Nat) :
    sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0) = p ^ (m - 1) := by
  induction m with
  | zero =>
    rcases hx with ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    have hp_pos : 0 < p := isPrime_pos hp
    by_cases hx0 : (x ⟨0, Nat.zero_lt_succ m⟩).val ≠ 0
    · simp only [sumVecN]
      rw [sumFinN_sumVecN_swap]
      have htail : ∀ v : Fin m → Fin p,
          sumFinN (fun a : Fin p => if dotFp x (vecCons a v) = c % p then 1 else 0) = 1 := by
        intro v
        let x0 := (x ⟨0, Nat.zero_lt_succ m⟩).val
        have hx0_lt : x0 < p := (x ⟨0, Nat.zero_lt_succ m⟩).isLt
        have hx0_mod : x0 % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx0_lt]; exact hx0
        rcases exists_fp_inv hp hx0_mod with ⟨inv, _, hinv_mul⟩
        let tailSum := sumFinN (fun i : Fin m => (x i.succ).val * (v i).val)
        let target := (c % p + p - tailSum % p) % p
        let a0 : Fin p := ⟨(inv * target) % p, Nat.mod_lt _ hp_pos⟩
        have hdot_eq : ∀ a : Fin p,
            dotFp x (vecCons a v) = (x0 * a.val + tailSum) % p := by
          intro a
          unfold dotFp
          simp only [sumFinN, vecCons_zero, vecCons_succ]
          rfl
        have hiff : ∀ a : Fin p, (dotFp x (vecCons a v) = c % p) ↔ a = a0 := by
          intro a
          rw [hdot_eq a, mod_add_eq_iff hp_pos]
          constructor
          · intro h1
            apply Fin.ext
            have h2 : (inv * (x0 * a.val)) % p = a.val := by
              have heq : inv * (x0 * a.val) = (x0 * inv) * a.val := by ac_rfl
              rw [heq, ← mul_mod_left_eq (x0 * inv) a.val p, hinv_mul, Nat.one_mul,
                  Nat.mod_eq_of_lt a.isLt]
            have h4 : (inv * (x0 * a.val)) % p = (inv * target) % p := by
              rw [← mul_mod_right_eq inv (x0 * a.val) p, h1]
            rw [← h2, h4]
          · intro ha
            subst ha
            change (x0 * ((inv * target) % p)) % p = target
            rw [mul_mod_right_eq]
            have heq : x0 * (inv * target) = (x0 * inv) * target := by ac_rfl
            rw [heq, ← mul_mod_left_eq (x0 * inv) target p, hinv_mul, Nat.one_mul,
                Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
        rw [sumFinN_congr (g := fun a => if a = a0 then 1 else 0) (fun a => by
          by_cases h : a = a0
          · have h' := (hiff a).mpr h
            have h1 : (if dotFp x (vecCons a v) = c % p then 1 else 0) = 1 := by simp [h']
            have h2 : (if a = a0 then 1 else 0) = 1 := by simp [h]
            rw [h1, h2]
          · have h' : ¬(dotFp x (vecCons a v) = c % p) := fun h2 => h ((hiff a).mp h2)
            simp only [h, h', ↓reduceIte])]
        exact sumFinN_single a0 1
      rw [sumVecN_congr htail, sumVecN_const, Nat.mul_one]
      simp
    · have hx0_zero : (x ⟨0, Nat.zero_lt_succ m⟩).val = 0 := by omega
      have hxtail : ∃ i : Fin m, (x i.succ).val ≠ 0 := by
        rcases hx with ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact absurd hx0_zero hi
        | succ j => exact ⟨j, hi⟩
      have hm_pos : 0 < m := by
        rcases hxtail with ⟨j, _⟩
        exact Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      simp only [sumVecN]
      have hdot_tail : ∀ (a : Fin p) (v : Fin m → Fin p),
          dotFp x (vecCons a v) = dotFp (fun i : Fin m => x i.succ) v := by
        intro a v
        unfold dotFp
        simp only [sumFinN, vecCons_zero, vecCons_succ, hx0_zero, Nat.zero_mul, Nat.zero_add]
      have hinner : ∀ a : Fin p,
          sumVecN p m (fun v => if dotFp x (vecCons a v) = c % p then 1 else 0) = p ^ (m - 1) := by
        intro a
        rw [sumVecN_congr (fun v => by rw [hdot_tail a v])]
        exact ih (fun i => x i.succ) hxtail
      rw [sumFinN_congr hinner, sumFinN_const]
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.add_sub_cancel, Nat.pow_succ]
        exact Nat.mul_comm _ _

/-- Unique zero-vector count lemma for `sumVecN`. -/
theorem sumVecN_count_zero_vec {p m : Nat} (hp_pos : 0 < p) :
    sumVecN p m (fun x => if (sumFinN (fun i => (x i).val) == 0) then 1 else 0) = 1 := by
  induction m with
  | zero =>
    simp [sumVecN, sumFinN]
  | succ m' ih =>
    simp only [sumVecN]
    let zeroP : Fin p := ⟨0, hp_pos⟩
    have hcase : ∀ a : Fin p,
        sumVecN p m' (fun v => if (sumFinN (fun i => (vecCons a v i).val) == 0) then 1 else 0) =
          if a = zeroP then 1 else 0 := by
      intro a
      by_cases ha : a = zeroP
      · subst ha
        simp only [↓reduceIte]
        have hcongr : ∀ v : Fin m' → Fin p,
            (sumFinN (fun i => (vecCons zeroP v i).val) == 0) =
            (sumFinN (fun i => (v i).val) == 0) := by
          intro v
          simp only [sumFinN, vecCons_succ]
          have hz : (vecCons zeroP v ⟨0, Nat.zero_lt_succ m'⟩).val = 0 := by simp [vecCons, zeroP]
          rw [hz, Nat.zero_add]
        rw [sumVecN_congr (fun v => by rw [hcongr v])]
        exact ih
      · simp only [ha, ↓reduceIte]
        have ha_pos : 0 < a.val := by
          have : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
          omega
        rw [sumVecN_congr (g := fun _ => 0) (fun v => by
          have hne : sumFinN (fun i => (vecCons a v i).val) ≠ 0 := by
            simp only [sumFinN, vecCons_zero]
            omega
          simp [hne])]
        rw [sumVecN_const, Nat.mul_zero]
    rw [sumFinN_congr hcase, sumFinN_single zeroP 1]

/-- Exact count of pairs `(x, y) ∈ F_p^m × F_p^m` with `x · y ≡ c (mod p)` for `m ≥ 1`. -/
theorem count_hyperbolic_fp {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) (c : Nat) :
    sumVecN p m (fun x => sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0)) =
      (if c % p = 0 then p ^ m else 0) + (p ^ m - 1) * p ^ (m - 1) := by
  have hp_pos : 0 < p := isPrime_pos hp
  let isZeroVec : (Fin m → Fin p) → Bool := fun x =>
    (sumFinN (fun i => (x i).val)) == 0
  have hisZero_iff : ∀ x : Fin m → Fin p,
      isZeroVec x = true ↔ ∀ i : Fin m, (x i).val = 0 := by
    intro x
    simp only [isZeroVec, beq_iff_eq]
    constructor
    · intro h i
      have hle := le_sumFinN_of_mem (fun j => (x j).val) i
      omega
    · intro hall
      rw [sumFinN_congr hall, sumFinN_zero]
  have hzero_count : sumVecN p m (fun x => if isZeroVec x then 1 else 0) = 1 :=
    sumVecN_count_zero_vec hp_pos
  rw [sumVecN_split_bool isZeroVec]
  have hT1 : sumVecN p m (fun x => if isZeroVec x then
        sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0) else 0) =
      if c % p = 0 then p ^ m else 0 := by
    have hcongr : ∀ x,
        (if isZeroVec x then sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0) else 0) =
        (if c % p = 0 then p ^ m else 0) * (if isZeroVec x then 1 else 0) := by
      intro x
      by_cases hx : isZeroVec x = true
      · have hall := (hisZero_iff x).mp hx
        have hdot0 : ∀ y, dotFp x y = 0 := by
          intro y; unfold dotFp
          rw [sumFinN_congr (g := fun _ => 0) (fun i => by simp [hall i]), sumFinN_zero]
          exact Nat.zero_mod p
        simp only [hx, ↓reduceIte, Nat.mul_one]
        rw [sumVecN_congr (fun y => by rw [hdot0 y])]
        by_cases hc : c % p = 0
        · rw [hc]; simp [sumVecN_const]
        · have hne : (0 : Nat) ≠ c % p := fun h => hc h.symm
          simp only [hc, hne, ↓reduceIte, sumVecN_const, Nat.mul_zero]
      · simp [hx]
    rw [sumVecN_congr hcongr, sumVecN_mul_left, hzero_count, Nat.mul_one]
  have hT2 : sumVecN p m (fun x => if isZeroVec x then 0 else
        sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0)) =
      (p ^ m - 1) * p ^ (m - 1) := by
    have hcongr : ∀ x,
        (if isZeroVec x then 0 else sumVecN p m (fun y => if dotFp x y = c % p then 1 else 0)) =
        p ^ (m - 1) * (if isZeroVec x then 0 else 1) := by
      intro x
      by_cases hx : isZeroVec x = true
      · simp [hx]
      · have hne : ¬(∀ i : Fin m, (x i).val = 0) := fun h => hx ((hisZero_iff x).mpr h)
        have hex : ∃ i : Fin m, (x i).val ≠ 0 := by
          apply Classical.byContradiction
          intro hno
          exact hne (fun i => Classical.byContradiction (fun h0 => hno ⟨i, h0⟩))
        simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
        exact count_linear_eq_fp hp x hex c
    rw [sumVecN_congr hcongr, sumVecN_mul_left]
    have hsplit := sumVecN_split_bool isZeroVec (fun _ => 1)
    rw [sumVecN_const, Nat.mul_one, hzero_count] at hsplit
    have hnz : sumVecN p m (fun x => if isZeroVec x then 0 else 1) = p ^ m - 1 := by
      have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
      omega
    rw [hnz, Nat.mul_comm]
  have _ := hm
  rw [hT1, hT2]

/-- Exact count of solutions `y ∈ F_p^m` to two linearly independent equations
    `x · y ≡ γ₁ (mod p)` and `d · y ≡ γ₂ (mod p)`: exactly `p^(m - 2)` solutions! -/
theorem count_two_linear_eq_fp {p m : Nat} (hp : IsPrime p)
    (x d : Fin m → Fin p)
    (h_indep : ∃ i j : Fin m, i ≠ j ∧
      ((x i).val * (d j).val) % p ≠ ((x j).val * (d i).val) % p)
    (γ₁ γ₂ : Nat) :
    sumVecN p m (fun y => if dotFp x y = γ₁ % p ∧ dotFp d y = γ₂ % p then 1 else 0) =
      p ^ (m - 2) := by
  have hp_pos : 0 < p := isPrime_pos hp
  induction m generalizing γ₁ γ₂ with
  | zero =>
    rcases h_indep with ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    by_cases htail_indep : ∃ i' j' : Fin m, i' ≠ j' ∧
        ((x i'.succ).val * (d j'.succ).val) % p ≠ ((x j'.succ).val * (d i'.succ).val) % p
    · have hm_ge2 : 2 ≤ m := by
        rcases htail_indep with ⟨i', j', hne, _⟩
        have := i'.isLt; have := j'.isLt
        by_cases h1 : m ≤ 1
        · exfalso; exact hne (Fin.ext (by omega))
        · omega
      simp only [sumVecN]
      have hinner : ∀ a : Fin p,
          sumVecN p m (fun v =>
            if dotFp x (vecCons a v) = γ₁ % p ∧ dotFp d (vecCons a v) = γ₂ % p then 1 else 0) =
          p ^ (m - 2) := by
        intro a
        let x0 := (x ⟨0, Nat.zero_lt_succ m⟩).val
        let d0 := (d ⟨0, Nat.zero_lt_succ m⟩).val
        let c1 := (γ₁ % p + p - (x0 * a.val) % p) % p
        let c2 := (γ₂ % p + p - (d0 * a.val) % p) % p
        have hdot_iff : ∀ (u : Fin (m + 1) → Fin p) (g : Nat) (v : Fin m → Fin p),
            (dotFp u (vecCons a v) = g % p) ↔
            (dotFp (fun k : Fin m => u k.succ) v =
              ((g % p + p - ((u ⟨0, Nat.zero_lt_succ m⟩).val * a.val) % p) % p) % p) := by
          intro u g v
          unfold dotFp
          simp only [sumFinN, vecCons_zero, vecCons_succ]
          rw [Nat.mod_mod, Nat.add_comm]
          exact mod_add_eq_iff hp_pos
        rw [sumVecN_congr (g := fun v =>
          if dotFp (fun k : Fin m => x k.succ) v = c1 % p ∧
             dotFp (fun k : Fin m => d k.succ) v = c2 % p then 1 else 0) (fun v => by
          by_cases h1 : dotFp x (vecCons a v) = γ₁ % p
          · have h1' : dotFp (fun k : Fin m => x k.succ) v = c1 % p := (hdot_iff x γ₁ v).mp h1
            by_cases h2 : dotFp d (vecCons a v) = γ₂ % p
            · have h2' : dotFp (fun k : Fin m => d k.succ) v = c2 % p := (hdot_iff d γ₂ v).mp h2
              simp only [h1, h2, h1', h2', and_self, ↓reduceIte]
            · have h2' : ¬(dotFp (fun k : Fin m => d k.succ) v = c2 % p) :=
                fun h => h2 ((hdot_iff d γ₂ v).mpr h)
              simp only [h1, h2, h1', h2', and_false, ↓reduceIte]
          · have h1' : ¬(dotFp (fun k : Fin m => x k.succ) v = c1 % p) :=
              fun h => h1 ((hdot_iff x γ₁ v).mpr h)
            simp only [h1, h1', false_and, ↓reduceIte])]
        exact ih (fun k => x k.succ) (fun k => d k.succ) htail_indep c1 c2
      rw [sumFinN_congr hinner, sumFinN_const]
      have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    · have h0_pair : ∃ j' : Fin m,
          ((x ⟨0, Nat.zero_lt_succ m⟩).val * (d j'.succ).val) % p ≠
          ((x j'.succ).val * (d ⟨0, Nat.zero_lt_succ m⟩).val) % p := by
        rcases h_indep with ⟨i, j, hne, hdet⟩
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j' => exact ⟨j', hdet⟩
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            refine ⟨i', ?_⟩
            intro heq
            exact hdet heq.symm
          | succ j' =>
            exfalso
            exact htail_indep ⟨i', j', fun h => hne (by subst h; rfl), hdet⟩
      rcases h0_pair with ⟨j₀, hdet0⟩
      have h_elim : ∀ (u w : Fin (m + 1) → Fin p) (g₁ g₂ : Nat),
          (u ⟨0, Nat.zero_lt_succ m⟩).val ≠ 0 →
          ((u ⟨0, Nat.zero_lt_succ m⟩).val * (w j₀.succ).val) % p ≠
            ((u j₀.succ).val * (w ⟨0, Nat.zero_lt_succ m⟩).val) % p →
          sumVecN p (m + 1) (fun y => if dotFp u y = g₁ % p ∧ dotFp w y = g₂ % p then 1 else 0) =
            p ^ (m - 1) := by
        intro u w g₁ g₂ hu0 hdet_uw
        simp only [sumVecN]
        rw [sumFinN_sumVecN_swap]
        let u0 := (u ⟨0, Nat.zero_lt_succ m⟩).val
        let w0 := (w ⟨0, Nat.zero_lt_succ m⟩).val
        have hu0_lt : u0 < p := (u ⟨0, Nat.zero_lt_succ m⟩).isLt
        have hu0_mod : u0 % p ≠ 0 := by rw [Nat.mod_eq_of_lt hu0_lt]; exact hu0
        rcases exists_fp_inv hp hu0_mod with ⟨inv, _, hinv_mul⟩
        let z : Fin m → Fin p := fun k =>
          ⟨(u0 * (w k.succ).val + (p - w0) * (u k.succ).val) % p, Nat.mod_lt _ hp_pos⟩
        let rhs : Nat := (u0 * (g₂ % p) + (p - w0) * (g₁ % p)) % p
        have hz_nz : ∃ k : Fin m, (z k).val ≠ 0 := by
          refine ⟨j₀, ?_⟩
          intro hz0
          have hw0_le : w0 ≤ p := Nat.le_of_lt (w ⟨0, Nat.zero_lt_succ m⟩).isLt
          have hmod_eq : (u0 * (w j₀.succ).val + (p - w0) * (u j₀.succ).val) % p = 0 := hz0
          have hcancel : ((p - w0) * (u j₀.succ).val + w0 * (u j₀.succ).val) % p = 0 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hw0_le, Nat.mul_mod_right]
          have h1 : (u0 * (w j₀.succ).val) % p = (w0 * (u j₀.succ).val) % p := by
            have ha := Nat.add_mod (u0 * (w j₀.succ).val + (p - w0) * (u j₀.succ).val) (w0 * (u j₀.succ).val) p
            rw [hmod_eq, Nat.zero_add, Nat.mod_mod] at ha
            have hb : (u0 * (w j₀.succ).val + (p - w0) * (u j₀.succ).val) + w0 * (u j₀.succ).val =
                u0 * (w j₀.succ).val + ((p - w0) * (u j₀.succ).val + w0 * (u j₀.succ).val) := by omega
            rw [hb, Nat.add_mod, hcancel, Nat.add_zero, Nat.mod_mod] at ha
            exact ha
          rw [Nat.mul_comm w0] at h1
          exact hdet_uw h1
        have hstep : ∀ v : Fin m → Fin p,
            sumFinN (fun a : Fin p =>
              if dotFp u (vecCons a v) = g₁ % p ∧ dotFp w (vecCons a v) = g₂ % p then 1 else 0) =
            if dotFp z v = rhs % p then 1 else 0 := by
          intro v
          let Su := sumFinN (fun k : Fin m => (u k.succ).val * (v k).val)
          let Sw := sumFinN (fun k : Fin m => (w k.succ).val * (v k).val)
          have hSz : (sumFinN (fun k : Fin m => (z k).val * (v k).val)) % p =
              (u0 * Sw + (p - w0) * Su) % p := by
            have hlin : ∀ {n : Nat} (U W V : Fin n → Nat),
                (sumFinN (fun k => ((u0 * W k + (p - w0) * U k) % p) * V k)) % p =
                (u0 * sumFinN (fun k => W k * V k) + (p - w0) * sumFinN (fun k => U k * V k)) % p := by
              intro n
              induction n with
              | zero => intro _ _ _; simp [sumFinN]
              | succ n' ihn =>
                intro U W V
                simp only [sumFinN]
                rw [Nat.add_mod, ihn (fun k => U k.succ) (fun k => W k.succ) (fun k => V k.succ)]
                have hhd : (((u0 * W ⟨0, Nat.zero_lt_succ n'⟩ + (p - w0) * U ⟨0, Nat.zero_lt_succ n'⟩) % p) *
                    V ⟨0, Nat.zero_lt_succ n'⟩) % p =
                    (u0 * (W ⟨0, Nat.zero_lt_succ n'⟩ * V ⟨0, Nat.zero_lt_succ n'⟩) +
                     (p - w0) * (U ⟨0, Nat.zero_lt_succ n'⟩ * V ⟨0, Nat.zero_lt_succ n'⟩)) % p := by
                  rw [mul_mod_left_eq]
                  congr 1; grind
                rw [hhd, ← Nat.add_mod]
                congr 1; grind
            exact hlin (fun k => (u k.succ).val) (fun k => (w k.succ).val) (fun k => (v k).val)
          let target := (g₁ % p + p - Su % p) % p
          let a0 : Fin p := ⟨(inv * target) % p, Nat.mod_lt _ hp_pos⟩
          have hu_iff : ∀ a : Fin p, dotFp u (vecCons a v) = g₁ % p ↔ a = a0 := by
            intro a
            unfold dotFp
            simp only [sumFinN, vecCons_zero, vecCons_succ]
            change (u0 * a.val + Su) % p = g₁ % p ↔ a = a0
            rw [mod_add_eq_iff hp_pos]
            constructor
            · intro h1
              apply Fin.ext
              have h2 : (inv * (u0 * a.val)) % p = a.val := by
                have heq : inv * (u0 * a.val) = (u0 * inv) * a.val := by ac_rfl
                rw [heq, ← mul_mod_left_eq (u0 * inv) a.val p, hinv_mul, Nat.one_mul,
                    Nat.mod_eq_of_lt a.isLt]
              have h4 : (inv * (u0 * a.val)) % p = (inv * target) % p := by
                rw [← mul_mod_right_eq inv (u0 * a.val) p, h1]
              rw [← h2, h4]
            · intro ha; subst ha
              change (u0 * ((inv * target) % p)) % p = target
              rw [mul_mod_right_eq]
              have heq : u0 * (inv * target) = (u0 * inv) * target := by ac_rfl
              rw [heq, ← mul_mod_left_eq (u0 * inv) target p, hinv_mul, Nat.one_mul,
                  Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          have hw_iff : dotFp w (vecCons a0 v) = g₂ % p ↔ dotFp z v = rhs % p := by
            have hu0_eq : (u0 * a0.val + Su) % p = g₁ % p := (hu_iff a0).mpr rfl
            unfold dotFp
            simp only [sumFinN, vecCons_zero, vecCons_succ]
            rw [hSz, Nat.mod_mod]
            change (w0 * a0.val + Sw) % p = g₂ % p ↔
              (u0 * Sw + (p - w0) * Su) % p = (u0 * (g₂ % p) + (p - w0) * (g₁ % p)) % p
            have hw0_le : w0 ≤ p := Nat.le_of_lt (w ⟨0, Nat.zero_lt_succ m⟩).isLt
            have hcomb : (u0 * (w0 * a0.val + Sw) + (p - w0) * (u0 * a0.val + Su)) % p =
                (u0 * Sw + (p - w0) * Su) % p := by
              have hexp : u0 * (w0 * a0.val + Sw) + (p - w0) * (u0 * a0.val + Su) =
                  (w0 + (p - w0)) * (u0 * a0.val) + (u0 * Sw + (p - w0) * Su) := by grind
              rw [hexp, Nat.add_sub_of_le hw0_le, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
            have hsub_u0 : (u0 * ((w0 * a0.val + Sw) % p) + (p - w0) * (g₁ % p)) % p =
                (u0 * Sw + (p - w0) * Su) % p := by
              rw [← hcomb, Nat.add_mod, mul_mod_right_eq u0 (w0 * a0.val + Sw) p,
                  ← hu0_eq, mul_mod_right_eq (p - w0) (u0 * a0.val + Su) p, ← Nat.add_mod]
            constructor
            · intro hw_eq
              rw [← hsub_u0, hw_eq]
            · intro hz_eq
              have hL : (u0 * ((w0 * a0.val + Sw) % p) + (p - w0) * (g₁ % p)) % p =
                  (u0 * (g₂ % p) + (p - w0) * (g₁ % p)) % p := by
                rw [hsub_u0, hz_eq]
              have hmul_eq : (u0 * ((w0 * a0.val + Sw) % p)) % p = (u0 * (g₂ % p)) % p :=
                mod_add_cancel_right hp_pos hL
              have hcancel_u0 : ∀ t : Nat, t < p → (inv * ((u0 * t) % p)) % p = t := by
                intro t ht
                rw [mul_mod_right_eq]
                have heq : inv * (u0 * t) = (u0 * inv) * t := by ac_rfl
                rw [heq, ← mul_mod_left_eq (u0 * inv) t p, hinv_mul, Nat.one_mul, Nat.mod_eq_of_lt ht]
              have hL2 := hcancel_u0 ((w0 * a0.val + Sw) % p) (Nat.mod_lt _ hp_pos)
              have hR2 := hcancel_u0 (g₂ % p) (Nat.mod_lt _ hp_pos)
              rw [← hL2, hmul_eq, hR2]
          by_cases hz_ok : dotFp z v = rhs % p
          · simp only [hz_ok, ↓reduceIte]
            rw [sumFinN_congr (g := fun a => if a = a0 then 1 else 0) (fun a => by
              by_cases ha : a = a0
              · subst ha
                have h1 := (hu_iff a0).mpr rfl
                have h2 := hw_iff.mpr hz_ok
                simp only [h1, h2, and_self, ↓reduceIte]
              · have h1 : ¬(dotFp u (vecCons a v) = g₁ % p) := fun h => ha ((hu_iff a).mp h)
                simp only [h1, false_and, ha, ↓reduceIte])]
            exact sumFinN_single a0 1
          · simp only [hz_ok, ↓reduceIte]
            rw [sumFinN_congr (g := fun _ => 0) (fun a => by
              by_cases ha : a = a0
              · subst ha
                have h2 : ¬(dotFp w (vecCons a0 v) = g₂ % p) := fun h => hz_ok (hw_iff.mp h)
                simp only [h2, and_false, ↓reduceIte]
              · have h1 : ¬(dotFp u (vecCons a v) = g₁ % p) := fun h => ha ((hu_iff a).mp h)
                simp only [h1, false_and, ↓reduceIte])]
            exact sumFinN_zero p
        rw [sumVecN_congr hstep]
        exact count_linear_eq_fp hp z hz_nz rhs
      by_cases hx0 : (x ⟨0, Nat.zero_lt_succ m⟩).val ≠ 0
      · have hres := h_elim x d γ₁ γ₂ hx0 hdet0
        have hsub : m + 1 - 2 = m - 1 := by omega
        rw [hsub]; exact hres
      · have hx0_zero : (x ⟨0, Nat.zero_lt_succ m⟩).val = 0 := by omega
        have hd0 : (d ⟨0, Nat.zero_lt_succ m⟩).val ≠ 0 := by
          intro hd0_zero
          apply hdet0
          rw [hx0_zero, hd0_zero]
          simp
        have hdet_swap : ((d ⟨0, Nat.zero_lt_succ m⟩).val * (x j₀.succ).val) % p ≠
            ((d j₀.succ).val * (x ⟨0, Nat.zero_lt_succ m⟩).val) % p := by
          intro heq
          apply hdet0
          rw [Nat.mul_comm (x j₀.succ).val, Nat.mul_comm (x ⟨0, Nat.zero_lt_succ m⟩).val]
          exact heq.symm
        have hres := h_elim d x γ₂ γ₁ hd0 hdet_swap
        have hsub : m + 1 - 2 = m - 1 := by omega
        rw [hsub, ← hres]
        apply sumVecN_congr; intro y
        by_cases h1 : dotFp x y = γ₁ % p <;> by_cases h2 : dotFp d y = γ₂ % p <;> simp [h1, h2]

end NormVarieties.FpCore
