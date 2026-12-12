import OMAStatements.S_mo_452473
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

open OMA.S_mo_452473

namespace OMA.P_mo_452473

/-! ### Part 1: 1D SFT Periodicity Theorem (De Bruijn / Pigeonhole) -/

private lemma part1_sft1d_periodic
    (α : Type) [Fintype α] (L : ℕ) (hL : 1 ≤ L)
    (allowed : Set (Fin L → α)) (X : Set (ℤ → α))
    (hX : IsSFT1D L allowed X) (hne : X.Nonempty) :
    ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
      ∀ n : ℤ, y (n + p) = y n := by
  rcases hne with ⟨x, hx⟩
  rw [hX] at hx ⊢
  let N : ℕ := Fintype.card α ^ (L - 1)
  let w : Fin (N + 1) → (Fin (L - 1) → α) := fun k i => x ((k.val : ℤ) + i.val)
  have hcard : Fintype.card (Fin (L - 1) → α) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    dsimp only [N]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt w hcard with ⟨k₁, k₂, hne_k, heq_w⟩
  have hne_val : k₁.val ≠ k₂.val := fun h => hne_k (Fin.ext h)
  let a : ℕ := min k₁.val k₂.val
  let b : ℕ := max k₁.val k₂.val
  have hab : a < b := by
    dsimp only [a, b]; omega
  have hb_le : b ≤ N := by
    dsimp only [b]; omega
  let p : ℕ := b - a
  have hp1 : 1 ≤ p := by dsimp only [p]; omega
  have hpN : p ≤ N := by dsimp only [p]; omega
  have hblock : ∀ t : ℕ, t < L - 1 → x ((a : ℤ) + t) = x ((b : ℤ) + t) := by
    intro t ht
    have hfun := congrArg (fun f : Fin (L - 1) → α => f ⟨t, ht⟩) heq_w
    dsimp only [w] at hfun
    dsimp only [a, b]
    by_cases h12 : k₁.val ≤ k₂.val
    · rw [min_eq_left h12, max_eq_right h12]
      exact hfun
    · have h21 : k₂.val ≤ k₁.val := by omega
      rw [min_eq_right h21, max_eq_left h21]
      exact hfun.symm
  have hmod : ∀ t : ℕ, t < L - 1 → x ((a : ℤ) + t) = x ((a : ℤ) + (t % p : ℕ)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      by_cases htp : t < p
      · rw [Nat.mod_eq_of_lt htp]
      · have hsub_lt : t - p < t := by omega
        have hsub_L : t - p < L - 1 := by omega
        have hstep : ((a : ℤ) + t) = (b : ℤ) + ((t - p : ℕ) : ℤ) := by
          dsimp only [p] at *; omega
        rw [hstep, ← hblock (t - p) hsub_L, ih (t - p) hsub_lt hsub_L]
        congr 2
        have : t = (t - p) + p := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
  let y : ℤ → α := fun n => x ((a : ℤ) + n % (p : ℤ))
  have hy_per : ∀ n : ℤ, y (n + p) = y n := fun n => by
    dsimp only [y]
    rw [Int.add_emod_right]
  have hy_mem : ∀ m : ℤ, (fun i : Fin L => y (m + i.val)) ∈ allowed := by
    intro m
    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
    have hr_nn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m hp_pos.ne'
    have hr_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hp_pos
    let r : ℕ := (m % (p : ℤ)).toNat
    have hr_eq : (r : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hr_nn
    have hr_lt_p : r < p := by omega
    have heq_word : (fun i : Fin L => y (m + i.val)) =
        (fun i : Fin L => x (((a : ℤ) + r) + i.val)) := by
      funext i
      dsimp only [y]
      have hmod_mi : (m + (i.val : ℤ)) % (p : ℤ) = ((r + i.val : ℕ) : ℤ) % (p : ℤ) := by
        have hrmod : (r : ℤ) % (p : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.add_emod, ← hr_eq, ← hrmod, ← Int.add_emod]
        push_cast
        rfl
      rw [hmod_mi]
      by_cases hrip : r + i.val < p
      · have h1 : ((r + i.val : ℕ) : ℤ) % (p : ℤ) = (r + i.val : ℕ) := by
          exact_mod_cast Nat.mod_eq_of_lt hrip
        rw [h1]
        congr 1
        omega
      · let t : ℕ := r + i.val - p
        have ht_lt : t < L - 1 := by omega
        have h2 : ((r + i.val : ℕ) : ℤ) % (p : ℤ) = ((t % p : ℕ) : ℤ) := by
          have : r + i.val = t + p := by omega
          rw [this]
          push_cast
          rw [Int.add_emod_right]
        rw [h2, ← hmod t ht_lt, hblock t ht_lt]
        congr 1
        dsimp only [t, p] at *
        omega
    rw [heq_word]
    exact hx ((a : ℤ) + r)
  exact ⟨y, hy_mem, p, hp1, hpN, hy_per⟩

/-! ### Part 2: Thue-Morse substitution subshift -/

private lemma thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  cases n with
  | zero => rfl
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos]
    conv_lhs => unfold thueMorse
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [if_pos hmod, hdiv]

private lemma thueMorse_two_mul_add_one (n : ℕ) : thueMorse (2 * n + 1) = !thueMorse n := by
  conv_lhs => unfold thueMorse
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private lemma thueMorse_pow2_add (r : ℕ) :
    ∀ (q i : ℕ), i < 2 ^ r →
      thueMorse (q * 2 ^ r + i) = xor (thueMorse q) (thueMorse i) := by
  induction r with
  | zero =>
    intro q i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [thueMorse]
  | succ r ih =>
    intro q i hi
    have hi2 : i / 2 < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    by_cases hpar : i % 2 = 0
    · have hq : q * 2 ^ (r + 1) = 2 * (q * 2 ^ r) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ r) 2]
      have heq : q * 2 ^ (r + 1) + i = 2 * (q * 2 ^ r + i / 2) := by omega
      have hieq : i = 2 * (i / 2) := by omega
      rw [heq, thueMorse_two_mul, ih q (i / 2) hi2]
      conv_rhs => rw [hieq, thueMorse_two_mul]
    · have hq : q * 2 ^ (r + 1) = 2 * (q * 2 ^ r) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ r) 2]
      have heq : q * 2 ^ (r + 1) + i = 2 * (q * 2 ^ r + i / 2) + 1 := by omega
      have hieq : i = 2 * (i / 2) + 1 := by omega
      rw [heq, thueMorse_two_mul_add_one, ih q (i / 2) hi2]
      conv_rhs => rw [hieq, thueMorse_two_mul_add_one]
      cases thueMorse q <;> cases thueMorse (i / 2) <;> rfl

private lemma thueMorse_flip (r : ℕ) :
    ∀ i : ℕ, i < 2 ^ r →
      thueMorse (2 ^ r - 1 - i) = if r % 2 = 0 then thueMorse i else !thueMorse i := by
  induction r with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ r ih =>
    intro i hi
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have hi2 : i / 2 < 2 ^ r := by omega
    by_cases hpar : i % 2 = 0
    · have h1 : 2 ^ (r + 1) - 1 - i = 2 * (2 ^ r - 1 - i / 2) + 1 := by omega
      have h2 : i = 2 * (i / 2) := by omega
      rw [h1, thueMorse_two_mul_add_one, ih (i / 2) hi2]
      conv_rhs => rw [h2, thueMorse_two_mul]
      by_cases hr : r % 2 = 0
      · have hr1 : (r + 1) % 2 ≠ 0 := by omega
        simp [hr, hr1]
      · have hr1 : (r + 1) % 2 = 0 := by omega
        simp [hr, hr1]
    · have h1 : 2 ^ (r + 1) - 1 - i = 2 * (2 ^ r - 1 - i / 2) := by omega
      have h2 : i = 2 * (i / 2) + 1 := by omega
      rw [h1, thueMorse_two_mul, ih (i / 2) hi2]
      conv_rhs => rw [h2, thueMorse_two_mul_add_one]
      by_cases hr : r % 2 = 0
      · have hr1 : (r + 1) % 2 ≠ 0 := by omega
        simp [hr, hr1]
      · have hr1 : (r + 1) % 2 = 0 := by omega
        simp [hr, hr1]

private lemma thueMorse_palindrome (s i : ℕ) (hi : i < 2 ^ (2 * s)) :
    thueMorse (2 ^ (2 * s) - 1 - i) = thueMorse i := by
  rw [thueMorse_flip (2 * s) i hi]
  simp

private lemma thueMorse_five : thueMorse 5 = false := by
  have h1 : thueMorse 1 = true := by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorse_two_mul_add_one]; simp [thueMorse]
  have h2 : thueMorse 2 = true := by simpa [h1] using thueMorse_two_mul 1
  simpa [h2] using thueMorse_two_mul_add_one 2

private lemma thueMorse_six : thueMorse 6 = false := by
  have h1 : thueMorse 1 = true := by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorse_two_mul_add_one]; simp [thueMorse]
  have h3 : thueMorse 3 = false := by simpa [h1] using thueMorse_two_mul_add_one 1
  simpa [h3] using thueMorse_two_mul 3

private lemma thueMorseSubshift_nonempty : thueMorseSubshift.Nonempty := by
  let x : ℤ → Bool := fun n => if 0 ≤ n then thueMorse n.toNat else thueMorse (-n - 1).toNat
  refine ⟨x, fun m len => ?_⟩
  let s : ℕ := m.natAbs + len + 1
  have hbound : m.natAbs + len < 2 ^ (2 * s) := by
    have h1 : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
    omega
  have hk_nn : 0 ≤ 6 * (2 ^ (2 * s) : ℤ) + m := by
    have : (m.natAbs : ℤ) < (2 ^ (2 * s) : ℤ) := by exact_mod_cast (by omega : m.natAbs < 2 ^ (2 * s))
    omega
  let k : ℕ := (6 * (2 ^ (2 * s) : ℤ) + m).toNat
  have hk_eq : (k : ℤ) = 6 * (2 ^ (2 * s) : ℤ) + m := Int.toNat_of_nonneg hk_nn
  refine ⟨k, fun i => ?_⟩
  dsimp only [x]
  by_cases hmi : 0 ≤ m + (i.val : ℤ)
  · rw [if_pos hmi]
    let t : ℕ := (m + (i.val : ℤ)).toNat
    have ht_eq : (t : ℤ) = m + (i.val : ℤ) := Int.toNat_of_nonneg hmi
    have ht_lt : t < 2 ^ (2 * s) := by
      have : t ≤ m.natAbs + i.val := by omega
      omega
    have hki : k + i.val = 6 * 2 ^ (2 * s) + t := by
      have : ((k + i.val : ℕ) : ℤ) = ((6 * 2 ^ (2 * s) + t : ℕ) : ℤ) := by
        push_cast; omega
      exact_mod_cast this
    rw [hki, thueMorse_pow2_add (2 * s) 6 t ht_lt, thueMorse_six, Bool.false_xor]
  · rw [if_neg hmi]
    let t : ℕ := (-(m + (i.val : ℤ)) - 1).toNat
    have ht_nn : 0 ≤ -(m + (i.val : ℤ)) - 1 := by omega
    have ht_eq : (t : ℤ) = -(m + (i.val : ℤ)) - 1 := Int.toNat_of_nonneg ht_nn
    have ht_lt : t < 2 ^ (2 * s) := by
      have : t ≤ m.natAbs := by omega
      omega
    have hsub_lt : 2 ^ (2 * s) - 1 - t < 2 ^ (2 * s) := by omega
    have hki : k + i.val = 5 * 2 ^ (2 * s) + (2 ^ (2 * s) - 1 - t) := by
      have hsum_nat : (2 ^ (2 * s) - 1 - t) + (t + 1) = 2 ^ (2 * s) := by omega
      have hsub_int : ((2 ^ (2 * s) - 1 - t : ℕ) : ℤ) = (2 ^ (2 * s) : ℤ) - 1 - (t : ℤ) := by
        have hcast : (((2 ^ (2 * s) - 1 - t) + (t + 1) : ℕ) : ℤ) = (2 ^ (2 * s) : ℤ) := by
          exact_mod_cast hsum_nat
        push_cast at hcast; omega
      have : ((k + i.val : ℕ) : ℤ) = ((5 * 2 ^ (2 * s) + (2 ^ (2 * s) - 1 - t) : ℕ) : ℤ) := by
        push_cast; rw [hsub_int]; omega
      exact_mod_cast this
    rw [hki, thueMorse_pow2_add (2 * s) 5 _ hsub_lt, thueMorse_five,
      thueMorse_palindrome s t ht_lt, Bool.false_xor]

private lemma thueMorse_no_cube (n : ℕ) :
    ¬ (thueMorse n = thueMorse (n + 1) ∧ thueMorse (n + 1) = thueMorse (n + 2)) := by
  intro ⟨h1, h2⟩
  by_cases hpar : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    have hn1 : n + 1 = 2 * (n / 2) + 1 := by omega
    rw [hn1, hn, thueMorse_two_mul, thueMorse_two_mul_add_one] at h1
    cases h : thueMorse (n / 2) <;> simp [h] at h1
  · have hn1 : n + 1 = 2 * (n / 2 + 1) := by omega
    have hn2 : n + 2 = 2 * (n / 2 + 1) + 1 := by omega
    rw [hn2, hn1, thueMorse_two_mul, thueMorse_two_mul_add_one] at h2
    cases h : thueMorse (n / 2 + 1) <;> simp [h] at h2

private lemma thueMorse_eq_succ_imp_odd {n : ℕ} (h : thueMorse n = thueMorse (n + 1)) :
    n % 2 = 1 := by
  by_contra hodd
  have heven : n % 2 = 0 := by omega
  have hn : n = 2 * (n / 2) := by omega
  have hn1 : n + 1 = 2 * (n / 2) + 1 := by omega
  rw [hn1, hn, thueMorse_two_mul, thueMorse_two_mul_add_one] at h
  cases hv : thueMorse (n / 2) <;> simp [hv] at h

private lemma thueMorse_exists_double_in_five (a : ℕ) :
    ∃ i : ℕ, i ≤ 3 ∧ thueMorse (a + i) = thueMorse (a + i + 1) := by
  by_contra hno
  have h0 : thueMorse a ≠ thueMorse (a + 1) := fun h => hno ⟨0, by omega, by simpa using h⟩
  have h1 : thueMorse (a + 1) ≠ thueMorse (a + 2) := fun h => hno ⟨1, by omega, h⟩
  have h2 : thueMorse (a + 2) ≠ thueMorse (a + 3) := fun h => hno ⟨2, by omega, h⟩
  have h3 : thueMorse (a + 3) ≠ thueMorse (a + 4) := fun h => hno ⟨3, by omega, h⟩
  have ha02 : thueMorse a = thueMorse (a + 2) := by
    cases hta : thueMorse a <;> cases htb : thueMorse (a + 1) <;> cases htc : thueMorse (a + 2) <;>
      simp_all
  have ha24 : thueMorse (a + 2) = thueMorse (a + 4) := by
    cases htc : thueMorse (a + 2) <;> cases htd : thueMorse (a + 3) <;> cases hte : thueMorse (a + 4) <;>
      simp_all
  by_cases hpar : a % 2 = 0
  · have e0 : thueMorse a = thueMorse (a / 2) := by
      have ha : a = 2 * (a / 2) := by omega
      exact (congrArg thueMorse ha).trans (thueMorse_two_mul (a / 2))
    have e2 : thueMorse (a + 2) = thueMorse (a / 2 + 1) := by
      rw [show a + 2 = 2 * (a / 2 + 1) by omega, thueMorse_two_mul]
    have e4 : thueMorse (a + 4) = thueMorse (a / 2 + 2) := by
      rw [show a + 4 = 2 * (a / 2 + 2) by omega, thueMorse_two_mul]
    rw [e0, e2] at ha02
    rw [e2, e4] at ha24
    exact thueMorse_no_cube (a / 2) ⟨ha02, ha24⟩
  · have e0 : thueMorse a = !thueMorse (a / 2) := by
      have ha : a = 2 * (a / 2) + 1 := by omega
      exact (congrArg thueMorse ha).trans (thueMorse_two_mul_add_one (a / 2))
    have e2 : thueMorse (a + 2) = !thueMorse (a / 2 + 1) := by
      rw [show a + 2 = 2 * (a / 2 + 1) + 1 by omega, thueMorse_two_mul_add_one]
    have e4 : thueMorse (a + 4) = !thueMorse (a / 2 + 2) := by
      rw [show a + 4 = 2 * (a / 2 + 2) + 1 by omega, thueMorse_two_mul_add_one]
    rw [e0, e2] at ha02
    rw [e2, e4] at ha24
    have hc1 : thueMorse (a / 2) = thueMorse (a / 2 + 1) := by
      cases h1' : thueMorse (a / 2) <;> cases h2' : thueMorse (a / 2 + 1) <;>
        rw [h1', h2'] at ha02 <;> simp_all
    have hc2 : thueMorse (a / 2 + 1) = thueMorse (a / 2 + 2) := by
      cases h1' : thueMorse (a / 2 + 1) <;> cases h2' : thueMorse (a / 2 + 2) <;>
        rw [h1', h2'] at ha24 <;> simp_all
    exact thueMorse_no_cube (a / 2) ⟨hc1, hc2⟩

private lemma thueMorse_overlap_free :
    ∀ (p : ℕ), 0 < p → ∀ (m : ℕ), ¬ (∀ i : ℕ, i ≤ p → thueMorse (m + i) = thueMorse (m + p + i)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp m hov
    by_cases hpar : p % 2 = 0
    · let q : ℕ := p / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < p := by omega
      apply ih q hq_lt hq_pos (m / 2)
      intro j hj
      have h2j : 2 * j ≤ p := by omega
      have hstep := hov (2 * j) h2j
      by_cases hm : m % 2 = 0
      · have e1 : m + 2 * j = 2 * (m / 2 + j) := by omega
        have e2 : m + p + 2 * j = 2 * (m / 2 + q + j) := by omega
        rw [e1, e2, thueMorse_two_mul, thueMorse_two_mul] at hstep
        exact hstep
      · have e1 : m + 2 * j = 2 * (m / 2 + j) + 1 := by omega
        have e2 : m + p + 2 * j = 2 * (m / 2 + q + j) + 1 := by omega
        rw [e1, e2, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at hstep
        cases h1' : thueMorse (m / 2 + j) <;> cases h2' : thueMorse (m / 2 + q + j) <;> simp_all
    · by_cases hp1 : p = 1
      · subst hp1
        exact thueMorse_no_cube m ⟨hov 0 (by omega), hov 1 (by omega)⟩
      · by_cases hp3 : p = 3
        · subst hp3
          have hdouble : ∀ i : ℕ, i ≤ 2 → thueMorse (m + i) ≠ thueMorse (m + i + 1) := by
            intro i hi heq
            have hodd1 := thueMorse_eq_succ_imp_odd heq
            have heq2 : thueMorse (m + 3 + i) = thueMorse (m + 3 + i + 1) := by
              have h1 := hov (i + 1) (by omega)
              rw [← hov i (by omega), heq]
              simpa [Nat.add_assoc] using h1
            have hodd2 := thueMorse_eq_succ_imp_odd heq2
            omega
          rcases thueMorse_exists_double_in_five m with ⟨i, hi, heq⟩
          by_cases hi2 : i ≤ 2
          · exact hdouble i hi2 heq
          · have hi3 : i = 3 := by omega
            subst hi3
            have h01 : thueMorse m = thueMorse (m + 1) := by
              have h0 := hov 0 (by omega)
              simp only [Nat.add_zero] at h0
              rw [h0, hov 1 (by omega)]
              simpa [Nat.add_assoc] using heq
            exact hdouble 0 (by omega) h01
        · have hp5 : 5 ≤ p := by omega
          rcases thueMorse_exists_double_in_five m with ⟨i, hi, heq⟩
          have hodd1 := thueMorse_eq_succ_imp_odd heq
          have heq2 : thueMorse (m + p + i) = thueMorse (m + p + i + 1) := by
            have h1 := hov (i + 1) (by omega)
            rw [← hov i (by omega), heq]
            simpa [Nat.add_assoc] using h1
          have hodd2 := thueMorse_eq_succ_imp_odd heq2
          omega

private lemma thueMorseSubshift_uniform_recurrence (k₀ len : ℕ) :
    ∃ B : ℕ, ∀ x ∈ thueMorseSubshift, ∀ m : ℤ,
      ∃ j : ℕ, j < B ∧ ∀ i : Fin len, x (m + j + i.val) = thueMorse (k₀ + i.val) := by
  let r : ℕ := k₀ + len + 1
  have hkl : k₀ + len < 2 ^ r := by
    have : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  refine ⟨4 * 2 ^ r, fun x hx m => ?_⟩
  rcases hx m (4 * 2 ^ r + len) with ⟨K, hK⟩
  let q : ℕ := K / 2 ^ r + 1
  have hqK : K ≤ q * 2 ^ r := by
    have h2pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hlt := Nat.lt_div_mul_add h2pos (a := K)
    dsimp only [q]
    have : (K / 2 ^ r + 1) * 2 ^ r = K / 2 ^ r * 2 ^ r + 2 ^ r := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq_upper : q * 2 ^ r ≤ K + 2 ^ r := by
    have hdiv := Nat.div_mul_le_self K (2 ^ r)
    dsimp only [q]
    have : (K / 2 ^ r + 1) * 2 ^ r = K / 2 ^ r * 2 ^ r + 2 ^ r := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hex : ∃ d : ℕ, d ≤ 2 ∧ thueMorse (q + d) = false := by
    by_contra hall
    have h0 : thueMorse q = true := by
      cases h : thueMorse q
      · exfalso; exact hall ⟨0, by omega, h⟩
      · rfl
    have h1 : thueMorse (q + 1) = true := by
      cases h : thueMorse (q + 1)
      · exfalso; exact hall ⟨1, by omega, h⟩
      · rfl
    have h2 : thueMorse (q + 2) = true := by
      cases h : thueMorse (q + 2)
      · exfalso; exact hall ⟨2, by omega, h⟩
      · rfl
    exact thueMorse_no_cube q ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  rcases hex with ⟨d, hd, hqd⟩
  let j : ℕ := (q + d) * 2 ^ r + k₀ - K
  have hj_lt : j < 4 * 2 ^ r := by
    have hmul : (q + d) * 2 ^ r = q * 2 ^ r + d * 2 ^ r := Nat.add_mul q d (2 ^ r)
    have hd2 : d * 2 ^ r ≤ 2 * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hd
    omega
  refine ⟨j, hj_lt, fun i => ?_⟩
  have hji_lt : j + i.val < 4 * 2 ^ r + len := by omega
  have hstep := hK ⟨j + i.val, hji_lt⟩
  have harg : m + (j : ℤ) + (i.val : ℤ) = m + ((j + i.val : ℕ) : ℤ) := by omega
  rw [harg, hstep]
  have hKji : K + (j + i.val) = (q + d) * 2 ^ r + (k₀ + i.val) := by
    have hmul : (q + d) * 2 ^ r ≥ q * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) (by omega)
    omega
  rw [hKji, thueMorse_pow2_add r (q + d) (k₀ + i.val) (by omega), hqd]
  simp

private lemma thueMorseSubshift_overlap_free_and_aperiodic :
    ∀ x ∈ thueMorseSubshift, IsOverlapFree x ∧ ¬ IsPeriodic1D x := by
  intro x hx
  have hov : IsOverlapFree x := by
    intro m p hp
    by_contra hall
    rcases hx m (2 * p + 1) with ⟨k, hk⟩
    apply thueMorse_overlap_free p hp k
    intro i hi
    have h1 := hk ⟨i, by omega⟩
    have h2 := hk ⟨p + i, by omega⟩
    have heq : x (m + (i : ℤ)) = x (m + (p : ℤ) + (i : ℤ)) := by
      by_contra hne
      exact hall ⟨i, hi, hne⟩
    have harg : m + ((p + i : ℕ) : ℤ) = m + (p : ℤ) + (i : ℤ) := by omega
    rw [harg] at h2
    rw [← h1, heq, h2]
    congr 1; dsimp only; omega
  refine ⟨hov, fun ⟨p, hp, hper⟩ => ?_⟩
  rcases hov 0 p hp with ⟨i, _, hne⟩
  have heq : x (0 + (p : ℤ) + (i : ℤ)) = x (0 + (i : ℤ)) := by
    have : 0 + (p : ℤ) + (i : ℤ) = (0 + (i : ℤ)) + (p : ℤ) := by omega
    rw [this, hper]
  exact hne heq.symm

/-! ### Part 3: 2D product Thue-Morse substitution subshift -/

private lemma part3_2d_strongly_aperiodic :
    thueMorseSubshift2D.Nonempty ∧
    ∀ x ∈ thueMorseSubshift2D, ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
      ∃ m n : ℤ, x (m + p, n + q) ≠ x (m, n) := by
  constructor
  · rcases thueMorseSubshift_nonempty with ⟨u, hu⟩
    exact ⟨fun p => (u p.1, u p.2), u, hu, u, hu, fun _ _ => rfl⟩
  · rintro x ⟨u, hu, v, hv, hx⟩ p q hpq
    by_contra hall
    rcases hpq with hp | hq
    · have hu_per : IsPeriodic1D u := by
        refine ⟨p.natAbs, Int.natAbs_pos.mpr hp, fun m => ?_⟩
        by_cases hpos : 0 ≤ p
        · have heq : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hpos
          rw [heq]
          have h0 : x (m + p, 0 + q) = x (m, 0) := by
            by_contra hne; exact hall ⟨m, 0, hne⟩
          have := congrArg Prod.fst h0
          simpa [hx] using this
        · have heq : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [heq]
          have h0 : x ((m + -p) + p, 0 + q) = x (m + -p, 0) := by
            by_contra hne; exact hall ⟨m + -p, 0, hne⟩
          have := congrArg Prod.fst h0
          have hm : m + -p + p = m := by omega
          simpa [hx, hm] using this.symm
      exact (thueMorseSubshift_overlap_free_and_aperiodic u hu).2 hu_per
    · have hv_per : IsPeriodic1D v := by
        refine ⟨q.natAbs, Int.natAbs_pos.mpr hq, fun n => ?_⟩
        by_cases hpos : 0 ≤ q
        · have heq : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hpos
          rw [heq]
          have h0 : x (0 + p, n + q) = x (0, n) := by
            by_contra hne; exact hall ⟨0, n, hne⟩
          have := congrArg Prod.snd h0
          simpa [hx] using this
        · have heq : (q.natAbs : ℤ) = -q := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [heq]
          have h0 : x (0 + p, (n + -q) + q) = x (0, n + -q) := by
            by_contra hne; exact hall ⟨0, n + -q, hne⟩
          have := congrArg Prod.snd h0
          have hn : n + -q + q = n := by omega
          simpa [hx, hn] using this.symm
      exact (thueMorseSubshift_overlap_free_and_aperiodic v hv).2 hv_per

end OMA.P_mo_452473

theorem OMA.solution : type_of% @OMA.S_mo_452473.main :=
  ⟨fun α _ L hL allowed X hX hne =>
    OMA.P_mo_452473.part1_sft1d_periodic α L hL allowed X hX hne,
   ⟨fun n => ⟨OMA.P_mo_452473.thueMorse_two_mul n,
              OMA.P_mo_452473.thueMorse_two_mul_add_one n⟩,
    OMA.P_mo_452473.thueMorseSubshift_nonempty,
    fun x hx s m len => by
      rcases hx (m + s) len with ⟨k, hk⟩
      exact ⟨k, fun i => by dsimp only; rw [show m + (i.val : ℤ) + s = m + s + (i.val : ℤ) by omega]; exact hk i⟩,
    fun k₀ len => OMA.P_mo_452473.thueMorseSubshift_uniform_recurrence k₀ len,
    OMA.P_mo_452473.thueMorseSubshift_overlap_free_and_aperiodic,
    fun L hL allowed hsft => by
      rcases OMA.P_mo_452473.part1_sft1d_periodic Bool L hL allowed thueMorseSubshift hsft
        OMA.P_mo_452473.thueMorseSubshift_nonempty with ⟨y, hy, p, hp1, _, hper⟩
      exact (OMA.P_mo_452473.thueMorseSubshift_overlap_free_and_aperiodic y hy).2
        ⟨p, by omega, hper⟩⟩,
   OMA.P_mo_452473.part3_2d_strongly_aperiodic⟩
