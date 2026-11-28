import OMAStatements.S_oeis_a171949
import Mathlib

/-!
# A171949: losing positions of Mark-4 are 0 and the n with v2(n) mod 4 in {2, 3}

Write T(n) for 0 < n and v2(n) mod 4 >= 2. By strong induction, n is losing exactly when
n = 0 or T(n): for 1 <= n <= 3 the move to 0 wins; for n = 4q + r with r > 0 exactly one of
4q and q satisfies T, since v2(4q) = v2(q) + 2, so a losing move exists; for n = 4q the moves
n - 1, n - 2, n - 3 are not multiples of 4 and the last move goes to q, so n is losing iff
not T(q), iff T(4q). Counting then shifts the enumeration by the extra losing position 0.
-/

namespace A171949Proof
open OMA.S_oeis_a171949
open Classical

/-- The 2-adic valuation is at least 2 modulo 4. -/
def T (n : ℕ) : Prop := 0 < n ∧ 2 ≤ padicValNat 2 n % 4

lemma trailing_iff (n : ℕ) : trailing n ↔ T n := by
  unfold trailing T
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, by rwa [Nat.factorization_def n Nat.prime_two] at h⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, by rwa [Nat.factorization_def n Nat.prime_two]⟩

lemma losing_iff (n : ℕ) : losing n ↔ ∀ m : ℕ, m < n → (n ≤ m + 3 ∨ m = n / 4) → ¬ losing m := by
  rw [losing]

lemma v_mul4 (q : ℕ) (hq : 0 < q) : padicValNat 2 (4 * q) = padicValNat 2 q + 2 := by
  rw [padicValNat.mul (by norm_num) (by omega)]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  omega

lemma v_odd (n : ℕ) (h : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma v_two_mod (n : ℕ) (h : n % 4 = 2) : padicValNat 2 n = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * (2 * q + 1) := ⟨n / 4, by omega⟩
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    v_odd _ (by omega)]

lemma notT_of_not4 (n : ℕ) (h : n % 4 ≠ 0) : ¬ T n := by
  rintro ⟨_, h2⟩
  rcases Nat.mod_two_eq_zero_or_one n with h1 | h1
  · rw [v_two_mod n (by omega)] at h2; omega
  · rw [v_odd n h1] at h2; omega

lemma T_mul4 (q : ℕ) (hq : 0 < q) : T (4 * q) ↔ ¬ T q := by
  unfold T
  rw [v_mul4 q hq]
  constructor
  · rintro ⟨_, h⟩ ⟨_, h'⟩; omega
  · intro h; refine ⟨by omega, ?_⟩
    have : ¬ 2 ≤ padicValNat 2 q % 4 := fun h' => h ⟨hq, h'⟩
    omega

theorem losing_char : ∀ n : ℕ, losing n ↔ (n = 0 ∨ T n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [losing_iff]
    by_cases h0 : n = 0
    · subst h0; simp
    by_cases h3 : n ≤ 3
    · have hT : ¬ T n := notT_of_not4 n (by omega)
      simp only [h0, hT, or_self, iff_false, not_forall, not_not]
      exact ⟨0, by omega, Or.inl (by omega), (ih 0 (by omega)).mpr (Or.inl rfl)⟩
    push_neg at h3
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hq : 0 < q := by omega
    have hdiv : (4 * q + r) / 4 = q := by omega
    rcases Nat.lt_or_ge 0 r with hr0 | hr0
    · -- r ≠ 0: one of 4q and q is losing
      have hT : ¬ T (4 * q + r) := notT_of_not4 _ (by omega)
      simp only [h0, hT, or_self, iff_false, not_forall, not_not]
      by_cases hTq : T q
      · exact ⟨q, by omega, Or.inr hdiv.symm, (ih q (by omega)).mpr (Or.inr hTq)⟩
      · exact ⟨4 * q, by omega, Or.inl (by omega),
          (ih (4 * q) (by omega)).mpr (Or.inr ((T_mul4 q hq).mpr hTq))⟩
    · have hr' : r = 0 := by omega
      subst hr'
      simp only [add_zero] at hdiv ⊢
      rw [T_mul4 q hq]
      simp only [show 4 * q ≠ 0 by omega, false_or]
      constructor
      · intro h hTq
        exact h q (by omega) (Or.inr hdiv.symm) ((ih q (by omega)).mpr (Or.inr hTq))
      · intro hTq m hm hmv hl
        rcases hmv with hmv | hmv
        · have := (ih m hm).mp hl
          rcases this with h | h
          · omega
          · exact notT_of_not4 m (by omega) h
        · rw [hdiv] at hmv; subst hmv
          rcases (ih m hm).mp hl with h | h
          · omega
          · exact hTq h

lemma T_inf : (setOf T).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨2 ^ (4 * N + 2), ?_, ?_⟩
  · show T (2 ^ (4 * N + 2))
    refine ⟨by positivity, ?_⟩
    rw [padicValNat.prime_pow]; omega
  · calc N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 2 ^ (4 * N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma count_losing (t : ℕ) : Nat.count losing (t + 1) = Nat.count T (t + 1) + 1 := by
  induction t with
  | zero =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero, Nat.count_zero]
    have h1 : losing 0 := (losing_char 0).mpr (Or.inl rfl)
    have h2 : ¬ T 0 := fun h => by simp [T] at h
    simp [h1, h2]
  | succ t ih =>
    rw [Nat.count_succ losing (t + 1), ih, Nat.count_succ T (t + 1)]
    have e : losing (t + 1) ↔ T (t + 1) := by rw [losing_char]; simp
    by_cases h : T (t + 1)
    · rw [if_pos h, if_pos (e.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (e.mp h'))]

theorem result : type_of% @OMA.S_oeis_a171949.main := by
  intro k
  have hT : Nat.nth trailing k = Nat.nth T k := by
    rw [show trailing = T from funext fun n => propext (trailing_iff n)]
  rw [hT]
  set t := Nat.nth T k with ht
  have hmem : T t := Nat.nth_mem_of_infinite T_inf k
  have hcnt : Nat.count T t = k := Nat.count_nth_of_infinite T_inf k
  have hpos : 0 < t := hmem.1
  have hl : losing t := (losing_char t).mpr (Or.inr hmem)
  have hc : Nat.count losing t = k + 1 := by
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs] at hcnt ⊢
    rw [count_losing, hcnt]
  rw [← hc]
  exact Nat.nth_count hl

end A171949Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a171949.main := A171949Proof.result
