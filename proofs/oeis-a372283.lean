import OMAStatements.S_oeis_a372283
import Mathlib

namespace OMA.A372283proof
open OMA.S_oeis_a372283

theorem ltp (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]; omega

theorem OP : ∀ f n, 0 < n → ∃ t, C^[t] n = oddPart f n ∧ ∀ s < t, (C^[s] n) % 2 = 0 := by
  intro f
  induction f with
  | zero => intro n _; exact ⟨0, rfl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro n hn
    by_cases h : n % 2 = 0
    · have hC : C n = n / 2 := by unfold C; rw [if_pos h]
      obtain ⟨t, ht, hs⟩ := ih (n / 2) (by omega)
      refine ⟨t + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hC, ht]
        simp only [oddPart, if_pos h]
      · intro s hs'
        rcases s with _ | s
        · simpa using h
        · rw [Function.iterate_succ_apply, hC]
          exact hs s (by omega)
    · exact ⟨0, by simp only [oddPart, if_neg h, Function.iterate_zero, id],
        fun s hs => absurd hs (Nat.not_lt_zero _)⟩

theorem OPodd : ∀ f n, 0 < n → n ≤ 2 ^ f → oddPart f n % 2 = 1 := by
  intro f
  induction f with
  | zero =>
    intro n h1 h2
    simp only [pow_zero] at h2
    simp only [oddPart]
    omega
  | succ f ih =>
    intro n h1 h2
    by_cases h : n % 2 = 0
    · simp only [oddPart, if_pos h]
      exact ih _ (by omega) (by rw [pow_succ] at h2; omega)
    · simp only [oddPart, if_neg h]
      omega

theorem Rodd (x : ℕ) : R x % 2 = 1 := by
  unfold R
  exact OPodd _ _ (by omega) (ltp _)

theorem Rlem (x : ℕ) (hx : x % 2 = 1) :
    ∃ t, 0 < t ∧ C^[t] x = R x ∧ ∀ s, 0 < s → s < t → (C^[s] x) % 2 = 0 := by
  have hCx : C x = 3 * x + 1 := by unfold C; rw [if_neg (by omega)]
  obtain ⟨t, ht, hs⟩ := OP (3 * x + 1) (3 * x + 1) (by omega)
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hCx, ht]
    rfl
  · intro s h0 hs'
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [Function.iterate_succ_apply, hCx]
    exact hs s' (by omega)

theorem thm : type_of% @OMA.S_oeis_a372283.main := by
  constructor
  · intro hC k hk
    have aux : ∀ j x, x % 2 = 1 → C^[j] x = 1 → ∃ i, R^[i] x = 1 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro x hx hj
        by_cases h1 : x = 1
        · exact ⟨0, by simp [h1]⟩
        obtain ⟨t, ht0, ht, hs⟩ := Rlem x hx
        by_cases hjt : j < t
        · exfalso
          rcases Nat.eq_zero_or_pos j with h | h
          · subst h
            simp at hj
            exact h1 hj
          · have := hs j h hjt
            rw [hj] at this
            omega
        · obtain ⟨d, rfl⟩ : ∃ d, j = d + t := ⟨j - t, by omega⟩
          rw [Function.iterate_add_apply, ht] at hj
          obtain ⟨i, hi⟩ := ih d (by omega) (R x) (Rodd x) hj
          exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩
    obtain ⟨j, hj⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨i, hi⟩ := aux j (2 * k - 1) (by omega) hj
    exact ⟨i + 1, by omega, by simpa [A] using hi⟩
  · intro hR m hm
    obtain ⟨t, ht, -⟩ := OP m m hm
    have hodd := OPodd m m hm (ltp m)
    generalize hO : oddPart m m = o at ht hodd
    obtain ⟨n, hn, hA⟩ := hR ((o + 1) / 2) (by omega)
    have h2 : 2 * ((o + 1) / 2) - 1 = o := by omega
    simp only [A, h2] at hA
    have key : ∀ i y, y % 2 = 1 → ∃ j, C^[j] y = R^[i] y := by
      intro i
      induction i with
      | zero => intro y _; exact ⟨0, rfl⟩
      | succ i ih =>
        intro y hy
        obtain ⟨j', hj'⟩ := ih (R y) (Rodd y)
        obtain ⟨t', _, ht', _⟩ := Rlem y hy
        exact ⟨j' + t', by rw [Function.iterate_add_apply, ht', hj', Function.iterate_succ_apply]⟩
    obtain ⟨j, hj⟩ := key (n - 1) o hodd
    exact ⟨j + t, by rw [Function.iterate_add_apply, ht, hj, hA]⟩

end OMA.A372283proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372283.main := OMA.A372283proof.thm
