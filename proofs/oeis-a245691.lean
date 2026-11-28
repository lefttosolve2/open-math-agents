import OMAStatements.S_oeis_a245691
import Mathlib

namespace OMA.P245691

open OMA.S_oeis_a245691

lemma T_succ (n k : ℕ) : T n (k + 1) = step^[k] (3 * n) := rfl

lemma traj_inv (n : ℕ) (hn : 1 ≤ n) : ∀ k : ℕ,
    1 ≤ collatz^[k] n ∧
      (step^[k] (3 * n) = 3 * collatz^[k] n ∨
        ∃ c : ℕ, c % 2 = 1 ∧ 1 ≤ c ∧ collatz^[k] n = 3 * c + 1 ∧
          step^[k] (3 * n) = (3 * c + 1) / 2) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, Or.inl ?_⟩
    · simpa using hn
    · simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨h1, h | ⟨c, hc1, hc2, hc3, hc4⟩⟩ := ih
    · rw [h]
      generalize collatz^[k] n = c at h1 ⊢
      unfold collatz step
      by_cases hpar : c % 2 = 0
      · refine ⟨?_, Or.inl ?_⟩ <;> (split_ifs <;> omega)
      · refine ⟨?_, Or.inr ⟨c, by omega, h1, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
    · rw [hc3, hc4]
      unfold collatz step
      refine ⟨?_, Or.inl ?_⟩ <;> (split_ifs <;> omega)

lemma pointwise (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    step^[k] (3 * n) = 6 ↔ collatz^[k + 1] n = 1 := by
  simp only [Function.iterate_succ_apply']
  obtain ⟨h1, h | ⟨c, hc1, hc2, hc3, hc4⟩⟩ := traj_inv n hn k
  · rw [h]
    generalize collatz^[k] n = c at h1 ⊢
    unfold collatz
    split_ifs <;> constructor <;> intro hh <;> omega
  · rw [hc3, hc4]
    unfold collatz
    split_ifs <;> constructor <;> intro hh <;> omega

end OMA.P245691

open OMA.S_oeis_a245691 OMA.P245691 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245691.main := by
  intro n hn k
  have hS : {j : ℕ | 1 ≤ j ∧ T n j = 6} = {j : ℕ | collatz^[j] n = 1} := by
    ext j
    show (1 ≤ j ∧ T n j = 6) ↔ collatz^[j] n = 1
    cases j with
    | zero =>
      constructor
      · rintro ⟨h, _⟩
        omega
      · intro h
        have h' : n = 1 := h
        omega
    | succ j =>
      rw [T_succ]
      constructor
      · rintro ⟨_, h⟩
        exact (pointwise n (by omega) j).mp h
      · intro h
        exact ⟨by omega, (pointwise n (by omega) j).mpr h⟩
  rw [hS]
