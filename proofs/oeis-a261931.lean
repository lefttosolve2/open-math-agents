import OMAStatements.S_oeis_a261931
import Mathlib

private lemma build_len (k : ℕ) : (OMA.S_oeis_a261931.build k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [OMA.S_oeis_a261931.build, OMA.S_oeis_a261931.step, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_oeis_a261931.a261931
  have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
  rw [hdiv, OMA.S_oeis_a261931.build, OMA.S_oeis_a261931.step]
  have hlen : (OMA.S_oeis_a261931.build k).length = 2 * (k + 1) := by
    have := build_len k
    omega
  simp [List.getD, hlen]
