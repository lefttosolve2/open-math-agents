import OMAStatements.S_mse_3466870
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3466870.main := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact ⟨1, one_pos, fun _ => 1, fun _ => one_pos, by simp⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := ih h0
      refine ⟨5 * a, by omega, (Fin.cons (4 * a) (fun i => 3 * b i) : Fin (n + 1) → ℕ), ?_, ?_⟩
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp only [Fin.cons_zero]
          omega
        · simp only [Fin.cons_succ]
          have := hb j
          omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h9 : ∑ i : Fin n, (3 * b i) ^ 2 = 9 * ∑ i : Fin n, b i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [h9, ← hab]
        ring
