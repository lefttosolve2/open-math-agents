import OMAStatements.S_mo_227873
import Mathlib

open scoped Matrix.Norms.Frobenius
open OMA.S_mo_227873

theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  intro 𝕜 _ m n A B ε δ hε hδ h
  have key : ∀ (A B : Matrix (Fin m) (Fin n) 𝕜) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ), dist A B ≤ δ →
      toleranceRank A (ε + δ) (add_nonneg hε hδ) ≤ toleranceRank B ε hε := by
    intro A B ε δ hε hδ hAB
    classical
    unfold toleranceRank
    obtain ⟨C, hC, hCr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜, dist B C ≤ ε ∧ C.rank = k from
      ⟨B.rank, B, by simpa using hε, rfl⟩)
    apply Nat.find_min'
    refine ⟨C, ?_, hCr⟩
    calc dist A C ≤ dist A B + dist B C := dist_triangle _ _ _
      _ ≤ δ + ε := add_le_add hAB hC
      _ = ε + δ := add_comm _ _
  refine ⟨?_, key A B ε δ hε hδ h, key B A ε δ hε hδ (by rwa [dist_comm])⟩
  classical
  unfold toleranceRank
  obtain ⟨C, hC, hCr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜, dist A C ≤ 0 ∧ C.rank = k from
    ⟨A.rank, A, by simp, rfl⟩)
  have : C = A := (dist_le_zero.mp hC).symm
  subst this
  exact hCr.symm
