import OMAStatements.S_mo_466405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  have key : ∀ {n : ℕ} (L : Fin n → ℝ), 0 < ∑ i, L i →
      OMA.S_mo_466405.ky L = (n : ℝ) := by
    intro n L hL
    unfold OMA.S_mo_466405.ky
    apply IsGreatest.csSup_eq
    refine ⟨⟨⟨by positivity, le_rfl⟩, ?_⟩, fun d hd => hd.1.2⟩
    have : ∀ i : Fin n, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) = 1 := by
      intro i
      have : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      rw [min_eq_left]
      exact le_max_of_le_right (by linarith)
    simp only [this, one_mul]; exact hL.le
  refine ⟨fun L hL => key L hL, fun L hL => ?_⟩
  exact_mod_cast key L (by simpa using hL)
