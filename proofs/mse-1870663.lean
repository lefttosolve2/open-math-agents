import OMAStatements.S_mse_1870663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1870663.main := by
  rintro a b c ha hb hc ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
  have key : ∀ p q : ℝ, 0 < p → 1 < p / q → p / q < 2 → p < 2 * q := by
    intro p q hp hlo hhi
    have hq : 0 < q := by
      by_contra hq
      push_neg at hq
      have : p / q ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨hp.le, hq⟩)
      linarith
    rw [div_lt_iff₀ hq] at hhi
    linarith
  have e1 := key _ _ (by linarith) h1 h2
  have e2 := key _ _ (by linarith) h3 h4
  have e3 := key _ _ (by linarith) h5 h6
  linarith
