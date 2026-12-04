import OMAStatements.S_mo_217402
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hf' h
  have hc : IsCoprime (q * n) f := hq.mul_left hf'
  rw [h] at hc
  obtain ⟨u, v, huv⟩ := hc
  have h1 : f * (u * m + v) = 1 := by linear_combination huv
  exact ⟨⟨f, u * m + v, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
