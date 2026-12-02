import OMAStatements.S_mse_1054659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1054659.main := by
  intro G _ A B
  refine ⟨fun x => ⟨1, A.one_mem, 1, B.one_mem, by simp⟩, ?_, ?_⟩
  · rintro x y ⟨a, ha, b, hb, h⟩
    exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by subst h; group⟩
  · rintro x y z ⟨a, ha, b, hb, h⟩ ⟨c, hc, d, hd, h'⟩
    exact ⟨c * a, A.mul_mem hc ha, b * d, B.mul_mem hb hd, by subst h; subst h'; group⟩
