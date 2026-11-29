import OMAReductions.R_OeisA81091_conjectureA81091_R1
import Mathlib
theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R1.H1 := by
  intro M hM
  have hb : (1048609 : ℕ) ≤ 2 ^ 301 :=
    le_trans (by norm_num : (1048609 : ℕ) ≤ 2 ^ 21) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  refine ⟨1048609, by omega, hb, ?_⟩
  unfold OeisA81091.A OeisA81091.isPrimeBitsSet
  refine ⟨by norm_num, by decide⟩
