import OMAReductions.R_OeisA81091_conjectureA81091_R1
import Mathlib

open OeisA81091

lemma hA : A 1048609 := by
  unfold A isPrimeBitsSet
  refine ⟨by norm_num, by decide +kernel⟩

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R1.H1 := by
  intro M hM
  exact ⟨1048609, by omega, le_trans (by norm_num : 1048609 ≤ 2 ^ 21) (Nat.pow_le_pow_right (by norm_num) (by norm_num)), hA⟩
