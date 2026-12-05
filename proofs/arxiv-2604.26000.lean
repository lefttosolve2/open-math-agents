import OMAStatements.S_arxiv_2604_26000
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope hp start hs
  constructor
  · rintro ⟨length, finish, hl, hf, he⟩
    have hlen : length ≠ 0 := ne_of_gt hl
    have hcoeff : slope = (start / length) • (-p) + (finish / length) • q := by
      apply (smul_right_injective V hlen)
      dsimp
      rw [smul_add, smul_smul, smul_smul]
      field_simp [hlen]
      rw [← he]
      norm_num
    exact ⟨start / length, finish / length, by positivity, by positivity, hcoeff⟩
  · rintro ⟨a, b, ha, hb, hsl⟩
    have ha0 : a ≠ 0 := ne_of_gt ha
    refine ⟨start / a, start * b / a, by positivity, by positivity, ?_⟩
    rw [hsl]
    simp only [smul_add, smul_smul]
    field_simp [ha0]
    module
