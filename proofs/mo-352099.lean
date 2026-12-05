import OMAStatements.S_mo_352099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n
  dsimp only
  refine ⟨fun i => by positivity, ?_, fun i j => by simp⟩
  intro i j h
  have hm : ((i.val : ℝ) + 1, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1)^2} := by simp
  have hmj : ((i.val : ℝ) + 1, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((j.val : ℝ) + 1)^2} := by
    field_simp at *
    grind
  change ((i.val : ℝ) + 1)^2 + 0^2 = ((j.val : ℝ) + 1)^2 at hmj
  apply Fin.ext
  have he : (i.val : ℝ) = (j.val : ℝ) := by
    rcases lt_trichotomy (i.val : ℝ) (j.val : ℝ) with hl | he | hg
    · nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < (j.val : ℝ) + i.val + 2 by positivity)]
    · exact he
    · nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < (j.val : ℝ) + i.val + 2 by positivity)]
  exact_mod_cast he
