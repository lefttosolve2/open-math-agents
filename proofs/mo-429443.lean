import OMAStatements.S_mo_429443
import Mathlib

private lemma not_uc_exp : ¬ UniformContinuous Real.exp := by
  intro h
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuous_iff.mp h 1 zero_lt_one
  let x := Real.log (2 / d)
  have hx : Real.exp x = 2 / d := Real.exp_log (by positivity)
  have hdist : dist (x + d/2) x < d := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hh := H hdist
  rw [Real.dist_eq, Real.exp_add, hx] at hh
  have ha := (le_abs_self _).trans_lt hh
  have hb := Real.add_one_le_exp (d/2)
  field_simp [ne_of_gt hd] at ha
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  constructor
  · rw [UniformSpace.toTopologicalSpace_comap]
    exact Real.isOpenEmbedding_exp.isInducing.eq_induced.symm
  · intro h
    apply not_uc_exp
    have hu : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp inferInstance) inferInstance Real.exp := uniformContinuous_comap
    rwa [h] at hu
