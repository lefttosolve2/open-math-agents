import OMAStatements.S_mo_294677
import Mathlib

open OMA.S_mo_294677

noncomputable def eT (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, t, 0], ![0, 1, 0], ![0, 0, 1]], by simp [Matrix.det_fin_three]⟩

noncomputable def yT (t : ℝ) (ht : t ≠ 0) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![t, 0, 0], ![0, 1, 0], ![0, 0, t⁻¹]], by
    simp [Matrix.det_fin_three, ht]⟩

lemma eT_yT (t : ℝ) (ht : t ≠ 0) : eT t * yT t ht = yT t ht * eT 1 := by
  have h : ((eT t * yT t ht : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      ((yT t ht * eT 1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [eT, yT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ht]
  exact Subtype.ext h

lemma eT_zero : eT 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eT, Matrix.one_apply]

lemma eT_one_ne : eT 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) ℝ => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  simp [eT, Matrix.one_apply] at this

lemma eT_cont : Continuous eT := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hc hnn hzero hinv
  refine ⟨d (eT 1) 1, ?_, ?_⟩
  · exact lt_of_le_of_ne (hnn _ _) (fun h => eT_one_ne ((hzero _ _).mp h.symm))
  · intro ε hε
    have hf : Continuous fun t => d (eT t) 1 := hc.comp eT_cont
    have h0' : d (eT 0) 1 < ε := by rw [eT_zero, (hzero 1 1).mpr rfl]; exact hε
    have hmem : (fun t => d (eT t) 1) ⁻¹' Set.Iio ε ∈ nhds (0 : ℝ) :=
      hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0')
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have ht : δ / 2 ≠ 0 := by positivity
    refine ⟨eT (δ / 2), yT (δ / 2) ht, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    · rw [eT_yT _ ht]
      have := hinv (eT 1) 1 (yT (δ / 2) ht)
      rw [mul_one] at this
      exact this
