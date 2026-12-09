import OMAStatements.S_mo_105627

open OMA.S_mo_105627

lemma jb_unit (z : ℂ) :
    IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![(1:ℂ), 1; 0, 1]) ↔ z ≠ 1 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![(1:ℂ), 1; 0, 1]).det = (z - 1) * (z - 1) := by
    rw [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.det_fin_two]
    simp
  rw [h, isUnit_iff_ne_zero]
  constructor
  · intro h1 h2
    apply h1
    rw [h2]; ring
  · intro h1 h2
    apply h1
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linear_combination h3

lemma jb_spec : spectrum ℂ (!![(1:ℂ), 1; 0, 1]) = {1} := by
  ext z
  rw [spectrum.mem_iff, jb_unit]
  simp

lemma jb_rad : spectralRadius ℂ (!![(1:ℂ), 1; 0, 1]) = 1 := by
  unfold spectralRadius
  rw [jb_spec]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_105627.main := by
  refine ⟨!![(1:ℂ), 1; 0, 1], 1, 1, ?_, ?_, ?_, ?_⟩
  · rw [jb_rad]; exact zero_lt_one
  · ext z
    simp only [psp, jb_spec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact h.1
    · intro h
      subst h
      refine ⟨rfl, ?_⟩
      rw [jb_rad]; simp
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro z
      simp only [sub_self, add_zero, Set.mem_singleton_iff, mul_one]
      rw [jb_unit]; simp
    · intro z
      simp only [sub_self, mul_zero, zero_add, Set.mem_singleton_iff, jb_spec]
      simp
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this
