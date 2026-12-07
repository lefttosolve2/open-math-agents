import OMAStatements.S_mo_23017
import Mathlib

open OMA.S_mo_23017 Real

noncomputable def OMA.mo23017_r (A B C : ℝ) : ℝ → V := fun t => ![A * cos t, A * sin t, B * t + C]
noncomputable def OMA.mo23017_r1 (A B : ℝ) : ℝ → V := fun t => ![-(A * sin t), A * cos t, B]

theorem OMA.mo23017_hd (A B C t : ℝ) :
    HasDerivAt (OMA.mo23017_r A B C) (OMA.mo23017_r1 A B t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [OMA.mo23017_r, OMA.mo23017_r1] using (Real.hasDerivAt_cos t).const_mul A
  · simpa [OMA.mo23017_r, OMA.mo23017_r1] using (Real.hasDerivAt_sin t).const_mul A
  · simpa [OMA.mo23017_r, OMA.mo23017_r1] using ((hasDerivAt_id t).const_mul B).add_const C

theorem OMA.mo23017_hd2 (A B t : ℝ) :
    HasDerivAt (OMA.mo23017_r1 A B) ![-(A * cos t), -(A * sin t), 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [OMA.mo23017_r1, neg_mul] using (Real.hasDerivAt_sin t).const_mul (-A)
  · simpa [OMA.mo23017_r1] using (Real.hasDerivAt_cos t).const_mul A
  · simpa [OMA.mo23017_r1] using hasDerivAt_const t B

theorem OMA.mo23017_d1 (A B C : ℝ) : deriv (OMA.mo23017_r A B C) = OMA.mo23017_r1 A B :=
  funext fun t => (OMA.mo23017_hd A B C t).deriv

theorem OMA.mo23017_d2 (A B C t : ℝ) :
    deriv (deriv (OMA.mo23017_r A B C)) t = ![-(A * cos t), -(A * sin t), 0] := by
  rw [OMA.mo23017_d1]
  exact (OMA.mo23017_hd2 A B t).deriv

theorem OMA.mo23017_cd (A B C : ℝ) : ContDiff ℝ 2 (OMA.mo23017_r A B C) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [OMA.mo23017_r] <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_23017.main := by
  refine ⟨⟨1, 3, OMA.mo23017_r (1 / 2) 0 (1 / 2), one_pos, by norm_num, by norm_num,
    OMA.mo23017_cd _ _ _, ?_, ?_, ?_, ?_⟩, ⟨OMA.mo23017_r 1 1 0, OMA.mo23017_cd _ _ _, ?_, ?_, ?_, ?_⟩⟩
  · intro t
    simp only [quad, OMA.mo23017_r]
    simp
    nlinarith [sin_sq_add_cos_sq t]
  · intro t h
    rw [OMA.mo23017_d1] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [OMA.mo23017_r1] at h0 h1
    nlinarith [sin_sq_add_cos_sq t]
  · intro t
    refine ⟨1, 0, ?_⟩
    rw [OMA.mo23017_d1]
    funext i
    fin_cases i <;> simp [normal, OMA.mo23017_r1]
  · intro h
    obtain ⟨k, l, hkl⟩ := h 0
    rw [OMA.mo23017_d2, OMA.mo23017_d1] at hkl
    have h0 := congrFun hkl 0
    have h2 := congrFun hkl 2
    simp [normal, OMA.mo23017_r, OMA.mo23017_r1] at h0 h2
    rw [h2] at h0
    norm_num at h0
  · intro t
    simp only [quad, OMA.mo23017_r]
    simp
  · intro t h
    rw [OMA.mo23017_d1] at h
    have h2 := congrFun h 2
    simp [OMA.mo23017_r1] at h2
  · intro t
    refine ⟨0, -1, ?_⟩
    rw [OMA.mo23017_d2, OMA.mo23017_d1]
    funext i
    fin_cases i <;> simp [normal, OMA.mo23017_r, OMA.mo23017_r1]
  · intro t ⟨k, l, hkl⟩
    rw [OMA.mo23017_d1] at hkl
    have h0 := congrFun hkl 0
    have h1 := congrFun hkl 1
    have h2 := congrFun hkl 2
    simp [normal, OMA.mo23017_r, OMA.mo23017_r1] at h0 h1 h2
    subst h2
    simp at h0 h1
    have e0 := congrArg (· * sin t) h0
    have e1 := congrArg (· * cos t) h1
    nlinarith [sin_sq_add_cos_sq t]
