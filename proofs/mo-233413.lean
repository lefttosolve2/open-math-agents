import OMAStatements.S_mo_233413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨?_, ?_⟩
  · exact Subtype.connectedSpace (isConnected_Icc zero_le_one)
  · rintro ⟨mul, h⟩
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have ho : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
    have key : ∀ (zero one : OMA.S_mo_233413.I), zero.val = 0 → one.val = 1 → False := by
      intro zero one hzv hov
      have h1 := (h (ContinuousMap.const _ zero) (ContinuousMap.const _ one) one).1
      have h2 := (h (ContinuousMap.const _ zero) (ContinuousMap.const _ one) zero).2
      have e : OMA.S_mo_233413.leftHalf one = OMA.S_mo_233413.rightHalf zero := by
        apply Subtype.ext
        simp [OMA.S_mo_233413.leftHalf, OMA.S_mo_233413.rightHalf, hzv, hov]
      rw [e] at h1
      have h3 : zero = one := by
        have h4 := h1.symm.trans h2
        simpa using h4
      have h5 : (0 : ℝ) = 1 := by
        rw [← hzv, ← hov, h3]
      exact zero_ne_one h5
    exact key ⟨0, hz⟩ ⟨1, ho⟩ rfl rfl
