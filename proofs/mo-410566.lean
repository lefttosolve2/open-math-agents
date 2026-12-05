import OMAStatements.S_mo_410566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hdet hA v1
  have hcol : ∀ y : Unit → ℝ, (Matrix.replicateCol Unit a12).mulVec y = y () • a12 := by
    intro y
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro h
    unfold OMA.S_mo_410566.blockA at h
    rw [Matrix.fromBlocks_mulVec] at h
    have h' := congrArg (fun w : Fin m ⊕ Unit → ℝ => w ∘ Sum.inl) h
    simp only [Sum.elim_comp_inl] at h'
    rw [hcol] at h'
    simpa using h'
  · intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
    have hw' := hw
    unfold OMA.S_mo_410566.blockA at hw'
    rw [Matrix.fromBlocks_mulVec] at hw'
    have h' := congrArg (fun w : Fin m ⊕ Unit → ℝ => w ∘ Sum.inl) hw'
    simp only [Sum.elim_comp_inl] at h'
    rw [hcol] at h'
    have ha12 : a12 = - A11.mulVec v1 := eq_neg_of_add_eq_zero_right h
    have hker : A11.mulVec (w ∘ Sum.inl - w (Sum.inr ()) • v1) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      have this2 : A11.mulVec (w ∘ Sum.inl) + w (Sum.inr ()) • a12 = 0 := by simpa using h'
      rw [ha12, smul_neg, ← sub_eq_add_neg] at this2
      exact this2
    have hw1 : w ∘ Sum.inl = w (Sum.inr ()) • v1 :=
      sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet hker)
    have hwx : w = w (Sum.inr ()) • Sum.elim v1 (fun _ => (1 : ℝ)) := by
      funext i
      rcases i with i | ⟨⟩
      · have h3 := congrFun hw1 i
        simpa using h3
      · simp
    have hs0 : w (Sum.inr ()) ≠ 0 := by
      intro h0
      apply hw0
      rw [hwx, h0, zero_smul]
    rw [hwx, Matrix.mulVec_smul] at hw
    exact (smul_eq_zero.mp hw).resolve_left hs0
