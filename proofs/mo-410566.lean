import OMAStatements.S_mo_410566
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_410566 (blockA)

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA11 hblock v1
  have htop : ∀ (w : Fin m ⊕ Unit → ℝ),
      ((blockA A11 a12 a21 α).mulVec w) ∘ Sum.inl =
        A11.mulVec (w ∘ Sum.inl) + w (Sum.inr ()) • a12 := by
    intro w
    funext i
    simp only [Function.comp_apply, blockA, Matrix.fromBlocks_mulVec, Sum.elim_inl,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, Fintype.sum_unique,
      Function.comp_apply]
    exact mul_comm (a12 i) (w (Sum.inr ()))
  constructor
  · intro h
    have h0 := htop (Sum.elim v1 (fun _ : Unit => (1 : ℝ)))
    rw [h] at h0
    have hcomp : (Sum.elim v1 (fun _ : Unit => (1 : ℝ))) ∘ Sum.inl = v1 := rfl
    rw [hcomp, Sum.elim_inr, one_smul] at h0
    change (0 : Fin m → ℝ) = A11.mulVec v1 + a12 at h0
    exact h0.symm
  · intro hv1
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hblock
    have hw_top : A11.mulVec (w ∘ Sum.inl) + w (Sum.inr ()) • a12 = 0 := by
      have h0 := htop w
      rw [hw_ker] at h0
      change (0 : Fin m → ℝ) = _ at h0
      exact h0.symm
    have hA11_ker : ∀ u : Fin m → ℝ, A11.mulVec u = 0 → u = 0 := by
      intro u hu
      by_contra hne
      exact hA11 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hu⟩)
    have hc_ne : w (Sum.inr ()) ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul, add_zero] at hw_top
      have hw1 : w ∘ Sum.inl = 0 := hA11_ker _ hw_top
      apply hw_ne
      funext x
      rcases x with i | ⟨⟩
      · exact congrFun hw1 i
      · exact hc0
    set c : ℝ := w (Sum.inr ())
    have hv_eq : c⁻¹ • (w ∘ Sum.inl) = v1 := by
      have hsub : A11.mulVec (c⁻¹ • (w ∘ Sum.inl) - v1) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        have h1 : c⁻¹ • (A11.mulVec (w ∘ Sum.inl) + c • a12) = 0 := by
          rw [hw_top, smul_zero]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h1
        have h2 : c⁻¹ • A11.mulVec (w ∘ Sum.inl) = -a12 := eq_neg_of_add_eq_zero_left h1
        have h3 : A11.mulVec v1 = -a12 := eq_neg_of_add_eq_zero_left hv1
        rw [h2, h3, sub_self]
      exact sub_eq_zero.mp (hA11_ker _ hsub)
    have hvec : Sum.elim v1 (fun _ => 1) = c⁻¹ • w := by
      funext x
      rcases x with i | ⟨⟩
      · have hi := congrFun hv_eq i
        simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hi
        simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
        exact hi.symm
      · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        exact (inv_mul_cancel₀ hc_ne).symm
    rw [hvec, Matrix.mulVec_smul, hw_ker, smul_zero]
