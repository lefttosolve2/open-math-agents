import OMAStatements.S_arxiv_1907_04714
import Mathlib

-- Lemma isometrylemma of arXiv:1907.04714 for Hilbert spaces. ‖x‖ = ‖a b x‖ ≤ ‖b x‖ ≤ ‖x‖, so b is
-- an isometry (b* b = 1). With c = a - b*, c b = 0, a* = b + c*, and ⟪b y, c* y⟫ = ⟪c b y, y⟫ = 0, so
-- ‖y‖² ≥ ‖a* y‖² = ‖b y‖² + ‖c* y‖² = ‖y‖² + ‖c* y‖²; hence c* = 0 and a = b*.

namespace OMA.Proof_arxiv_1907_04714

open ContinuousLinearMap

theorem main_proof : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : E →L[ℂ] F) (b : F →L[ℂ] E), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    a.comp b = ContinuousLinearMap.id ℂ F →
    (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F ∧
      a = ContinuousLinearMap.adjoint b := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hab' : ∀ x, a (b x) = x := fun x => by
    have := congrArg (fun T : F →L[ℂ] F => T x) hab; simpa using this
  have hiso : ∀ x, ‖b x‖ = ‖x‖ := by
    intro x
    apply le_antisymm
    · calc ‖b x‖ ≤ ‖b‖ * ‖x‖ := b.le_opNorm x
        _ ≤ 1 * ‖x‖ := by gcongr
        _ = ‖x‖ := one_mul _
    · calc ‖x‖ = ‖a (b x)‖ := by rw [hab']
        _ ≤ ‖a‖ * ‖b x‖ := a.le_opNorm _
        _ ≤ 1 * ‖b x‖ := by gcongr
        _ = ‖b x‖ := one_mul _
  have h1 : (adjoint b).comp b = ContinuousLinearMap.id ℂ F :=
    (norm_map_iff_adjoint_comp_self b).1 hiso
  refine ⟨h1, ?_⟩
  set c := a - adjoint b
  have hcb : ∀ x, c (b x) = 0 := by
    intro x
    have := congrArg (fun T : F →L[ℂ] F => T x) h1
    simp only [c, sub_apply, hab']
    simp at this
    rw [this, sub_self]
  have hadj : adjoint a = b + adjoint c := by
    simp [c, map_sub]
  have hnorm_a' : ‖adjoint a‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact ha
  have hc0 : ∀ y, adjoint c y = 0 := by
    intro y
    have horth : inner ℂ (b y) (adjoint c y) = 0 := by
      rw [adjoint_inner_right, hcb, inner_zero_left]
    have hp : ‖adjoint a y‖ ^ 2 = ‖b y‖ ^ 2 + ‖adjoint c y‖ ^ 2 := by
      rw [hadj, add_apply, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    have hle : ‖adjoint a y‖ ≤ ‖y‖ := by
      calc ‖adjoint a y‖ ≤ ‖adjoint a‖ * ‖y‖ := (adjoint a).le_opNorm y
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
    rw [hiso] at hp
    have : ‖adjoint c y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (adjoint a y), norm_nonneg y]
    have : ‖adjoint c y‖ = 0 := by nlinarith [norm_nonneg (adjoint c y)]
    exact norm_eq_zero.1 this
  have hc : c = 0 := by
    have : adjoint c = 0 := ext hc0
    simpa using congrArg adjoint this
  have : a = c + adjoint b := by simp [c]
  rw [this, hc, zero_add]

end OMA.Proof_arxiv_1907_04714

open OMA.Proof_arxiv_1907_04714 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := main_proof
