import OMAStatements.S_mo_204080

open scoped ContDiff

namespace OMA.X_mo_204080

open OMA.S_mo_204080 ContinuousLinearMap

private def e₁ : E := (1, 0)
private def e₂ : E := (0, 1)
private noncomputable def f : E →L[ℝ] E := (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)
private noncomputable def R : E →L[ℝ] E := (- (1 / 2) : ℝ) • (fst ℝ ℝ ℝ).smulRight e₂
private noncomputable def T : E →L[ℝ] E →L[ℝ] E :=
  (fst ℝ ℝ ℝ).smulRight ((fst ℝ ℝ ℝ).smulRight e₂) +
    (snd ℝ ℝ ℝ).smulRight ((snd ℝ ℝ ℝ).smulRight e₁)

private theorem f_apply (a : E) : f a = (a.1, -a.2) := by simp [f]
private theorem R_apply (a : E) : R a = (0, -a.1 / 2) := by
  ext <;> simp [R, e₂, smulRight_apply, smul_eq_mul] <;> ring
private theorem T_apply (a b : E) : T a b = (a.2 * b.2, a.1 * b.1) := by
  ext <;> simp [T, e₁, e₂, smulRight_apply, smul_eq_mul]

end OMA.X_mo_204080

open OMA.S_mo_204080 OMA.X_mo_204080 in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨f, fun _ => e₁, fun _ => R, fun _ => T,
    fun x => ?_, map_zero _, f.contDiff, contDiff_const, contDiff_const, contDiff_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [f_apply]
  · intro x
    simp [pullVector, f_apply, e₁]
  · intro x a b
    simp [T_apply, mul_comm]
  · intro x a
    ext <;> simp [pullOne, f_apply, R_apply, T_apply, e₁] <;> ring
  · intro x
    refine ⟨e₁, fun h => ?_⟩
    have h₂ := congrArg Prod.snd h
    norm_num [pullOne, f_apply, R_apply, e₁] at h₂
  · rintro ⟨Q, hQ⟩
    have h := congrArg Prod.fst (hQ 0 e₂ e₂)
    have he₂ : f e₂ = -e₂ := by simp [f_apply, e₂]
    have hqneg : Q 0 (-e₂) (-e₂) = Q 0 e₂ e₂ := by
      simp only [map_neg, neg_apply, neg_neg]
    change (f (Q (f 0) (f e₂) (f e₂)) - Q 0 e₂ e₂).1 = (T e₂ e₂).1 at h
    rw [map_zero, he₂, hqneg, f_apply, T_apply] at h
    norm_num [e₂] at h
