import OMAStatements.S_mo_122262

open scoped Matrix
open Matrix

noncomputable section

namespace OMA.S_mo_122262

private lemma determinant_square (g : G) (hg : g ∈ Centralizer) :
    ∃ u : Adelesˣ, Matrix.GeneralLinearGroup.det g = u ^ 2 := by
  have he : gamma * g = g * gamma := (Subgroup.mem_centralizer_iff.mp hg) gamma (by simp)
  have heM : (gamma : Matrix (Fin 2) (Fin 2) Adeles) * g.val =
      g.val * (gamma : Matrix (Fin 2) (Fin 2) Adeles) := congrArg Units.val he
  have h10 : g.val 1 0 = 0 := by
    have h := congrFun₂ heM 0 0
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have hdiag : g.val 0 0 = g.val 1 1 := by
    have h := congrFun₂ heM 0 1
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have hd : (Matrix.GeneralLinearGroup.det g : Adeles) = (g.val 0 0) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, hdiag]
    ring
  have hu : IsUnit (g.val 0 0) := by
    have hp : IsUnit ((g.val 0 0) ^ 2) := hd ▸ (Matrix.GeneralLinearGroup.det g).isUnit
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).1 hp
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, Units.ext ?_⟩
  rw [hd, Units.val_pow_eq_pow_val, hu]

private def atInfinity : Infinityˣ :=
  Units.mk0 (algebraMap Global Infinity RatFunc.X) (by simp [RatFunc.X_ne_zero])

private def witnessIdele : Adelesˣ :=
  MulEquiv.prodUnits.symm (1, atInfinity)

private lemma witnessDegree : (ideleDegree witnessIdele).toAdd = -1 := by
  have hval : Valued.v (algebraMap Global Infinity RatFunc.X) = WithZero.exp (1 : ℤ) := by
    let : Valued Global (WithZero (Multiplicative ℤ)) := RatFunc.inftyValued Constant
    change (RatFunc.inftyValued Constant).extensionValuation
      ((RatFunc.X : Global) : UniformSpace.Completion Global) = _
    exact (Valued.extensionValuation_apply_coe (RatFunc.X : Global)).trans
      (RatFunc.inftyValuation.X Constant)
  change (finiteDegree 1).toAdd + -WithZero.log (Valued.v (algebraMap Global Infinity RatFunc.X))
    = -1
  simp [hval]

private lemma nonsurjective : ¬ Function.Surjective cosetMap := by
  intro hs
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (R := Adeles) witnessIdele
  obtain ⟨y, hy⟩ := hs (Quotient.mk _ g)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  have hr : g * (a : G)⁻¹ ∈ Centralizer :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hy)
  obtain ⟨u, hu⟩ := determinant_square _ hr
  have ha : degree (a : G) = 1 := a.2
  have h := congrArg (fun v : Adelesˣ => (ideleDegree v).toAdd) hu
  change (degree (g * (a : G)⁻¹)).toAdd = (ideleDegree (u ^ 2)).toAdd at h
  rw [map_mul, map_inv, ha, inv_one, mul_one, map_pow] at h
  have hw : (degree g).toAdd = -1 := by
    change (ideleDegree (Matrix.GeneralLinearGroup.det g)).toAdd = -1
    rw [hg, witnessDegree]
  rw [hw] at h
  change (-1 : ℤ) = 2 • (ideleDegree u).toAdd at h
  simp only [two_nsmul] at h
  omega

end OMA.S_mo_122262

open OMA.S_mo_122262 in
theorem OMA.solution : type_of% @OMA.S_mo_122262.main := nonsurjective
