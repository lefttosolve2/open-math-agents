import OMAStatements.S_mo_137537
import Mathlib.Analysis.InnerProductSpace.Continuous

open InnerProductSpace
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_137537.main := by
  intro V _ _ _ D M B a f
  constructor
  · intro ha pos skew
    let L : D →ₗ[ℝ] V := D.subtype + a • (M.toLinearMap.comp D.subtype) + B
    have low (v : D) : ‖(v:V)‖ ≤ ‖L v‖ := by
      have h := real_inner_le_norm (v:V) (L v)
      change ⟪(v:V),(v:V) + a • M (v:V) + B v⟫ ≤ _ at h
      rw [inner_add_right,inner_add_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,skew] at h
      nlinarith [mul_nonneg ha (pos (v:V)),norm_nonneg (L v)]
    have inj : Function.Injective L := by
      intro x y he
      have h := low (x-y)
      rw [map_sub,he,sub_self,norm_zero,Submodule.coe_sub] at h
      exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h))
    let e := LinearEquiv.ofInjective L inj
    let l := f.toLinearMap.comp (D.subtype.comp e.symm.toLinearMap)
    have bound (z : LinearMap.range L) : ‖l z‖ ≤ ‖f‖*‖z‖ := by
      apply (f.le_opNorm (e.symm z : V)).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := low (e.symm z)
      change _ ≤ ‖(e (e.symm z) : V)‖ at h
      rwa [e.apply_symm_apply] at h
    obtain ⟨g,ext,ng⟩ := exists_extension_norm_eq _ (l.mkContinuous ‖f‖ bound)
    refine ⟨(toDual ℝ V).symm g,?_,?_⟩
    · rw [LinearIsometryEquiv.norm_map,ng]
      exact l.mkContinuous_norm_le (norm_nonneg _) bound
    · intro φ
      rw [← real_inner_smul_right,← inner_add_right,← inner_add_right,toDual_symm_apply]
      change g (e φ : V) = f φ
      rw [ext]
      change f (e.symm (e φ)) = f φ
      rw [e.symm_apply_apply]
  · rintro dense e he hf ⟨c,hc⟩
    have h : (fun x : V => ⟪c,x⟫ + a*⟪c,M x⟫) = f :=
      by
        funext x
        exact Set.EqOn.closure (s := (D : Set V))
          (f := fun z : V => ⟪c,z⟫ + a*⟪c,M z⟫) (g := ⇑f) (fun y hy => hc ⟨y,hy⟩)
          (by fun_prop) f.continuous (dense x)
    apply hf
    rw [← h]
    simp only [← real_inner_smul_right,← inner_add_right,he,inner_zero_right]
