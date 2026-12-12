import OMAStatements.S_mo_117391
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_117391
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_117391.main := by
  constructor
  · intro E _ _
    have symm (j : ℕ) (R : E ≃ₗᵢ[ℝ] E) (u v) :
        metric j (R u) (R v) = metric j u v := by
      unfold metric
      rw [R.inner_map_map]
    refine ⟨?_,symm,?_⟩
    · intro j
      have hp : 0 < scale j := by unfold scale; positivity
      let F : E ≃L[ℝ] E :=
        { toFun := fun x => (scale j)⁻¹ • x
          invFun := fun x => scale j • x
          left_inv := fun _ => smul_inv_smul₀ hp.ne' _
          right_inv := fun _ => inv_smul_smul₀ hp.ne' _
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun _ _ => smul_comm _ _ _
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      refine ⟨F,map_zero F,?_⟩
      intro u v
      change metric j ((scale j)⁻¹ • u) ((scale j)⁻¹ • v) = _
      rw [metric,real_inner_smul_left,real_inner_smul_right]
      field_simp
    · intro R φ hφ v hv
      simp only [metric,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
      have h : Tendsto (fun j => scale (φ j)) atTop atTop := by
        apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
        intro j
        change (φ j : ℝ) ≤ scale (φ j)
        unfold scale
        linarith
      simp only [sq (scale _)]
      exact (h.atTop_mul_atTop₀ h).atTop_mul_const
        (pow_pos (norm_pos_iff.mpr hv) _)
  · intro X o s r conv h x
    exact le_of_tendsto_of_tendsto (conv x) (conv o) (h x)
