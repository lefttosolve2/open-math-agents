import OMAStatements.S_mo_102080
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hBc _ _ hAff
  let Φ : C(B × G, H) := ⟨fun p => ((p.2⁻¹ • p.1 : B) : H),
    continuous_subtype_val.comp (continuous_smul.comp
      ((continuous_inv.comp continuous_snd).prodMk continuous_fst))⟩
  let F : C(B, C(G, H)) := Φ.curry
  have hF : ∀ x g, F x g = ((g⁻¹ • x : B) : H) := fun x g => rfl
  let T : C(G, H) →L[ℝ] Lp H 2 (Measure.haar : Measure G) := ContinuousMap.toLp 2 Measure.haar ℝ
  refine ⟨fun x => T (F x), T.continuous.comp F.continuous, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 : F x = F y := ContinuousMap.toLp_injective (Measure.haar : Measure G) hxy
    have := congrArg (fun f : C(G, H) => f 1) h1
    simp only [hF, inv_one, one_smul] at this
    exact Subtype.ext this
  · intro x y z a b ha hb hab hz
    have : F z = a • F x + b • F y := by
      ext g
      simp only [hF, ContinuousMap.add_apply, ContinuousMap.smul_apply]
      exact hAff g⁻¹ x y z a b ha hb hab hz
    simp only [this, map_add, map_smul]
  · intro g x y
    have hmp : MeasurePreserving (fun h : G => g⁻¹ * h) Measure.haar Measure.haar :=
      measurePreserving_mul_left Measure.haar g⁻¹
    let Lg : C(G, G) := ⟨fun h => g⁻¹ * h, continuous_const.mul continuous_id⟩
    have hcomp : ∀ f : C(G, H), T (f.comp Lg) = Lp.compMeasurePreserving _ hmp (T f) := by
      intro f
      apply Lp.ext
      refine (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Measure.haar : Measure G) _).trans ?_
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hmp).symm
      exact (hmp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Measure.haar : Measure G) f)).symm
    have hsub : F (g • x) - F (g • y) = (F x - F y).comp Lg := by
      ext h
      simp only [hF, ContinuousMap.sub_apply, ContinuousMap.comp_apply, Lg,
        ContinuousMap.coe_mk, mul_inv_rev, inv_inv, mul_smul]
    rw [dist_eq_norm, dist_eq_norm]
    show ‖T (F (g • x)) - T (F (g • y))‖ = ‖T (F x) - T (F y)‖
    rw [← map_sub T, ← map_sub T, hsub, hcomp,
      Lp.norm_compMeasurePreserving]
