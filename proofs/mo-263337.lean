import OMAStatements.S_mo_263337
import Mathlib

/-!
Take `e := T.quotKerEquivRange`, pull back the norm and the inner product of the range along `e`.
Then `e` is an isometry by construction and completeness transfers along it.
-/

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _
  let e := T.quotKerEquivRange
  let n : NormedAddCommGroup (H ⧸ LinearMap.ker T) :=
    NormedAddCommGroup.induced (H ⧸ LinearMap.ker T) (LinearMap.range T) e e.injective
  refine ⟨e, n, ?_⟩
  let _ : NormedAddCommGroup (H ⧸ LinearMap.ker T) := n
  let _ : Module ℂ (H ⧸ LinearMap.ker T) := Module.compHom _ (algebraMap ℂ C(X, ℂ))
  have hsm : ∀ (z : ℂ) (y : H ⧸ LinearMap.ker T), e (z • y) = z • e y := by
    intro z y
    change e (algebraMap ℂ C(X, ℂ) z • y) = z • e y
    rw [map_smul, algebraMap_smul]
  let I : CStarModule C(X, ℂ) (H ⧸ LinearMap.ker T) :=
    { inner := fun x y => inner C(X, ℂ) (e x) (e y)
      inner_add_right := by
        intro x y z
        change inner C(X, ℂ) (e x) (e (y + z)) = _
        rw [map_add]
        exact CStarModule.inner_add_right
      inner_self_nonneg := CStarModule.inner_self_nonneg
      inner_self := by
        intro x
        change inner C(X, ℂ) (e x) (e x) = 0 ↔ x = 0
        rw [CStarModule.inner_self]
        exact e.map_eq_zero_iff
      inner_op_smul_right := by
        intro a x y
        rw [map_smul]
        exact CStarModule.inner_op_smul_right
      inner_smul_right_complex := by
        intro z x y
        change inner C(X, ℂ) (e x) (e (z • y)) = _
        rw [hsm]
        exact CStarModule.inner_smul_right_complex
      star_inner := fun x y => CStarModule.star_inner (e x) (e y)
      norm_eq_sqrt_norm_inner_self := fun x =>
        CStarModule.norm_eq_sqrt_norm_inner_self (e x) }
  refine ⟨I, ?_⟩
  have hiso : @Isometry _ _ n.toPseudoMetricSpace.toPseudoEMetricSpace _ e :=
    (@isometry_iff_dist_eq _ _ n.toPseudoMetricSpace _ e).2 (fun _ _ => rfl)
  have hue := @Isometry.isUniformEmbedding _ _ n.toMetricSpace.toEMetricSpace _ _ hiso
  refine ⟨fun x => rfl, fun _ _ => rfl, hiso, ?_⟩
  exact (@completeSpace_congr _ _ n.toPseudoMetricSpace.toPseudoEMetricSpace.toUniformSpace _
    e.toEquiv hue).2 ‹_›
