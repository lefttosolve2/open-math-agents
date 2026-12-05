import OMAStatements.S_mo_281615
import Mathlib

open scoped unitInterval

/-- A path into a product with a totally disconnected factor is constant in that factor. -/
theorem OMA.aux_const {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (q : C(I, X × Z)) (t : I) : (q t).2 = (q 0).2 := by
  have hc : Continuous (fun t : I => (q t).2) := by fun_prop
  exact (isPreconnected_range hc).subsingleton (Set.mem_range_self t) (Set.mem_range_self 0)

/-- The local section through `p`: correct the first coordinate affinely, keep the second. -/
def OMA.auxSec {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Z]
    (p : C(I, V × Z)) : C(((V × Z) × (V × Z)) × I, V × Z) where
  toFun y := ((p y.2).1 + (1 - (y.2 : ℝ)) • (y.1.1.1 - (p 0).1) + (y.2 : ℝ) • (y.1.2.1 - (p 1).1),
    y.1.1.2)
  continuous_toFun := by fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  apply IsOpenMap.of_sections
  intro p
  refine ⟨fun y => (OMA.auxSec p).curry y.1, ?_, ?_, ?_⟩
  · exact ((OMA.auxSec p).curry.continuous.comp continuous_subtype_val).continuousAt
  · ext t
    · simp [OMA.auxSec, OMA.S_mo_281615.endpoints]
    · simp only [OMA.auxSec, OMA.S_mo_281615.endpoints, ContinuousMap.curry_apply,
        ContinuousMap.coe_mk, Function.curry_apply]
      exact (OMA.aux_const p t).symm
  · rintro ⟨y, q, rfl⟩
    apply Subtype.ext
    have h1 : (q 1).2 = (q 0).2 := OMA.aux_const q 1
    simp only [OMA.auxSec, OMA.S_mo_281615.endpoints, ContinuousMap.curry_apply,
      ContinuousMap.coe_mk, Function.curry_apply]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ h1.symm)
    · simp
    · simp
