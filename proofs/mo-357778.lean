import OMAStatements.S_mo_357778
import Mathlib

/-!
# Disproof of mo-357778: Sard-Smale without source separability fails in dimension 0

Exhibits the uncountable discrete space `DiscR` (modeled on `ℝ` with discrete topology)
equipped with singleton charts into `Fin 0 → ℝ` as a smooth zero-dimensional Hausdorff
manifold, and `DiscR.val : DiscR → ℝ` as a smooth map. Since `TangentSpace (𝓘(ℝ, Fin 0 → ℝ)) x`
is a subsingleton while `DiscR.val` is surjective, no value `y : ℝ` satisfies the regular-value
predicate, contradicting the density of every residual set in `ℝ`.
-/

namespace OMA.P_mo_357778

open OMA.S_mo_357778 Filter
open scoped Manifold ContDiff

private structure DiscR where
  val : ℝ

local instance : TopologicalSpace DiscR := ⊥

local instance : DiscreteTopology DiscR := ⟨rfl⟩

local instance : T2Space DiscR := DiscreteTopology.toT2Space

private def ptChart (x : DiscR) : OpenPartialHomeomorph DiscR (Fin 0 → ℝ) where
  toFun _ := 0
  invFun _ := x
  source := {x}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' _ hy := hy.symm
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

local instance : ChartedSpace (Fin 0 → ℝ) DiscR where
  atlas := Set.range ptChart
  chartAt := ptChart
  mem_chart_source _ := rfl
  chart_mem_atlas x := ⟨x, rfl⟩

local instance : HasGroupoid DiscR (contDiffGroupoid ∞ (𝓘(ℝ, Fin 0 → ℝ))) where
  compatible {e e'} he he' := by
    rcases he with ⟨x, rfl⟩
    rcases he' with ⟨y, rfl⟩
    refine ⟨fun _ _ => contDiffWithinAt_const, fun _ _ => contDiffWithinAt_const⟩

local instance : IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ DiscR := ⟨⟩

theorem disproof_main : ¬ (type_of% @OMA.S_mo_357778.main) := by
  intro hmain
  have hsmooth : ContMDiff (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) ∞ DiscR.val := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuous_of_discreteTopology.continuousAt, ?_⟩
    have hconst : (↑(extChartAt 𝓘(ℝ, ℝ) x.val) ∘ DiscR.val ∘
        ↑(extChartAt 𝓘(ℝ, Fin 0 → ℝ) x).symm) = fun _ => x.val := rfl
    rw [hconst]
    exact contDiffWithinAt_const
  have hres := hmain DiscR DiscR.val hsmooth
  have hdense : Dense {y : ℝ | ∀ x : DiscR, x.val = y →
      Function.Surjective (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) DiscR.val x)} :=
    dense_of_mem_residual hres
  have hempty : {y : ℝ | ∀ x : DiscR, x.val = y →
      Function.Surjective (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) DiscR.val x)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨⟨y⟩, rfl, fun hsurj => ?_⟩
    obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
    have hv0 : v = 0 := funext fun i => Fin.elim0 i
    rw [hv0, map_zero] at hv
    exact (one_ne_zero : (1 : ℝ) ≠ 0) hv.symm
  rw [hempty, dense_iff_closure_eq, closure_empty] at hdense
  have hmem : (0 : ℝ) ∈ (∅ : Set ℝ) := by
    rw [hdense]
    exact Set.mem_univ 0
  exact hmem

end OMA.P_mo_357778

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357778.main) := OMA.P_mo_357778.disproof_main
