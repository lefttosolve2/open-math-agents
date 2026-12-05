import OMAStatements.S_mo_450033
import Mathlib

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  letI cs : ChartedSpace (Fin 0 → ℝ) (Fin 3) := ChartedSpace.ofDiscreteTopology
  haveI im : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  let f : Diffeomorph 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) (Fin 3) (Fin 3) ∞ :=
    { toEquiv := Equiv.swap 1 2
      contMDiff_toFun := contMDiff_of_discreteTopology
      contMDiff_invFun := contMDiff_of_discreteTopology }
  have h0 : f 0 = 0 := by decide
  have h1 : f 1 ≠ 1 := by decide
  refine h1 (h (Fin 0 → ℝ) (Fin 3) (0 : Fin 3) f h0 (fun n => ?_) 1)
  have hfun : writtenInExtChartAt 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) (0 : Fin 3) f =
      writtenInExtChartAt 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) (0 : Fin 3) id :=
    funext fun x => Subsingleton.elim _ _
  rw [hfun]
