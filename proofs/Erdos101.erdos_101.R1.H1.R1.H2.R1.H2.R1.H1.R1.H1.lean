import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`

The evaluation linear map `restrictTotalDegree (Fin 2) ℝ e →ₗ[ℝ] (V → ℝ)` maps a finite-
dimensional space of dimension equal to `finrank (E →ₗ[ℝ] ℝ)` into a space of strictly
smaller dimension `V.card`, so its kernel is nontrivial by rank-nullity.
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro e V hV
  let E := restrictTotalDegree (Fin 2) ℝ e
  let ev : ↥E →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f p => eval (fun i => p.1 i) f.1
      map_add' := fun f g => by ext p; simp [map_add]
      map_smul' := fun c f => by ext p; simp [Algebra.smul_def, map_mul] }
  have hlt : Module.finrank ℝ (V → ℝ) < Module.finrank ℝ ↥E := by
    rw [Module.finrank_pi, Fintype.card_coe, ← Subspace.dual_finrank_eq]
    exact hV
  have hker : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero] at hle
    have hrg := Submodule.finrank_le (LinearMap.range ev)
    omega
  obtain ⟨f, hfker, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨f.1, fun h0 => hfne (Subtype.ext h0), (mem_restrictTotalDegree _ _ _).mp f.2, ?_⟩
  intro p hp
  exact congrFun (LinearMap.mem_ker.mp hfker) ⟨p, hp⟩
