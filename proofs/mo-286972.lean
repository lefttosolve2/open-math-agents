import OMAStatements.S_mo_286972
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_286972
open scoped InnerProductSpace InnerProduct ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  intro S E U H K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ C P R Φ I V a b B energy rule
    hsym hlin ha hb hab
  have polar (u : H) (v : K) :
      B u v = fun s => (energy (a u + b v) s - energy (a u) s - energy (b v) s) / 2 := by
    funext s
    have mixed : ⟪C s (b v s), a u s⟫_ℝ = B u v s := by
      simp only [a, b, B, ContinuousLinearMap.adjoint_inner_right]
    simp only [energy, Pi.add_apply, map_add, inner_add_left, inner_add_right]
    rw [hsym s (a u s) (b v s), mixed]
    ring
  have ht (u : H) (v : K) :
      Integrable (B u v) μ ∧ cross V (I (a u)) (I (b v)) = ∫ s, B u v s ∂μ := by
    obtain ⟨hi,ei⟩ := ha u
    obtain ⟨hj,ej⟩ := hb v
    obtain ⟨hk,ek⟩ := hab u v
    rw [polar]
    refine ⟨((hk.sub hi).sub hj).div_const _, ?_⟩
    rw [cross, ← hlin u v, ek, ei, ej, integral_div]
    have hdiff : Integrable (fun s => energy (a u + b v) s - energy (a u) s) μ := hk.sub hi
    rw [integral_sub hdiff hj, integral_sub hk hi]
  refine ⟨ht, ?_⟩
  intro ι _ u v h
  rw [integral_tsum (fun i => (ht (u i) (v i)).1.aestronglyMeasurable) h]
  exact tsum_congr fun i => (ht _ _).2
