import OMAStatements.S_arxiv_2407_04837
import Mathlib

open scoped NNReal
open OMA.S_arxiv_2407_04837

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hC hn he
  have hlt (i) : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    by_contra h
    obtain ⟨f,u,hfu,hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) ((Set.finite_range p).isCompact_convexHull ℝ).isClosed h
    obtain ⟨z,hz,hm⟩ := hC.exists_isMaxOn hn f.continuous.continuousOn
    have hxz : f x ≤ f z := hm hx  
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (he ▸ hz : z ∈ ⋃ i, homothety (r i) (p i) '' C)
    obtain ⟨y,hy,hey⟩ := hi
    have hyz := hm hy
    have hp := hfu (p i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    have eq := congrArg f hey
    simp [homothety] at eq
    nlinarith [mul_nonneg (r i).coe_nonneg (sub_nonneg.mpr hyz), mul_pos (sub_pos.mpr (hlt i)) (show 0 < f z - f (p i) by linarith)]
  · apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy,hm⟩ := hC.exists_isMinOn hn (f := fun x => ‖x - p i‖) (by fun_prop)
    have hh : homothety (r i) (p i) y ∈ C := he.symm ▸ Set.mem_iUnion.mpr ⟨i,y,hy,rfl⟩
    have hh' := hm hh
    change ‖y - p i‖ ≤ ‖homothety (r i) (p i) y - p i‖ at hh'
    have eq : homothety (r i) (p i) y - p i = (r i : ℝ) • (y - p i) := by unfold homothety; module
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (r i).coe_nonneg] at hh'
    by_cases h : y = p i
    · simpa [h] using hy
    · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      nlinarith [mul_pos (sub_pos.mpr (hlt i)) hp]
