import OMAStatements.S_mo_159093
import Mathlib
open OMA.S_mo_159093
namespace OMAAux_S_mo_159093

theorem main_aux :
    ∀ (K : NNReal) (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, LipschitzOnWith K (fs n) (Set.Icc 0 1) ∧ fs n 0 = 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun n => fs n x) Filter.atTop (nhds (f x))) →
        LipschitzOnWith K f (Set.Icc 0 1) ∧ f 0 = 0  := by
  intro K fs f h hl
  constructor
  · refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    exact le_of_tendsto ((hl x hx).dist (hl y hy))
      (Filter.Eventually.of_forall fun n => (h n).1.dist_le_mul x hx y hy)
  · have h0 := hl 0 ⟨le_rfl, zero_le_one⟩
    simp only [(h _).2] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
end OMAAux_S_mo_159093

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by exact @OMAAux_S_mo_159093.main_aux
