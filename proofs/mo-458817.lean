import OMAStatements.S_mo_458817

namespace OMA.P_mo_458817

open MeasureTheory Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_458817.main := by
  dsimp only
  let F : ℝ → ℝ := fun t => ∫ _ in Set.Ioo (0 : ℝ) 1, if t = 0 then (1 : ℝ) else 0
  have hF0 : F 0 = 1 := by
    simp [F, setIntegral_const, Real.volume_Ioo]
  have hFne : ∀ t : ℝ, t ≠ 0 → F t = 0 := fun t ht => by
    simp [F, ht]
  refine ⟨hF0, fun hcont => ?_⟩
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Tendsto (fun n : ℕ => F (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (F 0)) :=
    hcont.tendsto.comp hseq
  rw [hF0] at h1
  have h2 : (fun n : ℕ => F (((n : ℝ) + 1)⁻¹)) = fun _ => (0 : ℝ) := by
    funext n
    exact hFne _ (inv_ne_zero (by positivity))
  rw [h2] at h1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h01

end OMA.P_mo_458817

theorem OMA.solution : type_of% @OMA.S_mo_458817.main :=
  OMA.P_mo_458817.solution
