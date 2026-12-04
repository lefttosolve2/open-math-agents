import OMAStatements.S_mo_270683

namespace OMA.P_mo_270683

open OMA.S_mo_270683 Filter Topology

theorem solution : ∀ a : ℝ, 1 < a →
    StrictMono (fun x : ℝ => a*x-1) ∧
    (∀ x : ℝ, 1 ≤ x → 0 ≤ a*x-1 ∧ a*x-1 < a*x ∧ a*x-1 < a*x + Real.sqrt x) ∧
    Filter.Tendsto (fun x : ℝ => (a*x-1)/x) Filter.atTop (nhds a) := by
  intro a ha
  refine ⟨fun x y hxy => by nlinarith, fun x hx => ?_, ?_⟩
  · have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    exact ⟨by nlinarith, by linarith, by linarith⟩
  · have heq : (fun x : ℝ => (a * x - 1) / x) =ᶠ[atTop] fun x => a - x⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    rw [tendsto_congr' heq]
    simpa using (tendsto_const_nhds (x := a)).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))

end OMA.P_mo_270683

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := OMA.P_mo_270683.solution
