import OMAStatements.S_mse_3793892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3793892.main := by
  intro f hf hint
  have hI : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hb
    exact (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hone : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have h := hint 0 h0
    rw [intervalIntegral.integral_same] at h
    linarith
  have hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, f t = 0 := by
    intro x hx
    have h := hint x hx
    have hs : ∫ t in x..1, f t = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..x, f t := by
      rw [intervalIntegral.integral_interval_sub_left (hI 0 1 h0 h1) (hI 0 x h0 hx)]
    rw [hs, hone] at h
    linarith
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = 0 := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    have hcont : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hmeas : StronglyMeasurableAtFilter f (nhds x) :=
      (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hd := intervalIntegral.integral_hasDerivAt_right (hI 0 x h0 hxI) hmeas hcont
    have hev : (fun u => ∫ t in (0 : ℝ)..u, f t) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
      exact hF u hu
    have hd0 : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    exact hd.unique hd0
  have hEq : Set.EqOn f (fun _ => (0 : ℝ)) (Set.Icc 0 1) :=
    Set.EqOn.of_subset_closure (fun y hy => hIoo y hy) hf continuousOn_const Set.Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).ge
  intro x hx
  exact hEq hx
