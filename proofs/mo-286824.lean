import OMAStatements.S_mo_286824
import Mathlib

/-!
The derivative of `x ↦ x + y` is `1`. For `0 < μ < 2` the slice set is the interval
`[max 0 (μ - 1), min 1 μ]`, so the density equals `1 - |μ - 1|` near `1`, which is not
differentiable at `1` since `abs` is not differentiable at `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp
  · intro hd
    have key : ∀ μ : ℝ, 0 < μ → μ < 2 → OMA.S_mo_286824.sliceDensity μ = 1 - |μ - 1| := by
      intro μ h0 h2
      have hset : {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ}
          = Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, x, ⟨hx1, hx2⟩, hxy⟩
          exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
        · rintro ⟨⟨h1, _⟩, h3, h4⟩
          exact ⟨⟨h1, h3⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
      unfold OMA.S_mo_286824.sliceDensity
      rw [hset]
      rcases le_total μ 1 with h | h
      · rw [min_eq_right h, max_eq_left (by linarith), abs_of_nonpos (by linarith),
          Real.volume_real_Icc_of_le h0.le]
        ring
      · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          Real.volume_real_Icc_of_le (by linarith)]
    have heq : OMA.S_mo_286824.sliceDensity =ᶠ[nhds 1] fun μ => 1 - |μ - 1| := by
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 2 by norm_num)] with μ hμ
      exact key μ hμ.1 hμ.2
    have h2 : DifferentiableAt ℝ (fun μ : ℝ => 1 - |μ - 1|) 1 := heq.differentiableAt_iff.mp hd
    have h3 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) 1 := by
      have e : (fun μ : ℝ => |μ - 1|) = fun μ => 1 - (1 - |μ - 1|) := by
        funext μ
        ring
      rw [e]
      exact (differentiableAt_const (1 : ℝ)).sub h2
    have hc : DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 := by fun_prop
    have h3' : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) ((fun t : ℝ => t + 1) 0) := by
      show DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) (0 + 1)
      rw [zero_add]
      exact h3
    apply not_differentiableAt_abs_zero
    have e : (abs : ℝ → ℝ) = (fun μ : ℝ => |μ - 1|) ∘ (fun t : ℝ => t + 1) := by
      funext t
      simp
    rw [e]
    exact h3'.comp 0 hc
