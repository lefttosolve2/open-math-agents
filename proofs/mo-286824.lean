import OMAStatements.S_mo_286824
import Mathlib

-- The slice is the interval [max 0 (mu - 1), min 1 mu].
lemma mo286824_slice_set (μ : ℝ) :
    {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ}
      = Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, x, ⟨hx0, hx1⟩, hxy⟩
    exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨⟨h0, h2⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩

-- On (0, 2) the slice density is the tent function 1 - |mu - 1|.
lemma mo286824_slice_eq (μ : ℝ) (hμ : μ ∈ Set.Ioo (0 : ℝ) 2) :
    OMA.S_mo_286824.sliceDensity μ = 1 - |μ - 1| := by
  unfold OMA.S_mo_286824.sliceDensity
  rw [mo286824_slice_set]
  obtain ⟨h0, h2⟩ := hμ
  rcases le_total μ 1 with h | h
  · rw [max_eq_left (by linarith), min_eq_right h, Real.volume_real_Icc_of_le (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_left h, Real.volume_real_Icc_of_le (by linarith),
      abs_of_nonneg (by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨fun x y => by simp, ?_⟩
  intro h
  have hev : OMA.S_mo_286824.sliceDensity =ᶠ[nhds 1] fun μ : ℝ => 1 - |μ - 1| := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
      with μ hμ
    exact mo286824_slice_eq μ hμ
  have h1 : DifferentiableAt ℝ (fun μ : ℝ => 1 - |μ - 1|) 1 := hev.differentiableAt_iff.mp h
  have h2 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) 1 := by
    have h1' := h1.const_sub 1
    simpa using h1'
  have h3 : DifferentiableAt ℝ (fun x : ℝ => |x + 1 - 1|) 0 := by
    have hg : DifferentiableAt ℝ (fun x : ℝ => x + 1) 0 := differentiableAt_id.add_const 1
    have h2' : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) ((fun x : ℝ => x + 1) 0) := by
      simpa using h2
    exact h2'.comp 0 hg
  apply not_differentiableAt_abs_zero
  have h4 : (fun x : ℝ => |x + 1 - 1|) = (abs : ℝ → ℝ) := by
    funext x
    simp
  rw [← h4]
  exact h3
