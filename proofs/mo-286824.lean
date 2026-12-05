import OMAStatements.S_mo_286824
import Mathlib

open MeasureTheory

theorem opus41_mo286824_tent (μ : ℝ) (h0 : 0 ≤ μ) (h2 : μ ≤ 2) :
    OMA.S_mo_286824.sliceDensity μ = 1 - |μ - 1| := by
  unfold OMA.S_mo_286824.sliceDensity
  have hset : {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ} =
      Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, x, ⟨hx0, hx1⟩, hxy⟩
      refine ⟨⟨hy0, by linarith⟩, hy1, by linarith⟩
    · rintro ⟨⟨hy0, hy1⟩, hy2, hy3⟩
      exact ⟨⟨hy0, hy2⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [hset]
  rcases le_total μ 1 with h | h
  · rw [max_eq_left (by linarith), min_eq_right h, Real.volume_real_Icc_of_le h0,
      abs_of_nonpos (by linarith)]
    try ring
  · rw [max_eq_right (by linarith), min_eq_left h, Real.volume_real_Icc_of_le (by linarith),
      abs_of_nonneg (by linarith)]
    try ring

theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp
  · intro hd
    have hev : (fun μ => 1 - OMA.S_mo_286824.sliceDensity μ) =ᶠ[nhds 1] (fun μ => |μ - 1|) := by
      have : Set.Ioo (0 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [this] with μ hμ
      rw [opus41_mo286824_tent μ hμ.1.le hμ.2.le]
      ring
    have hd2 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) 1 :=
      ((differentiableAt_const (1 : ℝ)).sub hd).congr_of_eventuallyEq hev.symm
    have hd3 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) ((0 : ℝ) + 1) := by simpa using hd2
    have := hd3.comp (0 : ℝ) ((differentiableAt_id).add (differentiableAt_const (1 : ℝ)))
    apply not_differentiableAt_abs_zero
    have e : (abs : ℝ → ℝ) = (fun μ : ℝ => |μ - 1|) ∘ (fun x : ℝ => id x + 1) := by
      funext x
      simp
    rw [e]
    exact this
