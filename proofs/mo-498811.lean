import OMAStatements.S_mo_498811

open MeasureTheory Set OMA.S_mo_498811

lemma wave_cont (N : ℕ) : Continuous (wave N) := by
  unfold wave; fun_prop

lemma wave_mem (N : ℕ) (t : ℝ) : wave N t ∈ Ico (0 : ℝ) 1 := by
  unfold wave
  have := Real.cos_le_one ((2 * Real.pi * N) * t)
  have := Real.neg_one_le_cos ((2 * Real.pi * N) * t)
  constructor <;> linarith

lemma wave_int (N : ℕ) (hN : 0 < N) : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
  unfold wave
  have hc : (2 * Real.pi * N) ≠ 0 := by positivity
  rw [intervalIntegral.integral_add (by simp) (by
      apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc]
  simp only [integral_cos, intervalIntegral.integral_const]
  have : Real.sin (2 * Real.pi * N) = 0 := by
    have := Real.sin_nat_mul_pi (2 * N)
    rw [← this]; push_cast; ring_nf
  simp [this]

lemma occ_univ (N : ℕ) : occupation N (Ico 0 1) = 1 := by
  unfold occupation
  rw [Measure.map_apply (wave_cont N).measurable measurableSet_Ico]
  have : wave N ⁻¹' Ico 0 1 = univ := by
    ext t; simp [wave_mem N t]
  rw [this]; simp

lemma occ_int (N : ℕ) (hN : 0 < N) : (∫ x, x ∂occupation N) = 1 / 2 := by
  unfold occupation
  rw [integral_map (f := fun x : ℝ => x) (wave_cont N).aemeasurable aestronglyMeasurable_id]
  rw [← wave_int N hN, intervalIntegral.integral_of_le zero_le_one]

lemma time_rule (N : ℕ) (hN : 0 < N) : timeRule N = 3 / 4 := by
  unfold timeRule wave
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have : ∀ k ∈ Finset.range N, 1 / 2 + Real.cos ((2 * Real.pi * N) * ((k : ℝ) / N)) / 4 = (3/4 : ℝ) := by
    intro k _
    have : (2 * Real.pi * N) * ((k : ℝ) / N) = (k : ℤ) * (2 * Real.pi) := by
      field_simp; push_cast; ring
    rw [this, Real.cos_int_mul_two_pi]; norm_num
  rw [Finset.sum_congr rfl this]
  simp; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hv : valueRule N = 1 / 2 := by
    unfold valueRule; rw [occ_univ]; simp
  refine ⟨wave_cont N, wave_mem N, occ_univ N, wave_int N hN, occ_int N hN, hv, time_rule N hN, ?_, ?_⟩
  · rw [hv, wave_int N hN]; simp
  · rw [time_rule N hN, wave_int N hN]; norm_num [abs_of_pos]
