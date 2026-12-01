import OMAStatements.S_mo_476803

open MeasureTheory Metric

lemma OMA.key_476803 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (hk : OMA.S_mo_476803.CoversWith E k) :
    2 ^ Module.finrank ℝ E ≤ k := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨S, hS, hcov⟩ := hk 0 1 one_pos
  have h1 : (Measure.addHaar : Measure E) (closedBall 0 (2 * 1)) ≤
      ∑ s ∈ S, (Measure.addHaar : Measure E) (closedBall s 1) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
  have h2 : ∀ s : E, (Measure.addHaar : Measure E) (closedBall s 1) =
      (Measure.addHaar : Measure E) (ball 0 1) := by
    intro s
    rw [Measure.addHaar_closedBall _ s zero_le_one]
    simp
  rw [Measure.addHaar_closedBall _ 0 (by norm_num)] at h1
  simp only [h2, Finset.sum_const, nsmul_eq_mul] at h1
  have hm0 : (Measure.addHaar : Measure E) (ball 0 1) ≠ 0 :=
    (isOpen_ball.measure_pos _ (nonempty_ball.2 one_pos)).ne'
  have hmt : (Measure.addHaar : Measure E) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 : ENNReal.ofReal ((2 * 1 : ℝ) ^ Module.finrank ℝ E) ≤ (S.card : ENNReal) := by
    calc ENNReal.ofReal ((2 * 1 : ℝ) ^ Module.finrank ℝ E)
        = ENNReal.ofReal ((2 * 1 : ℝ) ^ Module.finrank ℝ E) *
          (Measure.addHaar : Measure E) (ball 0 1) * ((Measure.addHaar : Measure E) (ball 0 1))⁻¹ := by
          simp [mul_assoc, ENNReal.mul_inv_cancel hm0 hmt]
      _ ≤ (S.card : ENNReal) *
          (Measure.addHaar : Measure E) (ball 0 1) * ((Measure.addHaar : Measure E) (ball 0 1))⁻¹ := by
          gcongr
      _ = (S.card : ENNReal) := by
          simp [mul_assoc, ENNReal.mul_inv_cancel hm0 hmt]
  have h4 : ((2 * 1 : ℝ) ^ Module.finrank ℝ E) = ((2 ^ Module.finrank ℝ E : ℕ) : ℝ) := by
    push_cast; ring
  rw [h4, ENNReal.ofReal_natCast, Nat.cast_le] at h3
  exact h3.trans hS

theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  intro n hn E _ _ _ hE C hC hk
  have hkey := OMA.key_476803 E _ hk
  rw [hE] at hkey
  intro x r hr
  refine ⟨Finset.univ.image (fun e : Fin n → Bool => fun i => x i + if e i then r else -r),
    le_trans (Finset.card_image_le.trans ?_) hkey, ?_⟩
  · simp
  · intro y hy
    rw [mem_closedBall, dist_pi_le_iff (by positivity)] at hy
    refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (fun i => decide (x i ≤ y i))), ?_⟩
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have h := hy i
    rw [Real.dist_eq] at h ⊢
    simp only [decide_eq_true_eq]
    rw [abs_le] at h
    split_ifs with hc <;> rw [abs_le] <;> constructor <;> linarith
