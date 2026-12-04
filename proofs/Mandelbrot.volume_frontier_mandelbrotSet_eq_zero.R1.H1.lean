import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

-- Credit: @Oceanswave

/-!
Proves `Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H1`: establishes complex-conjugation
invariance of `Mandelbrot.mandelbrotSet` and `frontier Mandelbrot.mandelbrotSet`, uses
`LinearIsometryEquiv.measurePreserving Complex.conjLIE` to bound the full boundary measure by
twice the upper-half boundary measure, and bounds the upper-half measure by `π / (m + 1)` for all
`m : ℕ` via `Complex.volume_closedBall` and `MeasureTheory.measure_iUnion_fintype_le`.
-/

open MeasureTheory

private lemma q1 (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ 2 + Complex.conjLIE c)^[k] 0 =
      Complex.conjLIE ((fun z : ℂ => z ^ 2 + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [Complex.conjLIE_apply, map_add, map_pow]

private lemma q2 :
    Complex.conjLIE ⁻¹' Mandelbrot.mandelbrotSet = Mandelbrot.mandelbrotSet := by
  ext c
  simp only [Set.mem_preimage, Mandelbrot.mandelbrotSet_eq, Set.mem_ofPred_eq]
  constructor
  · intro h k
    have hk := h k
    rw [q1, Complex.conjLIE.norm_map] at hk
    exact hk
  · intro h k
    rw [q1, Complex.conjLIE.norm_map]
    exact h k

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1.H1 := by
  intro h2
  set F : Set ℂ := frontier Mandelbrot.mandelbrotSet
  set U : Set ℂ := F ∩ {c : ℂ | 0 ≤ c.im}
  set L : Set ℂ := F ∩ {c : ℂ | c.im ≤ 0}
  have z2 : ∀ m : ℕ, volume U ≤ ENNReal.ofReal (Real.pi / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨N, z, r, hr_nn, hcov, hsum⟩ := h2 m
    calc volume U
        ≤ volume (⋃ i : Fin N, Metric.closedBall (z i) (r i)) := measure_mono hcov
      _ ≤ ∑ i : Fin N, volume (Metric.closedBall (z i) (r i)) :=
          measure_iUnion_fintype_le volume (fun i => Metric.closedBall (z i) (r i))
      _ = ∑ i : Fin N, ENNReal.ofReal (r i ^ 2) * ENNReal.ofReal Real.pi := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.volume_closedBall, ENNReal.ofReal_pow (hr_nn i) 2,
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      _ = (∑ i : Fin N, ENNReal.ofReal (r i ^ 2)) * ENNReal.ofReal Real.pi :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ i : Fin N, r i ^ 2) * ENNReal.ofReal Real.pi := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (r i))]
      _ = ENNReal.ofReal ((∑ i : Fin N, r i ^ 2) * Real.pi) := by
          rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg (r i))]
      _ ≤ ENNReal.ofReal (Real.pi / ((m : ℝ) + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right hsum Real.pi_pos.le
  have z9 : volume U ≠ ⊤ := by
    have h0 := z2 0
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  have z0 : volume U = 0 := by
    set v : ℝ := (volume U).toReal
    have z4 : ENNReal.ofReal v = volume U := ENNReal.ofReal_toReal z9
    have z15 : 0 ≤ v := ENNReal.toReal_nonneg
    have z14 : ∀ m : ℕ, v ≤ Real.pi / ((m : ℝ) + 1) := by
      intro m
      have hm := z2 m
      rw [← z4] at hm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
    have z18 : v = 0 := by
      by_contra hne
      have z10 : 0 < v := lt_of_le_of_ne z15 (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos z10 Real.pi_pos)
      have h1 : 1 / ((m : ℝ) + 1) * Real.pi < v := (lt_div_iff₀ Real.pi_pos).mp hm
      have z19 : Real.pi / ((m : ℝ) + 1) < v := by
        linarith [show Real.pi / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * Real.pi by ring]
      linarith [z14 m]
    rw [← z4, z18, ENNReal.ofReal_zero]
  have z1 : Complex.conjLIE ⁻¹' F = F := by
    have z13 : Complex.conjLIE.toHomeomorph ⁻¹' Mandelbrot.mandelbrotSet =
        Mandelbrot.mandelbrotSet := q2
    change Complex.conjLIE.toHomeomorph ⁻¹' frontier Mandelbrot.mandelbrotSet = F
    rw [Complex.conjLIE.toHomeomorph.preimage_frontier, z13]
  have z8 : L ⊆ Complex.conjLIE ⁻¹' U := by
    rintro c ⟨z3, z12⟩
    refine ⟨?_, ?_⟩
    · change c ∈ Complex.conjLIE ⁻¹' F
      rw [z1]
      exact z3
    · show 0 ≤ (Complex.conjLIE c).im
      rw [Complex.conjLIE_apply, Complex.conj_im]
      have z16 : c.im ≤ 0 := z12
      linarith
  have z6 : MeasurableSet U :=
    (isClosed_frontier.inter (isClosed_le continuous_const Complex.continuous_im)).measurableSet
  have z5 : volume L = 0 := by
    have z17 : volume L ≤ volume U := by
      calc volume L ≤ volume (Complex.conjLIE ⁻¹' U) := measure_mono z8
        _ = volume U :=
            (LinearIsometryEquiv.measurePreserving Complex.conjLIE).measure_preimage
              z6.nullMeasurableSet
    exact le_antisymm (z17.trans_eq z0) zero_le
  have z7 : F ⊆ U ∪ L := by
    intro c z3
    rcases le_total 0 c.im with h | h
    · exact Or.inl ⟨z3, h⟩
    · exact Or.inr ⟨z3, h⟩
  have z11 : volume F ≤ 0 := by
    calc volume F ≤ volume (U ∪ L) := measure_mono z7
      _ ≤ volume U + volume L := measure_union_le U L
      _ = 0 := by rw [z0, z5, add_zero]
  exact le_antisymm z11 zero_le
