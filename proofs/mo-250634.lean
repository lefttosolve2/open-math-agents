import OMAStatements.S_mo_250634
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_250634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro h
  let f : ℝ → ℝ := fun θ => Real.cos (2 * Real.pi * θ)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hp : Function.Periodic f 1 := by
    intro t
    dsimp [f]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hm : (∫ t in (0 : ℝ)..1, f t) = 0 := by
    unfold f
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      integral_cos]
    simp
  obtain ⟨b, hb, hbounded⟩ := h f hf hp 0
  have hsmall : ∀ᶠ N in atTop, b N < 1 / 2 :=
    (tendsto_order.1 hb).2 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop 1))
  obtain ⟨hNb, hNp⟩ := hN N le_rfl
  have hcont : Continuous (fun θ => rotationAverage f N θ 0) := by
    unfold rotationAverage
    fun_prop
  have hv : rotationAverage f N 0 0 = 1 := by
    simp [rotationAverage, f, Nat.ne_of_gt (by omega : 0 < N)]
  have hnear : ∀ᶠ θ in nhds (0 : ℝ), 1 / 2 < rotationAverage f N θ 0 :=
    hcont.continuousAt.eventually (Ioi_mem_nhds (by change (1 : ℝ) / 2 < rotationAverage f N 0 0; rw [hv]; norm_num))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
  have hz := hbounded N (by omega)
  rw [hm] at hz
  have hnull := ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hz)
  have ht : volume (Ioo (0 : ℝ) (min δ 1)) = 0 := by
    apply measure_mono_null _ hnull
    intro θ hθ
    change ¬ (θ ∈ Icc (0 : ℝ) 1 → |rotationAverage f N θ 0 - 0| ≤ b N)
    intro hθb
    have ht := hθb ⟨hθ.1.le, (hθ.2.trans_le (min_le_right _ _)).le⟩
    have hδθ : dist θ 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hθ.1] using (hθ.2.trans_le (min_le_left _ _))
    have hval := hδbound hδθ
    simp only [sub_zero] at ht
    linarith [le_abs_self (rotationAverage f N θ 0)]
  have hpos : 0 < min δ (1 : ℝ) := lt_min hδ zero_lt_one
  rw [Real.volume_Ioo, sub_zero] at ht
  exact (ENNReal.ofReal_pos.mpr hpos).ne' ht
