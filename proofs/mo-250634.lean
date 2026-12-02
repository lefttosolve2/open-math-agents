import OMAStatements.S_mo_250634
import Mathlib

theorem int_cos_250634 : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.cos
    (c := 2 * Real.pi) (by positivity)
  rw [h, integral_cos]
  simp

theorem avg_250634 (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1 / (8 * N)) :
    1 / 2 < OMA.S_mo_250634.rotationAverage (fun t => Real.cos (2 * Real.pi * t)) N θ 0 := by
  unfold OMA.S_mo_250634.rotationAverage
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hNr]
  have hterm : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) < Real.cos (2 * Real.pi * (0 + j * θ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℝ) < N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hpi := Real.pi_pos
    have hjt : (j : ℝ) * θ < 1 / 8 := by
      have : (j : ℝ) * θ ≤ N * θ := mul_le_mul_of_nonneg_right hj'.le h0.le
      have h2 : (N : ℝ) * θ < N * (1 / (8 * N)) := mul_lt_mul_of_pos_left h1 hNr
      have h3 : (N : ℝ) * (1 / (8 * N)) = 1 / 8 := by field_simp
      linarith
    rw [← Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · have : 0 ≤ (j : ℝ) * θ := mul_nonneg hj0 h0.le
      nlinarith
    · linarith
    · nlinarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne') hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro H
  have hc : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t)) := by fun_prop
  have hp : Function.Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := by
    intro t
    simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  obtain ⟨b, hb, hall⟩ := H _ hc hp 0
  have ev := (tendsto_order.1 hb).2 (1 / 2) (by norm_num)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ev
  set N := N0 + 1 with hNdef
  have hN : 0 < N := by omega
  have hbN : b N < 1 / 2 := hN0 N (by omega)
  have hae := hall N hN
  rw [int_cos_250634, MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply'
    measurableSet_Icc] at hae
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Set.Ioo (0 : ℝ) (1 / (8 * N)) ⊆
      {θ | ¬ |OMA.S_mo_250634.rotationAverage (fun t => Real.cos (2 * Real.pi * t)) N θ 0 - 0|
        ≤ b N} ∩ Set.Icc 0 1 := by
    intro θ hθ
    have hθ1 : θ < 1 / (8 * N) := hθ.2
    have h8 : 1 / (8 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    refine ⟨?_, ⟨hθ.1.le, by linarith⟩⟩
    have := avg_250634 N hN θ hθ.1 hθ1
    simp only [Set.mem_setOf_eq, sub_zero, not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  have hpos : (0 : ENNReal) < MeasureTheory.volume (Set.Ioo (0 : ℝ) (1 / (8 * N))) := by
    rw [Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_pos]
    positivity
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hae] at this
  exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl 0)
