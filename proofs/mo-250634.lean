import OMAStatements.S_mo_250634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro H
  have hc : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t)) := by fun_prop
  have hp : Function.Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := by
    intro t
    simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  obtain ⟨b, hb, hN⟩ := H _ hc hp 0
  have hI : (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t)
      (by positivity : (2 * Real.pi) ≠ 0)]
    simp [integral_cos]
  have key : ∀ N : ℕ, 0 < N → (1 / 2 : ℝ) ≤ b N := by
    intro N hNpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    set δ : ℝ := 1 / (6 * N) with hδ
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ 1 := by
      rw [hδ, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      linarith
    have hmeas : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo 0 δ) ≠ 0 := by
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo]
      have : Set.Ioo 0 δ ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo 0 δ := by
        apply Set.inter_eq_left.mpr
        intro y hy
        exact ⟨hy.1.le, hy.2.le.trans hδle⟩
      rw [this, Real.volume_Ioo]
      simpa using hδpos
    obtain ⟨θ, hθ, hθb⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hmeas
      (MeasureTheory.ae_restrict_of_ae (hN N hNpos))
    rw [hI, sub_zero] at hθb
    have hterm : ∀ j ∈ Finset.range N,
        (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (0 + (j : ℝ) * θ)) := by
      intro j hj
      have hjN : (j : ℝ) + 1 ≤ N := by
        have := Finset.mem_range.mp hj
        exact_mod_cast this
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : 0 ≤ 2 * Real.pi * (0 + (j : ℝ) * θ) := by
        have := hθ.1
        have := Real.pi_pos
        positivity
      have h2 : 2 * Real.pi * (0 + (j : ℝ) * θ) ≤ Real.pi / 3 := by
        have hjθ : (j : ℝ) * θ ≤ 1 / 6 := by
          have : (j : ℝ) * θ ≤ N * δ := by
            apply mul_le_mul (by linarith) hθ.2.le hθ.1.le hNr.le
          have hNd : (N : ℝ) * δ = 1 / 6 := by
            rw [hδ]; field_simp
          linarith
        have := Real.pi_pos
        nlinarith
      have h3 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * (0 + (j : ℝ) * θ)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]) h2
      rw [Real.cos_pi_div_three] at h3
      exact h3
    have hsum : (N : ℝ) * (1 / 2) ≤ ∑ j ∈ Finset.range N,
        Real.cos (2 * Real.pi * (0 + (j : ℝ) * θ)) := by
      have := Finset.card_nsmul_le_sum (Finset.range N) _ (1 / 2 : ℝ) hterm
      simpa using this
    have havg : (1 / 2 : ℝ) ≤ OMA.S_mo_250634.rotationAverage
        (fun t : ℝ => Real.cos (2 * Real.pi * t)) N θ 0 := by
      unfold OMA.S_mo_250634.rotationAverage
      rw [le_div_iff₀ hNr]
      linarith
    have := le_abs_self (OMA.S_mo_250634.rotationAverage
        (fun t : ℝ => Real.cos (2 * Real.pi * t)) N θ 0)
    linarith
  have hev : ∀ᶠ N in Filter.atTop, b N < 1 / 2 :=
    hb (Iio_mem_nhds (by norm_num))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have h1 := hM (M + 1) (by omega)
  have h2 := key (M + 1) (by omega)
  linarith
