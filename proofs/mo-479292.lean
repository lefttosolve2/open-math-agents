import OMAStatements.S_mo_479292
import Mathlib

open MeasureTheory Filter Topology

-- Counterexample: E = {0}, mu = Dirac mass at 0. All Fourier coefficients have norm 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα, -, φ, -, hφ, H⟩
  have hpor : OMA.S_mo_479292.DirPorous α ({0} : Set UnitAddCircle) := by
    refine ⟨1, one_pos, ?_⟩
    intro θ hθ ε hε hε1
    rw [Set.mem_singleton_iff] at hθ
    subst hθ
    have h1 : ε ^ α < 1 := Real.rpow_lt_one hε.le hε1 hα
    have h0 : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le α
    have ha : 0 < min ε ((1 - ε ^ α) / 2) := lt_min hε (by linarith)
    have ha1 : min ε ((1 - ε ^ α) / 2) ≤ (1 - ε ^ α) / 2 := min_le_right _ _
    have ha2 : min ε ((1 - ε ^ α) / 2) ≤ ε := min_le_left _ _
    refine ⟨min ε ((1 - ε ^ α) / 2), min ε ((1 - ε ^ α) / 2) + ε ^ α,
      by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Set.disjoint_singleton_right]
      rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ht
      have hn' : (n : ℝ) = t := by simpa using hn
      have hn0 : (0 : ℝ) < n := by rw [hn']; linarith
      have hn1 : (n : ℝ) < 1 := by rw [hn']; linarith
      have h3 : (0 : ℤ) < n := by exact_mod_cast hn0
      have h4 : n < 1 := by exact_mod_cast hn1
      omega
    · have hmem : ((min ε ((1 - ε ^ α) / 2) : ℝ) : UnitAddCircle) ∈
          OMA.S_mo_479292.arc (min ε ((1 - ε ^ α) / 2)) (min ε ((1 - ε ^ α) / 2) + ε ^ α) :=
        ⟨_, ⟨le_refl _, by linarith⟩, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_zero_left, UnitAddCircle.norm_eq]
      have h5 := round_le (min ε ((1 - ε ^ α) / 2)) 0
      simp only [Int.cast_zero, sub_zero] at h5
      rw [abs_of_pos ha] at h5
      linarith
  have hμ : (Measure.dirac (0 : UnitAddCircle)) ({0} : Set UnitAddCircle)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  obtain ⟨C, hC⟩ := H (Measure.dirac 0) inferInstance {0} isClosed_singleton hpor hμ
  have hlim : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa using hφ.const_mul C
  have hev : ∀ᶠ n in atTop, C * φ n < 1 := hlim.eventually_lt_const one_pos
  obtain ⟨n, hn1, hn2⟩ := (hC.and hev).exists
  rw [integral_dirac, fourier_eval_zero] at hn1
  simp at hn1
  linarith
