import OMAStatements.S_mo_425657

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory Set Real
open OMA.S_mo_425657

private lemma integral_indicator_Ioc_spatial {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    ∫ y, (Ioc a b).indicator (fun _ => c) y ∂spatialMeasure = (b - a) * c := by
  rw [integral_indicator_const c measurableSet_Ioc, smul_eq_mul, Measure.real_def]
  have hsub : Ioc a b ⊆ Ioc 0 π := Ioc_subset_Ioc ha hb
  rw [spatialMeasure, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425657.main) := by
  intro hmain
  have hpi : 0 < π := Real.pi_pos
  obtain ⟨K, hval, _, _⟩ :=
    hmain 1 zero_lt_one ⟨0, ⟨le_refl 0, zero_le_one⟩⟩ (fun _ => (1 : ℝ)) contDiffOn_const
  haveI : IsFiniteMeasure spatialMeasure :=
    ⟨by rw [spatialMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let s₁ : Set ℝ := Ioc 0 (π / 3)
  let s₂ : Set ℝ := Ioc (π / 3) π
  let φ₁ : ℝ → ℝ := s₁.indicator (fun _ => π)
  let φ₂ : ℝ → ℝ := s₂.indicator (fun _ => -(π / 2))
  let φ : ℝ → ℝ := fun y => φ₁ y + φ₂ y
  have hφ₁ : MemLp φ₁ 2 spatialMeasure := (memLp_const π).indicator measurableSet_Ioc
  have hφ₂ : MemLp φ₂ 2 spatialMeasure := (memLp_const (-(π / 2))).indicator measurableSet_Ioc
  have hφ : MemLp φ 2 spatialMeasure := hφ₁.add hφ₂
  let gLp : Lp ℝ 2 spatialMeasure := hφ.toLp φ
  have hgae : (gLp : ℝ → ℝ) =ᵐ[spatialMeasure] φ := hφ.coeFn_toLp
  have hint_φ : ∫ y, φ y ∂spatialMeasure = 0 := by
    change ∫ y, φ₁ y + φ₂ y ∂spatialMeasure = 0
    rw [integral_add (hφ₁.integrable one_le_two) (hφ₂.integrable one_le_two)]
    have h1 : ∫ y, φ₁ y ∂spatialMeasure = (π / 3 - 0) * π :=
      integral_indicator_Ioc_spatial (le_refl 0) (by linarith) (by linarith)
    have h2 : ∫ y, φ₂ y ∂spatialMeasure = (π - π / 3) * (-(π / 2)) :=
      integral_indicator_Ioc_spatial (by linarith) (by linarith) (le_refl π)
    rw [h1, h2]
    ring
  have hzero : ∫ y, gLp y ∂spatialMeasure = 0 := by
    rw [integral_congr_ae hgae, hint_φ]
  let g : H10 := ⟨gLp, hzero⟩
  let f : C(Icc (0 : ℝ) 1, H10) := ContinuousMap.const _ g
  have h0 := hval f 0 ⟨le_refl 0, hpi.le⟩
  have hlhs : value (K f) 0 = 0 := by
    simp [value]
  have hae_sin : (fun y => (1 : ℝ) * Real.sin ((f ⟨0, ⟨le_refl 0, zero_le_one⟩⟩).val y)) =ᵐ[spatialMeasure]
      s₂.indicator (fun _ => (-1 : ℝ)) := by
    have hmem : ∀ᵐ y ∂spatialMeasure, y ∈ Ioc 0 π := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hgae, hmem] with y hy hyIoc
    change (1 : ℝ) * Real.sin (gLp y) = s₂.indicator (fun _ => (-1 : ℝ)) y
    rw [one_mul, hy]
    change Real.sin (φ₁ y + φ₂ y) = s₂.indicator (fun _ => (-1 : ℝ)) y
    by_cases hle : y ≤ π / 3
    · have hy1 : y ∈ s₁ := ⟨hyIoc.1, hle⟩
      have hy2 : y ∉ s₂ := fun h => not_lt_of_ge hle h.1
      simp [φ₁, φ₂, indicator_of_mem hy1, indicator_of_notMem hy2]
    · have hgt : π / 3 < y := lt_of_not_ge hle
      have hy1 : y ∉ s₁ := fun h => not_lt_of_ge h.2 hgt
      have hy2 : y ∈ s₂ := ⟨hgt, hyIoc.2⟩
      simp [φ₁, φ₂, indicator_of_notMem hy1, indicator_of_mem hy2]
  have hrhs : ∫ y, (1 : ℝ) * Real.sin ((f ⟨0, ⟨le_refl 0, zero_le_one⟩⟩).val y) ∂spatialMeasure =
      (π - π / 3) * (-1) := by
    rw [integral_congr_ae hae_sin]
    exact integral_indicator_Ioc_spatial (by linarith) (by linarith) (le_refl π)
  rw [hlhs, hrhs] at h0
  linarith
