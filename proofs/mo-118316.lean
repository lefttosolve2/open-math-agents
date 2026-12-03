import OMAStatements.S_mo_118316
import Mathlib

/-!
Disproof of mo-118316. Take `n = 1`, `j = 0`, `p = ∞`, `q = 1` and the plane wave
`f x = e^{2πi⟪x, v⟫}` with `‖v‖ = 1`. By Fourier inversion for Schwartz functions,
`∫ f · 𝓕φ = φ v`, which vanishes when the support of `φ` misses the annulus `1/2 ≤ |ξ| ≤ 2`
containing `v`. So `f` satisfies the Fourier support condition, is bounded (`‖f‖_∞ ≤ 1`), and has
`|f| = 1`, hence `‖f‖_1 = ∞`: no constant `C` gives `‖f‖_1 ≤ C ‖f‖_∞`.
Credit: @yhay81
-/

open MeasureTheory
open scoped ENNReal FourierTransform

private abbrev V1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def v0 : V1 := EuclideanSpace.single 0 1

private noncomputable def wave (x : V1) : ℂ := ((Real.fourierChar (inner ℝ x v0) : Circle) : ℂ)

private theorem wave_norm (x : V1) : ‖wave x‖ = 1 := by
  simp [wave, Circle.norm_coe]

private theorem wave_cont : Continuous wave := by
  unfold wave
  fun_prop

private theorem wave_pairing (φ : SchwartzMap V1 ℂ) :
    (∫ x, wave x * (𝓕 (φ : V1 → ℂ)) x) = φ v0 := by
  have hinv := Continuous.fourierInv_fourier_eq φ.continuous φ.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable)
  have h := congrFun hinv v0
  rw [Real.fourierInv_eq] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  simp [wave, Circle.smul_def]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118316.main) := by
  intro hmain
  obtain ⟨C, _, hC⟩ := hmain 1 0 ∞ 1 one_pos le_top le_rfl
  have hv : ‖v0‖ = 1 := by simp [v0]
  have hmem : MemLp wave ∞ volume :=
    memLp_top_of_bound wave_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (wave_norm x).le)
  have hsupp : ∀ φ : SchwartzMap V1 ℂ, HasCompactSupport (φ : _ → ℂ) →
      Disjoint (tsupport (φ : _ → ℂ))
        {ξ : V1 | (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)} →
      (∫ x, wave x * (𝓕 (φ : _ → ℂ)) x) = 0 := by
    intro φ _ hd
    rw [wave_pairing]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem'
    have hin : v0 ∈ {ξ : V1 | (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)} := by
      simp only [Set.mem_ofPred_eq, hv]
      norm_num
    exact Set.disjoint_left.1 hd hmem' hin
  have h := hC wave hmem hsupp
  have h1 : eLpNorm wave 1 volume = ∞ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have : ∀ x, ‖wave x‖ₑ = 1 := fun x => by
      rw [← ofReal_norm, wave_norm]; simp
    simp only [this, lintegral_const, one_mul]
    exact measure_univ_of_isAddLeftInvariant _
  rw [h1] at h
  have hlt : ENNReal.ofReal C * eLpNorm wave ∞ volume < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem.eLpNorm_lt_top
  exact absurd h (not_le.2 hlt)
