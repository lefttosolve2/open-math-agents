import OMAStatements.S_mo_196356
import Mathlib
open MeasureTheory
namespace H196356
open OMA.S_mo_196356
lemma young (ψ : ℝ → ℝ) (x y : ℝ) (h : conj ψ y ≠ ⊤) :
    x * y ≤ ψ x + (conj ψ y).toReal := by
  have hb : conj ψ y ≠ ⊥ := by
    intro hb
    have : (((0:ℝ) * y - ψ 0 : ℝ) : EReal) ≤ conj ψ y := le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) 0
    rw [hb] at this; exact absurd this (by simp)
  have : (((x * y - ψ x : ℝ)) : EReal) ≤ conj ψ y := le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) x
  have h2 := EReal.toReal_le_toReal this (EReal.coe_ne_bot _) h
  rw [EReal.toReal_coe] at h2; linarith
lemma bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ) (X Y : Ω → ℝ) (a b : ℝ)
    (ha : Admissible μ (fun x => (ψ x : EReal)) X a) (hb : Admissible μ (conj ψ) Y b) :
    ∫ ω, X ω * Y ω ∂μ ≤ 2 * a * b := by
  obtain ⟨ha0, -, hai, hale⟩ := ha
  obtain ⟨hb0, hbt, hbi, hble⟩ := hb
  simp only [EReal.toReal_coe] at hai hale
  by_cases hI : Integrable (fun ω => X ω * Y ω) μ
  · have hmono : ∫ ω, X ω * Y ω ∂μ ≤ ∫ ω, a * b * (ψ (X ω / a) + (conj ψ (Y ω / b)).toReal) ∂μ := by
      apply integral_mono_ae hI ((hai.add hbi).const_mul _)
      filter_upwards [hbt] with ω hω
      have := young ψ (X ω / a) (Y ω / b) hω
      have e : X ω * Y ω = a * b * ((X ω / a) * (Y ω / b)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [integral_const_mul, integral_add hai hbi] at hmono
    have : a * b * (∫ ω, ψ (X ω / a) ∂μ + ∫ ω, (conj ψ (Y ω / b)).toReal ∂μ) ≤ a * b * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · rw [integral_undef hI]; positivity
end H196356
open OMA.S_mo_196356 H196356 in
theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ hψ hconv h0 X Y hX hY hA hB
  set SX := {c : ℝ | Admissible μ (fun x => (ψ x : EReal)) X c}
  set SY := {c : ℝ | Admissible μ (conj ψ) Y c}
  have bX : BddBelow SX := ⟨0, fun c hc => hc.1.le⟩
  have bY : BddBelow SY := ⟨0, fun c hc => hc.1.le⟩
  have nX : 0 ≤ orliczNorm μ (fun x => (ψ x : EReal)) X := le_csInf hA (fun c hc => hc.1.le)
  have nY : 0 ≤ orliczNorm μ (conj ψ) Y := le_csInf hB (fun c hc => hc.1.le)
  set I := ∫ ω, X ω * Y ω ∂μ
  by_cases hI : I ≤ 0
  · have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) nX) nY; linarith
  push_neg at hI
  have step1 : ∀ b ∈ SY, I / (2 * b) ≤ orliczNorm μ (fun x => (ψ x : EReal)) X := by
    intro b hb
    apply le_csInf hA
    intro a ha
    have := bound μ ψ X Y a b ha hb
    rw [div_le_iff₀ (by have := hb.1; positivity)]; linarith
  have hXpos : 0 < orliczNorm μ (fun x => (ψ x : EReal)) X := by
    obtain ⟨b, hb⟩ := hB
    have := step1 b hb
    have : 0 < I / (2 * b) := div_pos hI (by have := hb.1; positivity)
    linarith
  have step2 : I / (2 * orliczNorm μ (fun x => (ψ x : EReal)) X) ≤ orliczNorm μ (conj ψ) Y := by
    apply le_csInf hB
    intro b hb
    have := step1 b hb
    have hb0 := hb.1
    rw [div_le_iff₀ (by positivity)] at this ⊢
    nlinarith
  rw [div_le_iff₀ (by positivity)] at step2
  linarith
