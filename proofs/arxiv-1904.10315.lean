import OMAStatements.S_arxiv_1904_10315
import Mathlib

namespace Local
open PowerSeries OMA.S_arxiv_1904_10315
lemma root_sq (β : ℂ) (hb : β ^ 2 = -1) :
    (rescale (4 * (β ^ 2 - 1)) (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ))) ^ 2 =
      1 - 8 * X := by
  have h : (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)) ^ 2 = 1 + X := by
    rw [sq, ← binomialSeries_add, add_halves,
      ← Nat.cast_one (R := ℂ), binomialSeries_nat]
    simp
  rw [← map_pow, h]
  simp [hb, map_ofNat]
  <;> norm_num
  <;> ring
lemma root_zero (β : ℂ) :
    constantCoeff (rescale (4 * (β ^ 2 - 1)) (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ))) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
end Local

open PowerSeries OMA.S_arxiv_1904_10315
 theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10315.main := by
  intro α β ha hb L
  let S := rescale (4 * (β ^ 2 - 1)) (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ))
  have hs : S ^ 2 = 1 - 8 * X := Local.root_sq β hb
  have hs0 : constantCoeff S = 1 := Local.root_zero β
  have ha' : (C α : PowerSeries ℂ) ^ 2 = 1 := by simpa using congrArg C ha
  have hb' : (C β : PowerSeries ℂ) ^ 2 = -1 := by simpa using congrArg C hb
  have hd : constantCoeff (1 - 4 * X : PowerSeries ℂ) ≠ 0 := by simp
  have hf : rootFormula α β * (1 - 4 * X) = 4 * C β * X + C α * S := by
    unfold rootFormula
    rw [mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
    · simp [S, map_mul, map_ofNat]
    · exact hd
  have hf0 : constantCoeff (rootFormula α β) = α := by
    have := congrArg constantCoeff hf
    simpa [hs0] using this
  have he : (rootFormula α β) ^ 2 - 1 = 4 * X * (rootFormula α β + C β) ^ 2 := by
    have hdne : (1 - 4 * X : PowerSeries ℂ) ≠ 0 := by
      intro h
      apply hd
      rw [h, map_zero]
    apply mul_left_cancel₀ hdne
    linear_combination
      ((1 - 4 * X) * rootFormula α β + 4 * C β * X + C α * S - 8 * X * C β) * hf
      + (C α)^2 * hs + (1 - 8 * X) * ha' - 4 * X * hb' 
  constructor
  · rintro ⟨h0, hL⟩
    have hp : (L - rootFormula α β) *
        ((1 - 4 * X) * (L + rootFormula α β) - 8 * X * C β) = 0 := by
      linear_combination hL - he
    rcases mul_eq_zero.mp hp with h | h
    · exact sub_eq_zero.mp h
    · have hc := congrArg constantCoeff h
      have haa : α ≠ 0 := by intro h; simp [h] at ha
      have hc' : α + α = 0 := by
        simpa only [map_sub, map_mul, map_add, map_one, map_ofNat,
          constantCoeff_X, constantCoeff_C, h0, hf0, mul_zero,
          sub_zero, zero_mul, one_mul, map_zero] using hc
      exact False.elim (haa (by linear_combination (1 / 2 : ℂ) * hc'))
  · rintro rfl
    exact ⟨hf0, he⟩
