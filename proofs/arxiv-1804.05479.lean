import OMAStatements.S_arxiv_1804_05479
import Mathlib

open OMA.S_arxiv_1804_05479 in
lemma OMA.exitRatio_neg (rho u v : ℝ) (hrho : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  have hA : Real.exp (-2 * -rho * u) = (Real.exp (-2 * rho * u))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hB : Real.exp (-2 * -rho * v) = (Real.exp (-2 * rho * v))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hA, hB]
  have hne : Real.exp (-2 * rho * v) ≠ Real.exp (-2 * rho * u) := by
    intro h
    have h1 := Real.exp_injective h
    apply huv
    have h2 : rho * (u - v) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hrho
    · linarith
  have hA0 := (Real.exp_pos (-2 * rho * u)).ne'
  have hB0 := (Real.exp_pos (-2 * rho * v)).ne'
  generalize Real.exp (-2 * rho * u) = A at *
  generalize Real.exp (-2 * rho * v) = B at *
  have hd1 : B - A ≠ 0 := sub_ne_zero.mpr hne
  have hd2 : A - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have e : A⁻¹ / (B⁻¹ - A⁻¹) = B / (A - B) := by
    have h3 : B⁻¹ - A⁻¹ = (A - B) / (A * B) := by
      field_simp
    rw [h3]
    field_simp
  rw [e]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hrho : drift / variance ≠ 0 := div_ne_zero hd hv.ne'
  have e1 := OMA.exitRatio_neg (drift / variance) a b hrho (hbx.trans hxa).ne'
  have e2 := OMA.exitRatio_neg (drift / variance) x b hrho hbx.ne'
  have e3 := OMA.exitRatio_neg (drift / variance) a x hrho hxa.ne'
  unfold OMA.S_arxiv_1804_05479.upperMean OMA.S_arxiv_1804_05479.lowerMean
  rw [neg_div, e1, e2, e3]
  constructor
  · field_simp
    ring
  · field_simp
    ring
