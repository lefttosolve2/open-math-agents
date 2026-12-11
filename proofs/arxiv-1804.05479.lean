import OMAStatements.S_arxiv_1804_05479
import Mathlib

open OMA.S_arxiv_1804_05479

private lemma ratio_alg (A B : ℝ) (ha : A ≠ 0) (hb : B ≠ 0) (hd : B - A ≠ 0) :
    A⁻¹ / (B⁻¹ - A⁻¹) = -1 - A / (B - A) := by
  field_simp [ha, hb, hd]
  ring_nf
  field_simp [hd]
  apply (div_eq_iff (show -B + A ≠ 0 by intro hz; apply hd; linarith)).2
  norm_num

private lemma exitRatio_neg (rho u v : ℝ) (h : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  rw [show -2 * -rho * u = -(-2 * rho * u) by ring, show -2 * -rho * v = -(-2 * rho * v) by ring, Real.exp_neg, Real.exp_neg]
  apply ratio_alg _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  intro hz
  have he := Real.exp_injective (sub_eq_zero.mp hz)
  exact huv (mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) h) he.symm)

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hdr hv
  have hr : drift / variance ≠ 0 := div_ne_zero hdr (ne_of_gt hv)
  have hab : a ≠ b := by linarith
  have hxb : x ≠ b := by linarith
  have hax : a ≠ x := by linarith
  have eab := exitRatio_neg (drift / variance) a b hr hab
  have exb := exitRatio_neg (drift / variance) x b hr hxb
  have eax := exitRatio_neg (drift / variance) a x hr hax
  constructor
  · unfold upperMean
    rw [show -drift / variance = -(drift / variance) by ring, eab, exb]
    field_simp [hdr]
    ring
  · unfold lowerMean
    rw [show -drift / variance = -(drift / variance) by ring, eab, eax]
    field_simp [hdr]
    ring
