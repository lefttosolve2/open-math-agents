import OMAStatements.S_arxiv_1804_05479

/-!
Evenness of the explicit conditional-exit means, whole root arxiv-1804.05479.

Source: Philip A. Ernst, L.C.G. Rogers, Quan Zhou, "When is it best to follow
the leader?", Stochastic Processes and their Applications 130(6) (2020),
3394-3407, https://doi.org/10.1016/j.spa.2019.09.017; arXiv:1804.05479,
Section 5, remark following Lemma 1. Refereed journal article.
Canonical formalization: @unbowedgod, PR #139415.
Uses: #139415 (definitions only).

The argument below is written here: invert the exponentials in exitRatio,
prove its sign-reversal identity, and substitute it into both mean formulas.
No external proof code is copied. This is the selected identity of explicit
functions, not the open optimality question about uniform-prior search.
-/

namespace OMA.Exit180405479

open OMA.S_arxiv_1804_05479

lemma inverse_ratio (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hBA : B ≠ A) :
    A⁻¹ / (B⁻¹ - A⁻¹) = -1 - A / (B - A) := by
  have hD : B - A ≠ 0 := sub_ne_zero.mpr hBA
  have hDi : B⁻¹ - A⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hBA)
  apply (div_eq_iff hDi).2
  field_simp [hA, hB, hD]
  <;> ring

lemma ratio_neg (rho u v : ℝ) (hr : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  have he : Real.exp (-2 * rho * v) ≠ Real.exp (-2 * rho * u) := by
    intro h
    have hv : v = u := mul_left_cancel₀
      (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hr) (Real.exp_injective h)
    exact huv hv.symm
  dsimp [exitRatio]
  rw [show -2 * (-rho) * u = -(-2 * rho * u) by ring,
    show -2 * (-rho) * v = -(-2 * rho * v) by ring,
    Real.exp_neg, Real.exp_neg]
  exact inverse_ratio _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _) he


end OMA.Exit180405479

open OMA.S_arxiv_1804_05479 OMA.Exit180405479

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hr : drift / variance ≠ 0 := div_ne_zero hd (ne_of_gt hv)
  have hab : a ≠ b := (lt_trans hbx hxa).ne'
  constructor
  · simp only [upperMean, neg_div, div_neg]
    rw [ratio_neg _ _ _ hr hab, ratio_neg _ _ _ hr hbx.ne']
    ring
  · simp only [lowerMean, neg_div, div_neg]
    rw [ratio_neg _ _ _ hr hab, ratio_neg _ _ _ hr hxa.ne']
    ring
