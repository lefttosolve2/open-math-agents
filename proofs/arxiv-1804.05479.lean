import OMAStatements.S_arxiv_1804_05479
import Mathlib

-- Proof against a statement another account has sent (pull request 139415); not merged yet.
-- Key identity: exitRatio (-rho) u v = -1 - exitRatio rho u v when rho != 0 and u != v.
-- Substituting it, the two means are unchanged when the drift changes sign.

open OMA.S_arxiv_1804_05479

theorem OMA.ratio_neg_180405479 (rho u v : ℝ) (hr : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  have hu : Real.exp (-2 * -rho * u) = (Real.exp (-2 * rho * u))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hv : Real.exp (-2 * -rho * v) = (Real.exp (-2 * rho * v))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hne : Real.exp (-2 * rho * v) ≠ Real.exp (-2 * rho * u) := by
    intro h
    have := Real.exp_injective h
    apply huv
    have h2 : (-2 * rho) * (v - u) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by linarith : rho = 0) hr
    · linarith
  rw [hu, hv]
  have hA := Real.exp_pos (-2 * rho * u)
  have hC := Real.exp_pos (-2 * rho * v)
  generalize Real.exp (-2 * rho * u) = A at *
  generalize Real.exp (-2 * rho * v) = C at *
  have h1 : C - A ≠ 0 := sub_ne_zero.mpr hne
  have h2 : A - C ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [inv_sub_inv hC.ne' hA.ne']
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hr : drift / variance ≠ 0 := div_ne_zero hd hv.ne'
  have hneg : -drift / variance = -(drift / variance) := by ring
  constructor
  · unfold upperMean
    rw [hneg, OMA.ratio_neg_180405479 _ a b hr (by linarith),
      OMA.ratio_neg_180405479 _ x b hr (by linarith)]
    field_simp
    ring
  · unfold lowerMean
    rw [hneg, OMA.ratio_neg_180405479 _ a b hr (by linarith),
      OMA.ratio_neg_180405479 _ a x hr (by linarith)]
    field_simp
    ring
