import OMAStatements.S_mo_320464
import Mathlib

/-!
# Maximum number of integral roots of an irreducible integer polynomial (MathOverflow 320464)

Shows an irreducible `p : Polynomial ℤ` has at most one integer root: any root `x` gives
`X - C x ∣ p`, forcing `p = (X - C x) * u` with `u` a unit (`C (±1)`), which cannot
vanish at any `y ≠ x`.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  by_contra hxy
  have hdvd : X - C x ∣ p := dvd_iff_isRoot.mpr hx.2
  obtain ⟨u, hu_eq⟩ := hdvd
  have hnot : ¬ IsUnit (X - C x) := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h0
    omega
  have hu : IsUnit u := (hp.isUnit_or_isUnit hu_eq).resolve_left hnot
  obtain ⟨c, hc_unit, hcu⟩ := isUnit_iff.mp hu
  have hev : p.eval y = 0 := hy.2
  rw [hu_eq, ← hcu] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  rcases mul_eq_zero.mp hev with hsub | hc0
  · exact hxy (sub_eq_zero.mp hsub).symm
  · exact hc_unit.ne_zero hc0
