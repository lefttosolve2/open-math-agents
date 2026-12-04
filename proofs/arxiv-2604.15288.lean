import OMAStatements.S_arxiv_2604_15288
import Mathlib

open OMA.S_arxiv_2604_15288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU0 hU1 hX0 hX1 hZ0 hZ1 hY0 hY1 hpos xs y
  set q : X → ℝ := fun x => ∑ u, pU u * pX u x with hq_def
  set r : X → Z → ℝ := fun x z => ∑ u, pU u * pX u x * pY z u y with hr_def
  have hobs : ∀ x z, obs pU pX pZ pY x z y = pZ x z * r x z := by
    intro x z
    simp only [obs, hr_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hxz : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * q x := by
    intro x z
    simp only [obsXZ, obs, hq_def]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, hY1 z u]
    ring
  have hx : ∀ x, obsX pU pX pZ pY x = q x := by
    intro x
    simp only [obsX, hxz, ← Finset.sum_mul, hZ1 x, one_mul]
  have hXZpos : ∀ x z, 0 < obsXZ pU pX pZ pY x z := by
    intro x z
    have h1 : obs pU pX pZ pY x z y ≤ obsXZ pU pX pZ pY x z := by
      unfold obsXZ
      exact Finset.single_le_sum (f := fun y' => obs pU pX pZ pY x z y')
        (fun y' _ => (hpos x z y').le) (Finset.mem_univ y)
    exact lt_of_lt_of_le (hpos x z y) h1
  have hne : ∀ x z, pZ x z ≠ 0 ∧ q x ≠ 0 := by
    intro x z
    have := (hXZpos x z).ne'
    rw [hxz] at this
    exact mul_ne_zero_iff.mp this
  have hfd : frontDoor pU pX pZ pY xs y = ∑ z, pZ xs z * ∑ x, r x z := by
    unfold frontDoor
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hxz, hx]
    have hq0 : q xs ≠ 0 := (hne xs z).2
    rw [mul_div_assoc, div_self hq0, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hobs, hxz, hx]
    have h1 := (hne x z).1
    have h2 := (hne x z).2
    field_simp
  rw [hfd]
  have hsum : ∀ z, ∑ x, r x z = ∑ u, pU u * pY z u y := by
    intro z
    simp only [hr_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : ∑ x, pU u * pX u x * pY z u y = pU u * pY z u y * ∑ x, pX u x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hX1 u, mul_one]
  simp only [hsum, doEffect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
