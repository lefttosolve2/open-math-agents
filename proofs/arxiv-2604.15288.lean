import OMAStatements.S_arxiv_2604_15288
import Mathlib

open OMA.S_arxiv_2604_15288

namespace OMA.P_arxiv_2604_15288
end OMA.P_arxiv_2604_15288

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU _ hX hXs hZ hZs hY hYs hpos xs y
  obtain ⟨a, ha⟩ : ∃ a : X → ℝ, a = fun x => ∑ u, pU u * pX u x := ⟨_, rfl⟩
  have hobs : ∀ x z, obs pU pX pZ pY x z y = pZ x z * ∑ u, pU u * pX u x * pY z u y := by
    intro x z
    simp only [obs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hXZ : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * a x := by
    intro x z
    simp only [obsXZ, obs, ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : ∑ y, pU u * pX u x * pZ x z * pY z u y = pU u * pX u x * pZ x z * ∑ y, pY z u y := by
      rw [Finset.mul_sum]
    rw [this, hYs]; ring
  have hXm : ∀ x, obsX pU pX pZ pY x = a x := by
    intro x
    simp only [obsX, hXZ]
    rw [← Finset.sum_mul, hZs, one_mul]
  have hXZpos : ∀ x z, 0 < pZ x z * a x := by
    intro x z
    rw [← hXZ]
    simp only [obsXZ]
    exact lt_of_lt_of_le (hpos x z y)
      (Finset.single_le_sum (f := fun y => obs pU pX pZ pY x z y)
        (fun y _ => (hpos x z y).le) (Finset.mem_univ y))
  unfold frontDoor
  simp only [hXZ, hXm, hobs]
  unfold doEffect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : pZ xs z * a xs / a xs = pZ xs z := by
    have := hXZpos xs z
    have ha0 : a xs ≠ 0 := by
      intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this
    field_simp
  have h2 : ∀ x, (pZ x z * ∑ u, pU u * pX u x * pY z u y) / (pZ x z * a x) * a x =
      ∑ u, pU u * pX u x * pY z u y := by
    intro x
    have := hXZpos x z
    have hne : pZ x z * a x ≠ 0 := this.ne'
    have hp : pZ x z ≠ 0 := left_ne_zero_of_mul hne
    have ha0 : a x ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  rw [h1, Finset.sum_congr rfl fun x _ => h2 x]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hXs]; ring
