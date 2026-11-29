import OMAStatements.S_mo_33796
import Mathlib

open OMA.S_mo_33796

theorem OMA.solution : type_of% @OMA.S_mo_33796.main := by
  intro n p D
  classical
  have hfeas : ∀ π : Equiv.Perm (Fin n), feasible p D π ↔ (∑ i, p i) ≤ D := by
    intro π
    have hsum : (∑ i, p (π i)) = ∑ i, p i := Equiv.sum_comp π p
    constructor
    · intro h
      cases n with
      | zero => simpa using (Nat.zero_le D)
      | succ m =>
        have hI : Finset.Iic (Fin.last m) = Finset.univ := by
          ext i
          simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
          exact Fin.le_last i
        simpa [feasible, hI, hsum] using (h (Fin.last m))
    · intro h k
      have hle : (∑ i ∈ Finset.Iic k, p (π i)) ≤ ∑ i, p (π i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        intros
        omega
      exact hle.trans (by simpa [hsum] using h)
  by_cases h : (∑ i, p i) ≤ D
  · have hall : ∀ π : Equiv.Perm (Fin n), feasible p D π := fun π => (hfeas π).mpr h
    simp [h, hall, Nat.card_eq_fintype_card, Fintype.card_perm]
  · have hnone : ∀ π : Equiv.Perm (Fin n), ¬ feasible p D π := fun π hp => h ((hfeas π).mp hp)
    simp [h, hnone, Nat.card_eq_fintype_card]
