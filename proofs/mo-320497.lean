import OMAStatements.S_mo_320497
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

-- Problem: volume of Hamming balls in (ℤ/2)ⁿ (MathOverflow 320497)
-- Credit: @yhay81
-- y ↦ {i | x i ≠ y i} is a bijection onto subsets of Fin n carrying hammingDist x y to the
-- size; subsets of size ≤ k are counted fibrewise by size.

namespace OMA.P320497

theorem z2 : ∀ a b : ZMod 2, a ≠ b ↔ b = a + 1 := by decide

theorem z2' : ∀ a : ZMod 2, a ≠ a + 1 := by decide

theorem subsets (n k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k).card =
      ∑ i ∈ Finset.range (k + 1), n.choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S : Finset (Fin n) => S.card)
    (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have : (Finset.filter (fun S : Finset (Fin n) => S.card = i)
        (Finset.filter (fun S : Finset (Fin n) => S.card ≤ k) Finset.univ)) =
        Finset.powersetCard i Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

end OMA.P320497

open OMA.P320497 in
theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  rw [← subsets n k]
  apply Finset.card_bij' (fun y _ => Finset.univ.filter fun i => x i ≠ y i)
    (fun S _ => fun i => if i ∈ S then x i + 1 else x i)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    have e : hammingDist x (fun i => if i ∈ S then x i + 1 else x i) = S.card := by
      unfold hammingDist
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp [h, z2']
      · simp [h]
    rw [e]; exact hS
  · intro y _
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ((z2 _ _).1 h).symm
    · push Not at h; exact h
  · intro S _
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · simp [h, z2']
    · simp [h]
