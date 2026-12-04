import OMAStatements.S_mo_92470
import Mathlib
open scoped BigOperators
open Finset

namespace OMA.X_mo_92470
open OMA.S_mo_92470

theorem card_sums {m k : ℕ} (A : Fin m → Fin k → ℕ) : (sums A).card ≤ 2 ^ k := by
  unfold sums
  refine (card_image_le).trans ?_
  simp

theorem split_sum {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    selectedSum A x =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j))) (fun j => x (halfSplit n (Sum.inl j))) +
      selectedSum (fun i j => A i (halfSplit n (Sum.inr j))) (fun j => x (halfSplit n (Sum.inr j))) := by
  funext i
  simp only [selectedSum, Pi.add_apply]
  rw [← (halfSplit n).sum_comp, Fintype.sum_sum_type]

end OMA.X_mo_92470

open OMA.X_mo_92470 OMA.S_mo_92470 in
theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  refine ⟨card_sums _, card_sums _, ?_⟩
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))), ?_, ?_⟩
    · unfold sums; simp
    · unfold sums
      simp only [mem_image, mem_univ, true_and]
      refine ⟨fun j => x (halfSplit n (Sum.inr j)), ?_⟩
      rw [← hx, split_sum A x]
      simp [L, R]
  · rintro ⟨y, hy, hr⟩
    unfold sums at hy hr
    simp only [mem_image, mem_univ, true_and] at hy hr
    obtain ⟨xL, rfl⟩ := hy
    obtain ⟨xR, hxR⟩ := hr
    refine ⟨fun j => Sum.elim xL xR ((halfSplit n).symm j), ?_⟩
    rw [split_sum A]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [show (fun i j => A i (halfSplit n (Sum.inr j))) = R from rfl, hxR]
    simp [L]
