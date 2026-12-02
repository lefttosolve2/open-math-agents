import OMAStatements.S_mo_258440
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ B t k l hk hl
  let S := (univ : Finset V).powersetCard t
  have hS : S.card = (Fintype.card V).choose t := by simp [S,card_powersetCard]
  have hST (A : Finset V) : S.filter (· ⊆ A) = A.powersetCard t := by
    ext T
    simp only [S,mem_filter,mem_powersetCard,subset_univ,true_and]
    tauto
  calc
    l * (Fintype.card V).choose t = ∑ T ∈ S, (B.filter (T ⊆ ·)).card := by
      rw [← hS, mul_comm]
      calc
        S.card*l = ∑ _ ∈ S, l := by simp
        _ = _ := sum_congr rfl fun T hT => (hl T (mem_powersetCard.mp hT).2).symm
    _ = ∑ A ∈ B, (S.filter (· ⊆ A)).card := by
      calc
        _ = ∑ T ∈ S, ∑ A ∈ B, if T ⊆ A then 1 else 0 :=
          sum_congr rfl fun T _ => (Finset.sum_boole (R := ℕ) (T ⊆ ·) B).symm
        _ = ∑ A ∈ B, ∑ T ∈ S, if T ⊆ A then 1 else 0 := Finset.sum_comm
        _ = _ := sum_congr rfl fun A _ => Finset.sum_boole (R := ℕ) (· ⊆ A) S
    _ = B.card * k.choose t := by
      simp_rw [hST, card_powersetCard]
      exact (sum_congr rfl fun A hA => congrArg (fun n => n.choose t) (hk A hA)).trans (by simp)
