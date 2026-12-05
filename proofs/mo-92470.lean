import OMAStatements.S_mo_92470
import Mathlib

open scoped BigOperators
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  classical
  intro m n B A b hA hb
  let L := fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inl j))
  let R := fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inr j))
  let target := fun i => (b i : ℤ)
  have hcardL : (OMA.S_mo_92470.sums L).card ≤ 2 ^ (n / 2) := by
    apply le_trans (Finset.card_image_le)
    simp
  have hcardR : (OMA.S_mo_92470.sums R).card ≤ 2 ^ (n - n / 2) := by
    apply le_trans (Finset.card_image_le)
    simp
  refine ⟨hcardL, hcardR, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    let xl : Fin (n / 2) → Bool := fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j))
    let xr : Fin (n - n / 2) → Bool := fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j))
    have hy : OMA.S_mo_92470.selectedSum L xl ∈ OMA.S_mo_92470.sums L := by
      exact Finset.mem_image.mpr ⟨xl, Finset.mem_univ _, rfl⟩
    have hz : OMA.S_mo_92470.selectedSum R xr ∈ OMA.S_mo_92470.sums R := by
      exact Finset.mem_image.mpr ⟨xr, Finset.mem_univ _, rfl⟩
    have hsum : OMA.S_mo_92470.selectedSum A x =
        OMA.S_mo_92470.selectedSum L xl + OMA.S_mo_92470.selectedSum R xr := by
      funext i
      simp only [OMA.S_mo_92470.selectedSum, Pi.add_apply]
      rw [← (OMA.S_mo_92470.halfSplit n).sum_comp]
      simp [xl, xr, L, R]
    have heq : target - OMA.S_mo_92470.selectedSum L xl =
        OMA.S_mo_92470.selectedSum R xr := by
      dsimp [target]
      rw [← hx, hsum]
      funext i
      norm_num
    exact ⟨OMA.S_mo_92470.selectedSum L xl, hy, heq ▸ hz⟩
  · rintro ⟨y, hy, hz⟩
    rcases Finset.mem_image.mp hy with ⟨xl, -, hxl⟩
    rw [← hxl] at hz
    rcases Finset.mem_image.mp hz with ⟨xr, -, hxr⟩
    let x : Fin n → Bool := fun k =>
      match (OMA.S_mo_92470.halfSplit n).symm k with
      | Sum.inl j => xl j
      | Sum.inr j => xr j
    refine ⟨x, ?_⟩
    have hsum : OMA.S_mo_92470.selectedSum A x =
        OMA.S_mo_92470.selectedSum L xl + OMA.S_mo_92470.selectedSum R xr := by
      funext i
      simp only [OMA.S_mo_92470.selectedSum, Pi.add_apply]
      rw [← (OMA.S_mo_92470.halfSplit n).sum_comp]
      simp [x, L, R]
    rw [hsum, hxr]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
