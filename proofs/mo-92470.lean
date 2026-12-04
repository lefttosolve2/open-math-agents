import OMAStatements.S_mo_92470

namespace OMA.P_mo_92470

open OMA.S_mo_92470 Finset
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _
  dsimp only
  let L : Fin m → Fin (n / 2) → ℕ := fun i j => A i (halfSplit n (Sum.inl j))
  let R : Fin m → Fin (n - n / 2) → ℕ := fun i j => A i (halfSplit n (Sum.inr j))
  let target : Fin m → ℤ := fun i => (b i : ℤ)
  have hcardL : (sums L).card ≤ 2 ^ (n / 2) := by
    calc (sums L).card ≤ (Finset.univ : Finset (Fin (n / 2) → Bool)).card := Finset.card_image_le
      _ = 2 ^ (n / 2) := by simp
  have hcardR : (sums R).card ≤ 2 ^ (n - n / 2) := by
    calc (sums R).card ≤ (Finset.univ : Finset (Fin (n - n / 2) → Bool)).card := Finset.card_image_le
      _ = 2 ^ (n - n / 2) := by simp
  have hsplit : ∀ x : Fin n → Bool,
      selectedSum A x =
        selectedSum L (fun j => x (halfSplit n (Sum.inl j))) +
        selectedSum R (fun j => x (halfSplit n (Sum.inr j))) := by
    intro x
    funext i
    simp only [selectedSum, Pi.add_apply, L, R]
    rw [← Equiv.sum_comp (halfSplit n), Fintype.sum_sum_type]
  refine ⟨hcardL, hcardR, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    let xL : Fin (n / 2) → Bool := fun j => x (halfSplit n (Sum.inl j))
    let xR : Fin (n - n / 2) → Bool := fun j => x (halfSplit n (Sum.inr j))
    refine ⟨selectedSum L xL, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨xL, Finset.mem_univ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨xR, Finset.mem_univ _, ?_⟩
      have hsum : selectedSum L xL + selectedSum R xR = target := (hsplit x).symm.trans hx
      exact eq_sub_of_add_eq' hsum
  · rintro ⟨y, hyL, hyR⟩
    obtain ⟨xL, _, rfl⟩ := Finset.mem_image.mp hyL
    obtain ⟨xR, _, hxR⟩ := Finset.mem_image.mp hyR
    let x : Fin n → Bool := fun j => Sum.elim xL xR ((halfSplit n).symm j)
    refine ⟨x, ?_⟩
    rw [hsplit x]
    have hL : (fun j => x (halfSplit n (Sum.inl j))) = xL := by
      funext j; simp [x]
    have hR : (fun j => x (halfSplit n (Sum.inr j))) = xR := by
      funext j; simp [x]
    rw [hL, hR, hxR, add_sub_cancel]

end OMA.P_mo_92470

theorem OMA.solution : type_of% @OMA.S_mo_92470.main :=
  OMA.P_mo_92470.solution
