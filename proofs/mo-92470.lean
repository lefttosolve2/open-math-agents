import OMAStatements.S_mo_92470
import Mathlib

open Finset OMA.S_mo_92470

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  classical
  have split : ∀ x : Fin n → Bool, selectedSum A x =
      selectedSum L (fun j => x (halfSplit n (Sum.inl j))) +
        selectedSum R (fun j => x (halfSplit n (Sum.inr j))) := by
    intro x
    funext i
    simp only [selectedSum, Pi.add_apply, L, R]
    rw [← Equiv.sum_comp (halfSplit n), Fintype.sum_sum_type]
  refine ⟨?_, ?_, ?_⟩
  · unfold sums
    refine (Finset.card_image_le).trans ?_
    simp
  · unfold sums
    refine (Finset.card_image_le).trans ?_
    simp
  · constructor
    · rintro ⟨x, hx⟩
      refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))), ?_, ?_⟩
      · unfold sums
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · unfold sums
        refine Finset.mem_image.mpr ⟨fun j => x (halfSplit n (Sum.inr j)), Finset.mem_univ _, ?_⟩
        rw [← hx, split x]
        abel
    · rintro ⟨y, hy, hz⟩
      unfold sums at hy hz
      obtain ⟨xl, _, hxl⟩ := Finset.mem_image.mp hy
      obtain ⟨xr, _, hxr⟩ := Finset.mem_image.mp hz
      refine ⟨fun j => Sum.elim xl xr ((halfSplit n).symm j), ?_⟩
      rw [split]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      have e1 : (fun j => xl j) = xl := rfl
      have e2 : (fun j => xr j) = xr := rfl
      rw [e1, e2, hxl, hxr]
      abel