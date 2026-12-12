import OMAStatements.S_mo_59432
import Mathlib

open Pointwise

private theorem upper (A : Finset ℤ) : 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    -- Every new sum uses a, and addition is commutative.
    let new := (insert a s).image (fun b => a + b)
    have hsub : insert a s + insert a s ⊆ (s + s) ∪ new := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
      · rcases Finset.mem_insert.mp hv with he | hv
        · subst v
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_insert_of_mem hu, add_comm a u⟩)
        · exact Finset.mem_union_left _ (Finset.add_mem_add hu hv)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hnew : new.card ≤ s.card + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_insert_of_notMem ha)
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  refine ⟨?_, upper A⟩
  simpa [two_mul] using cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
