import OMAReductions.R_mo_336798_R1
import Mathlib.Data.Fintype.Prod

-- Credit: @sunidhiashtekar
section
open Classical

private noncomputable def cell {n : ℕ} (f : Fin n → Finset (Bool × Fin 3))
    (s t : Finset (Bool × Fin 3)) : Finset (Fin n) :=
  Finset.univ.filter fun x => s ⊆ f x ∧ ∀ j ∈ t, j ∉ f x

private theorem partition_cell {n : ℕ} (f : Fin n → Finset (Bool × Fin 3))
    (s t : Finset (Bool × Fin 3)) (i : Bool × Fin 3) :
    (cell f (insert i s) t).card + (cell f s (insert i t)).card = (cell f s t).card := by
  have hp : (cell f s t).filter (fun x => i ∈ f x) = cell f (insert i s) t := by
    ext x
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff]
    tauto
  have hn : (cell f s t).filter (fun x => i ∉ f x) = cell f s (insert i t) := by
    ext x
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
    tauto
  rw [← hp, ← hn]
  exact Finset.card_filter_add_card_filter_not _

theorem OMA.solution : OMA.R_mo_336798_R1.H2 := by
  intro n f g same
  have cells (t s) : (cell f s t).card = (cell g s t).card := by
    induction t using Finset.induction_on generalizing s with
    | empty => simpa [cell] using same s
    | insert i t hi ih =>
      have hf := partition_cell f s t i
      have hg := partition_cell g s t i
      rw [ih s, ih (insert i s)] at hf
      omega
  have single (h : Fin n → Finset (Bool × Fin 3)) (s : Finset (Bool × Fin 3)) :
      cell h s (Finset.univ \ s) = Finset.univ.filter (fun x => h x = s) := by
    ext x
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hs,ht⟩
      refine Finset.Subset.antisymm (fun j hj => ?_) hs
      by_contra hn
      exact ht j hn hj
    · rintro hx
      simp [hx]
  have fibers (s : Finset (Bool × Fin 3)) :
      Nonempty ({x // f x = s} ≃ {x // g x = s}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, ← single f, ← single g]
    exact cells _ _
  let E := fun s => (fibers s).some
  exact ⟨Equiv.ofFiberEquiv E, fun x => (Equiv.ofFiberEquiv_map E x).symm⟩

end
