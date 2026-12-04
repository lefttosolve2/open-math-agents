import OMAStatements.S_mo_467259
import Mathlib

/-! Classes of subgroups are at most as many as subgroups, and a subgroup H is determined by the set of its
elements other than 1, a subset of the n - 1 elements other than 1. -/

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  intro G _ _
  classical
  have hfin : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have hsurj : Function.Surjective
      (fun H : Subgroup G => (Quotient.mk'' H : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))) :=
    fun q => Quotient.exists_rep q
  refine le_trans (Nat.card_le_card_of_surjective _ hsurj) ?_
  have hinj : Function.Injective (fun H : Subgroup G =>
      (⟨(Finset.univ.filter (· ∈ H)).erase 1, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase _ (Finset.subset_univ _))⟩ :
        ((Finset.univ : Finset G).erase 1).powerset)) := by
    intro H K hHK
    have h : (Finset.univ.filter (· ∈ H)).erase 1 = (Finset.univ.filter (· ∈ K)).erase 1 :=
      congrArg Subtype.val hHK
    ext x
    by_cases hx : x = 1
    · subst hx
      exact ⟨fun _ => K.one_mem, fun _ => H.one_mem⟩
    · have hx' := congrArg (fun s : Finset G => x ∈ s) h
      simpa [Finset.mem_erase, hx] using hx'
  refine le_trans (Nat.card_le_card_of_injective _ hinj) (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
