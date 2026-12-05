import OMAStatements.S_mo_286594
import Mathlib

/-!
# Proof of `OMA.S_mo_286594.main`

If a family `s` of subsets of `Fin n` has `2 * s.card > 2 ^ n`, then `s` and its image
under complementation `a ↦ Finset.univ \ a` cannot be disjoint, yielding `a, b ∈ s`
with `i ∈ a ↔ i ∉ b` for all `i : Fin n`.
-/

namespace OMA.P_mo_286594

private lemma solution_aux : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  let comp : Finset (Fin n) → Finset (Fin n) := fun a => Finset.univ \ a
  have hcomp_inj : Function.Injective comp := by
    intro a b hab
    ext i
    have hi := Finset.ext_iff.mp hab i
    simp [comp] at hi
    tauto
  let t : Finset (Finset (Fin n)) := s.image comp
  have ht_card : t.card = s.card := Finset.card_image_of_injective s hcomp_inj
  have huniv : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
    simp [Fintype.card_finset, Fintype.card_fin]
  have hunion : (s ∪ t).card ≤ 2 ^ n := by
    rw [← huniv]
    exact Finset.card_le_univ (s ∪ t)
  have hinter_pos : 0 < (s ∩ t).card := by
    have hadd := Finset.card_union_add_card_inter s t
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hb
  rcases hb with ⟨hbs, hbt⟩
  rw [Finset.mem_image] at hbt
  rcases hbt with ⟨a, has, rfl⟩
  refine ⟨a, has, comp a, hbs, ?_⟩
  intro i
  simp [comp]

end OMA.P_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := OMA.P_mo_286594.solution_aux
