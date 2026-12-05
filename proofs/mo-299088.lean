import OMAStatements.S_mo_299088
open scoped commutatorElement
open OMA.S_mo_299088
namespace OMAAux_S_mo_299088

theorem main_aux : ∀ (G : Type*) [Group G],
  (∀ H : Subgroup G, (∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = H) → metabelian H)
    ↔ metabelian G  := by
  classical
  intro G _
  constructor
  · intro h a b c d
    let H := Subgroup.closure (({a, b, c, d} : Finset G) : Set G)
    have hm := h H ⟨{a, b, c, d}, Finset.card_le_four, rfl⟩
    have mem : ∀ g ∈ ({a, b, c, d} : Finset G), g ∈ H := fun g hg => Subgroup.subset_closure hg
    have := hm ⟨a, mem a (by simp)⟩ ⟨b, mem b (by simp)⟩ ⟨c, mem c (by simp)⟩ ⟨d, mem d (by simp)⟩
    exact congrArg Subtype.val this
  · intro h H _ a b c d
    exact Subtype.ext (h a b c d)
end OMAAux_S_mo_299088

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by exact @OMAAux_S_mo_299088.main_aux
