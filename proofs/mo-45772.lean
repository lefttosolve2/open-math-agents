import OMAStatements.S_mo_45772
import Mathlib

open OMA.S_mo_45772

namespace S4Simple

lemma one_hom {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (hG : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) : Nat.card (G →* H) = 1 := by
  have hs : ∀ f : G →* H, f = 1 := by
    intro f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker with h | h
    · exact absurd ⟨f.range, ⟨MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff f).mp h)⟩⟩ hG
    · exact MonoidHom.ker_eq_top_iff.mp h
  haveI : Unique (G →* H) := ⟨⟨1⟩, hs⟩
  exact Nat.card_unique

end S4Simple

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ h1 h2
  rw [S4Simple.one_hom h2, S4Simple.one_hom h1]
