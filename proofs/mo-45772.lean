import OMAStatements.S_mo_45772
import Mathlib

private theorem card_homs_one {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (h : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) : Nat.card (G →* H) = 1 := by
  have trivialHom (f : G →* H) : f = 1 := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with hb | ht
    · exfalso
      apply h
      refine ⟨f.range, ⟨MulEquiv.ofBijective (f.codRestrict f.range (fun x => ⟨x, rfl⟩)) ⟨?_, ?_⟩⟩⟩
      · intro x y e
        exact (f.ker_eq_bot_iff.mp hb) (congrArg Subtype.val e)
      · rintro ⟨y, x, rfl⟩
        exact ⟨x, rfl⟩
    · exact MonoidHom.ker_eq_top_iff.mp ht
  letI : Subsingleton (G →* H) := ⟨fun f g => (trivialHom f).trans (trivialHom g).symm⟩
  exact Nat.card_unique

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ hGH hHG
  exact (card_homs_one hGH).trans (card_homs_one hHG).symm
