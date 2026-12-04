import OMAStatements.S_mo_352463
import Mathlib

private noncomputable def swapMap {G : Type} [Group G] (A B : Subgroup G) [A.Normal] [B.Normal] :
    ((G ⧸ A) ⧸ B.map (QuotientGroup.mk' A)) →* ((G ⧸ B) ⧸ A.map (QuotientGroup.mk' B)) := by
  let f := (QuotientGroup.mk' (A.map (QuotientGroup.mk' B))).comp (QuotientGroup.mk' B)
  let g := QuotientGroup.lift A f (by
    intro x hx
    apply (QuotientGroup.eq_one_iff _).2
    exact ⟨x, hx, rfl⟩)
  apply QuotientGroup.lift _ g
  rintro _ ⟨x, hx, rfl⟩
  change QuotientGroup.mk' (A.map (QuotientGroup.mk' B)) (QuotientGroup.mk' B x) = 1
  rw [show QuotientGroup.mk' B x = 1 from (QuotientGroup.eq_one_iff _).2 hx, map_one]

 theorem OMA.solution : type_of% @OMA.S_mo_352463.main := by
  intro Z _ X Y _ _ _
  refine ⟨MonoidHom.toMulEquiv (swapMap X Y) (swapMap Y X) ?_ ?_⟩ <;> ext z <;> rfl
