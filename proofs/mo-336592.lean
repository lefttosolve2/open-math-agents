import OMAStatements.S_mo_336592

open Subgroup

namespace OMA.X_mo_336592

private theorem excludes_normalizer {G : Type} [Group G] [IsSimpleGroup G] (A B H : Subgroup G)
    (hAB : ¬ A ≤ B) (hBA : ¬ B ≤ A) (hB : B < ⊤) (hs : A ⊔ B = ⊤) (hlt : H < B)
    (hinterval : ∀ K : Subgroup G, H < K → K < ⊤ → K = A ∨ K = B) :
    ¬ A ≤ normalizer H := by
  intro hA
  have hab : A ≤ normalizer B := by
    intro a ha
    let f := MulAut.conj a
    have hH : H.map f.toMonoidHom = H := mem_normalizer_iff_map_conj_eq.mp (hA ha)
    have hAA : A.map f.toMonoidHom = A := mem_normalizer_iff_map_conj_eq.mp (le_normalizer ha)
    have hHB : H < B.map f.toMonoidHom := by
      rw [← hH]
      exact (map_lt_map_iff_of_injective f.injective).mpr hlt
    have htop : B.map f.toMonoidHom < ⊤ := by
      rw [← map_top_of_surjective f.toMonoidHom f.surjective]
      exact (map_lt_map_iff_of_injective f.injective).mpr hB
    apply mem_normalizer_iff_map_conj_eq.mpr
    rcases hinterval _ hHB htop with hc | hc
    · have he : B.map f.toMonoidHom = A.map f.toMonoidHom := hc.trans hAA.symm
      have hh : B ≤ A :=
        (map_le_map_iff_of_injective f.injective).mp he.le
      exact (hBA hh).elim
    · exact hc
  have hBn : B.Normal := normalizer_eq_top_iff.mp
    (top_unique (hs ▸ sup_le hab (le_normalizer : B ≤ normalizer B)))
  rcases hBn.eq_bot_or_eq_top with he | he
  · exact hBA (he.symm ▸ bot_le)
  · exact hB.ne he

end OMA.X_mo_336592

open OMA.X_mo_336592

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B ha hb hfac hinterval
  let H := A ⊓ B
  have hs : A ⊔ B = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨a,ha',b,hb',rfl⟩ := hfac g
    exact (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) ha') ((show B ≤ A ⊔ B from le_sup_right) hb')
  have hA : A < ⊤ := ha.lt_top
  have hB : B < ⊤ := hb.lt_top
  have hAB : ¬ A ≤ B := fun h => hB.ne ((sup_eq_right.mpr h).symm.trans hs)
  have hBA : ¬ B ≤ A := fun h => hA.ne ((sup_eq_left.mpr h).symm.trans hs)
  have hlA : H < A := lt_of_le_of_ne inf_le_left (fun e => hAB (e ▸ inf_le_right))
  have hlB : H < B := lt_of_le_of_ne inf_le_right (fun e => hBA (e ▸ inf_le_left))
  have hnA := excludes_normalizer A B H hAB hBA hB hs hlB hinterval
  have hnB := excludes_normalizer B A H hBA hAB hA ((sup_comm B A).trans hs) hlA
    (fun K hK htop => (hinterval K hK htop).symm)
  have hnorm : normalizer H = H := by
    by_contra h
    have hlt : H < normalizer H := lt_of_le_of_ne le_normalizer (Ne.symm h)
    rcases lt_or_eq_of_le (le_top : normalizer (H : Set G) ≤ ⊤) with htop | htop
    · rcases hinterval _ hlt htop with hm | hm
      · exact hnA (hm ▸ le_rfl)
      · exact hnB (hm ▸ le_rfl)
    · exact hnA (htop.symm ▸ le_top)
  refine ⟨hnorm, ?_⟩
  intro p hp hP
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨Q,hQ⟩ := hP.exists_le_sylow
  letI : Group.IsNilpotent Q := Q.isPGroup'.isNilpotent
  have hh : normalizer (H.subgroupOf (Q : Subgroup G)) = H.subgroupOf (Q : Subgroup G) := by
    rw [← subgroupOf_normalizer_eq hQ, hnorm]
  have ht := (normalizerCondition_iff_only_full_group_self_normalizing.mp
    (Group.normalizerCondition_of_isNilpotent (G := Q))) _ hh
  exact ⟨Q, ((subgroupOf_eq_top.mp ht).antisymm hQ)⟩
