import OMAStatements.S_mo_311559

-- Problem: About the existence of a particular kind of "splitting" function on atomless complete Boolean algebras
-- Upstream: formal-conjectures statements/mo-311559.lean:0 (declaration OMA.S_mo_311559.main)
-- Credit: @nijv

namespace OMA.S_mo_311559_Proof

universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

private lemma isChain_compl_image {S : Set B} (hS : IsChain (· ≤ ·) S) :
    IsChain (· ≤ ·) (compl '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hne : a ≠ b := fun h => hab (by rw [h])
  rcases hS ha hb hne with h | h
  · exact Or.inr (compl_le_compl h)
  · exact Or.inl (compl_le_compl h)

private lemma isMaximal_compl_image {C : Set B} (hC : Maximal (IsChain (· ≤ ·)) C) :
    Maximal (IsChain (· ≤ ·)) (compl '' C) := by
  refine ⟨isChain_compl_image hC.prop, fun S hS hsub => ?_⟩
  have hCsub : C ⊆ compl '' S := fun c hc => ⟨cᶜ, hsub ⟨c, hc, rfl⟩, compl_compl c⟩
  have hSsub : compl '' S ⊆ C := hC.le_of_ge (isChain_compl_image hS) hCsub
  exact fun s hs => ⟨sᶜ, hSsub ⟨s, hs, rfl⟩, compl_compl s⟩

private lemma compl_image_compl_image (C : Set B) : compl '' (compl '' C) = C := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    simpa using hc
  · intro hx
    exact ⟨xᶜ, ⟨x, hx, rfl⟩, compl_compl x⟩

private lemma sSup_le_compl_sSup_of_chain {C : Set B} (hC : IsChain (· ≤ ·) C)
    (b : {b : B // b ≠ ⊤}) :
    sSup {c ∈ C | c ≤ b.1} ≤ (sSup {d ∈ compl '' C | d ≤ b.1})ᶜ := by
  refine sSup_le fun c ⟨hcC, hcb⟩ => le_compl_iff_le_compl.mp ?_
  apply sSup_le
  rintro d ⟨⟨c', hc'C, rfl⟩, hc'b⟩
  rcases hC.total hcC hc'C with h | h
  · exact compl_le_compl h
  · exfalso
    have htop : (⊤ : B) ≤ b.1 := by
      calc
        (⊤ : B) = c' ⊔ c'ᶜ := sup_compl_eq_top.symm
        _ ≤ b.1 := sup_le (h.trans hcb) hc'b
    exact b.2 (eq_top_iff.mpr htop)

private lemma sup_eq_compl_of_maximal_chain (h_atomless : ∀ a : B, ¬ IsAtom a)
    {C : Set B} (hC : Maximal (IsChain (· ≤ ·)) C) (b : {b : B // b ≠ ⊤}) :
    (⨆ (b' : {b : B // b ≠ ⊤}) (_ : (b : B) ≤ b'), sSup {c ∈ C | c ≤ b'.1}) =
      (sSup {d ∈ compl '' C | d ≤ b.1})ᶜ := by
  apply le_antisymm
  · refine iSup₂_le fun b' hbb' => ?_
    refine (sSup_le_compl_sSup_of_chain hC.prop b').trans (compl_le_compl ?_)
    exact sSup_le_sSup fun d ⟨hdC, hdb⟩ => ⟨hdC, hdb.trans hbb'⟩
  · let S : Set B := {c ∈ C | ¬ cᶜ ≤ b.1}
    let T : Set B := {c ∈ C | cᶜ ≤ b.1}
    let l : B := sSup S
    let m : B := sInf T
    have hcompl_le_m : (sSup {d ∈ compl '' C | d ≤ b.1})ᶜ ≤ m := by
      refine le_sInf fun t ⟨htC, htb⟩ => compl_le_iff_compl_le.mp ?_
      exact le_sSup ⟨⟨t, htC, rfl⟩, htb⟩
    have hl_le_m : l ≤ m := by
      refine sSup_le fun s ⟨hsC, hsb⟩ => le_sInf fun t ⟨htC, htb⟩ => ?_
      rcases hC.prop.total hsC htC with h | h
      · exact h
      · exact False.elim (hsb ((compl_le_compl h).trans htb))
    have hm_le_l : m ≤ l := by
      rw [← sdiff_eq_bot_iff, sdiff_eq]
      by_contra hne
      have hna := h_atomless (m ⊓ lᶜ)
      rw [IsAtom] at hna
      push Not at hna
      rcases hna hne with ⟨e, he_lt, he_ne⟩
      let x : B := l ⊔ e
      have hx_chain : IsChain (· ≤ ·) (insert x C) := by
        refine hC.prop.insert fun c hc _ => ?_
        by_cases hcb : cᶜ ≤ b.1
        · exact Or.inl (sup_le (hl_le_m.trans (sInf_le ⟨hc, hcb⟩))
            ((he_lt.le.trans inf_le_left).trans (sInf_le ⟨hc, hcb⟩)))
        · exact Or.inr ((le_sSup (s := S) ⟨hc, hcb⟩).trans le_sup_left)
      have hxC : x ∈ C := hC.le_of_ge hx_chain (Set.subset_insert x C) (Set.mem_insert x C)
      by_cases hxb : xᶜ ≤ b.1
      · have hmx : m ≤ x := sInf_le ⟨hxC, hxb⟩
        have hle : m ⊓ lᶜ ≤ e := calc
          m ⊓ lᶜ ≤ (l ⊔ e) ⊓ lᶜ := inf_le_inf_right lᶜ hmx
          _ = (l ⊓ lᶜ) ⊔ (e ⊓ lᶜ) := inf_sup_right l e lᶜ
          _ = e ⊓ lᶜ := by rw [inf_compl_eq_bot, bot_sup_eq]
          _ ≤ e := inf_le_left
        exact not_le_of_gt he_lt hle
      · have hxl : x ≤ l := le_sSup ⟨hxC, hxb⟩
        have hel : e ≤ l := le_sup_right.trans hxl
        have helc : e ≤ lᶜ := he_lt.le.trans inf_le_right
        have hebot : e ≤ ⊥ := by
          rw [← inf_compl_eq_bot (a := l)]
          exact le_inf hel helc
        exact he_ne (le_bot_iff.mp hebot)
    have hl_le_sup : l ≤ ⨆ (b' : {b : B // b ≠ ⊤}) (_ : (b : B) ≤ b'), sSup {c ∈ C | c ≤ b'.1} := by
      refine sSup_le fun c ⟨hcC, hcb⟩ => ?_
      have hb'ne : b.1 ⊔ c ≠ ⊤ := by
        intro htop
        apply hcb
        calc
          cᶜ = cᶜ ⊓ (b.1 ⊔ c) := by rw [htop, inf_top_eq]
          _ = (cᶜ ⊓ b.1) ⊔ (cᶜ ⊓ c) := inf_sup_left cᶜ b.1 c
          _ = cᶜ ⊓ b.1 := by rw [compl_inf_eq_bot, sup_bot_eq]
          _ ≤ b.1 := inf_le_right
      let b' : {b : B // b ≠ ⊤} := ⟨b.1 ⊔ c, hb'ne⟩
      exact le_iSup₂_of_le b' le_sup_left (le_sSup ⟨hcC, le_sup_right⟩)
    exact (hcompl_le_m.trans hm_le_l).trans hl_le_sup

end OMA.S_mo_311559_Proof

open OMA.S_mo_311559 OMA.S_mo_311559_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_311559.main := by
  intro B _ h_atomless
  have hC_ex : ∃ C : Set B, Maximal (IsChain (· ≤ ·)) C := by
    apply zorn_subset {S : Set B | IsChain (· ≤ ·) S}
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    rcases Set.mem_sUnion.mp hx with ⟨s, hs, hxs⟩
    rcases Set.mem_sUnion.mp hy with ⟨t, ht, hyt⟩
    rcases hchain.total hs ht with hst | hts
    · exact hc ht (hst hxs) hyt hxy
    · exact hc hs hxs (hts hyt) hxy
  rcases hC_ex with ⟨C, hC⟩
  refine ⟨fun b => (sSup {c ∈ C | c ≤ b.1}, sSup {d ∈ compl '' C | d ≤ b.1}), ?_, ?_, ?_⟩
  · refine ⟨fun b => ⟨sSup_le fun c hc => hc.2, sSup_le fun d hd => hd.2⟩, fun b => ?_⟩
    exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp (sSup_le_compl_sSup_of_chain hC.prop b))
  · intro b b' hbb'
    exact ⟨sSup_le_sSup fun c ⟨hcC, hcb⟩ => ⟨hcC, hcb.trans hbb'⟩,
      sSup_le_sSup fun d ⟨hdC, hdb⟩ => ⟨hdC, hdb.trans hbb'⟩⟩
  · intro b
    refine ⟨sup_eq_compl_of_maximal_chain h_atomless hC b, ?_⟩
    simpa [compl_image_compl_image] using
      sup_eq_compl_of_maximal_chain h_atomless (isMaximal_compl_image hC) b
