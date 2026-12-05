import OMAStatements.S_mo_451314
import Mathlib

namespace OMA.P_mo_451314

open Set

/-- In a complete Boolean algebra, every subset has countable subfamilies with the same join and
meet if and only if the algebra satisfies the countable chain condition (CCC). -/
theorem solution :
    ∀ (L : Type) [CompleteBooleanAlgebra L],
      (∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) ↔
      ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable := by
  intro L _
  constructor
  · -- (⇒) Countable joins imply CCC.
    intro h A hbot hdisj
    obtain ⟨⟨C, hCA, hC_count, hC_sup⟩, _⟩ := h A
    suffices hAC : A ⊆ C from hC_count.mono hAC
    intro a ha
    by_contra haC
    have hinf_zero : ∀ c ∈ C, a ⊓ c = ⊥ := fun c hc =>
      (hdisj ha (hCA hc) (fun heq => haC (heq ▸ hc))).eq_bot
    have h1 : a = a ⊓ sSup A := (inf_eq_left.mpr (le_sSup ha)).symm
    rw [← hC_sup, inf_sSup_eq] at h1
    have h2 : (⨆ c ∈ C, a ⊓ c) = ⊥ := by
      simp only [iSup_eq_bot]
      intro c hc
      exact hinf_zero c hc
    rw [h2] at h1
    exact hbot (h1 ▸ ha)
  · -- (⇐) CCC implies countable joins (and by duality, countable meets).
    intro hccc
    have hsup_part : ∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      intro S
      let P : Set L := {x : L | x ≠ ⊥ ∧ ∃ s ∈ S, x ≤ s}
      let Chains : Set (Set L) := {A : Set L | A ⊆ P ∧ A.PairwiseDisjoint id}
      have hzorn : ∀ c ⊆ Chains, IsChain (· ⊆ ·) c → ∃ ub ∈ Chains, ∀ A ∈ c, A ⊆ ub := by
        intro c hc hchain
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
        · rintro x ⟨A, hAc, hxA⟩
          exact (hc hAc).1 hxA
        · intro x hx y hy hxy
          rcases hx with ⟨A, hAc, hxA⟩
          rcases hy with ⟨B, hBc, hyB⟩
          rcases hchain.total hAc hBc with hAB | hBA
          · exact (hc hBc).2 (hAB hxA) hyB hxy
          · exact (hc hAc).2 hxA (hBA hyB) hxy
      obtain ⟨A, hAChains, hAmax⟩ := zorn_subset Chains hzorn
      have hA_bot : (⊥ : L) ∉ A := fun hbot => (hAChains.1 hbot).1 rfl
      have hA_count : A.Countable := hccc A hA_bot hAChains.2
      have hex : ∀ a : A, ∃ s ∈ S, (a : L) ≤ s := fun a => (hAChains.1 a.property).2
      choose f hfS hfle using hex
      let C : Set L := range f
      have hCS : C ⊆ S := by rintro _ ⟨a, rfl⟩; exact hfS a
      have hC_count : C.Countable := by
        haveI : Countable A := hA_count.to_subtype
        exact countable_range f
      refine ⟨C, hCS, hC_count, le_antisymm (sSup_le_sSup hCS) ?_⟩
      -- Show `sSup S ≤ sSup C`.
      apply sSup_le
      intro s hs
      by_contra hnot
      -- Consider `x = s ⊓ (sSup C)ᶜ ≠ ⊥`.
      let x : L := s ⊓ (sSup C)ᶜ
      have hx_ne : x ≠ ⊥ := by
        intro hbot
        have hle : s ≤ sSup C := by
          have h1 : s = (s ⊓ sSup C) ⊔ (s ⊓ (sSup C)ᶜ) := by
            rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
          have hbot' : s ⊓ (sSup C)ᶜ = ⊥ := hbot
          rw [hbot', sup_bot_eq] at h1
          exact h1 ▸ inf_le_right
        exact hnot hle
      have hxP : x ∈ P := ⟨hx_ne, s, hs, inf_le_left⟩
      have hx_disj : ∀ a ∈ A, Disjoint x a := by
        intro a ha
        have haC : a ≤ sSup C := le_trans (hfle ⟨a, ha⟩) (le_sSup ⟨⟨a, ha⟩, rfl⟩)
        rw [disjoint_iff]
        have : x ⊓ a ≤ (sSup C)ᶜ ⊓ sSup C := inf_le_inf inf_le_right haC
        rw [compl_inf_eq_bot] at this
        exact le_bot_iff.mp this
      have hx_notA : x ∉ A := by
        intro hxA
        have hself := hx_disj x hxA
        rw [disjoint_self] at hself
        exact hx_ne hself
      have hins : insert x A ∈ Chains := by
        refine ⟨insert_subset hxP hAChains.1, ?_⟩
        intro u hu v hv huv
        rcases mem_insert_iff.mp hu with rfl | huA <;>
        rcases mem_insert_iff.mp hv with rfl | hvA
        · exact absurd rfl huv
        · exact hx_disj v hvA
        · exact (hx_disj u huA).symm
        · exact hAChains.2 huA hvA huv
      have hsub_eq : insert x A ⊆ A := hAmax hins (subset_insert x A)
      exact hx_notA (hsub_eq (mem_insert x A))
    intro S
    refine ⟨hsup_part S, ?_⟩
    -- Deduce `sInf` from `sSup` via complementation `compl`.
    obtain ⟨C, hCS, hC_count, hC_sup⟩ := hsup_part (compl '' S)
    let D : Set L := compl '' C
    have hDS : D ⊆ S := by
      rintro d ⟨c, hcC, rfl⟩
      rcases hCS hcC with ⟨s, hsS, rfl⟩
      simpa using hsS
    have hD_count : D.Countable := hC_count.image compl
    have hD_inf : sInf D = sInf S := by
      have h1 : (sInf D)ᶜ = sSup (compl '' D) := by rw [compl_sInf, sSup_image]
      have h2 : (sInf S)ᶜ = sSup (compl '' S) := by rw [compl_sInf, sSup_image]
      have hCD : compl '' D = C := by
        ext x; simp only [D, mem_image]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc
        · intro hx; exact ⟨xᶜ, ⟨x, hx, rfl⟩, compl_compl x⟩
      rw [hCD, hC_sup, ← h2] at h1
      exact compl_injective h1
    exact ⟨D, hDS, hD_count, hD_inf⟩

end OMA.P_mo_451314

theorem OMA.solution : type_of% @OMA.S_mo_451314.main :=
  OMA.P_mo_451314.solution
