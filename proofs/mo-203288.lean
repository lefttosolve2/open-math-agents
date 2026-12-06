import OMAStatements.S_mo_203288

namespace OMA_mo_203288

open OMA.S_mo_203288
open scoped BigOperators

section GeometricLattice

variable {L : Type} [CompleteLattice L] {r : ℕ}

private lemma isAtom_iff_bot_covBy {a : L} : IsAtom a ↔ ⊥ ⋖ a := by
  constructor
  · intro ha
    refine ⟨bot_lt_iff_ne_bot.mpr ha.1, fun b hb hba => ?_⟩
    exact hb.ne' (ha.2 b hba)
  · intro h
    refine ⟨h.lt.ne', fun b hba => ?_⟩
    by_contra hb
    exact h.2 (bot_lt_iff_ne_bot.mpr hb) hba

private lemma isCoatom_iff_covBy_top {a : L} : IsCoatom a ↔ a ⋖ ⊤ := by
  constructor
  · intro ha
    refine ⟨lt_top_iff_ne_top.mpr ha.1, fun b hab hb => ?_⟩
    exact hb.ne (ha.2 b hab)
  · intro h
    refine ⟨h.lt.ne, fun b hab => ?_⟩
    by_contra hb
    exact h.2 hab (lt_top_iff_ne_top.mpr hb)

private lemma eq_sSup_atoms (hat : IsAtomistic L) (y : L) :
    ∃ s : Set L, y = sSup s ∧ ∀ x ∈ s, IsAtom x := by
  obtain ⟨s, hlub, hs⟩ := hat.isLUB_atoms y
  exact ⟨s, hlub.sSup_eq.symm, hs⟩

private lemma exists_atom_le_of_not_le (hat : IsAtomistic L) {x y : L} (h : ¬ y ≤ x) :
    ∃ p : L, IsAtom p ∧ p ≤ y ∧ ¬ p ≤ x := by
  obtain ⟨s, rfl, hs⟩ := eq_sSup_atoms hat y
  by_contra hall
  push_neg at hall
  exact h (sSup_le fun p hp => hall p (hs p hp) (le_sSup hp))

private lemma exists_maximal_chain_in_subset {S C : Set L}
    (hC : IsChain (· ≤ ·) C) (hCS : C ⊆ S) :
    ∃ M : Set L, IsChain (· ≤ ·) M ∧ M ⊆ S ∧ C ⊆ M ∧
      ∀ M' : Set L, IsChain (· ≤ ·) M' → M' ⊆ S → M ⊆ M' → M' = M := by
  let P : Set (Set L) := {M | IsChain (· ≤ ·) M ∧ M ⊆ S ∧ C ⊆ M}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx y hy hxy
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
      rcases hcc.total hs ht with hst | hts
      · exact (hc ht).1 (hst hxs) hyt hxy
      · exact (hc hs).1 hxs (hts hyt) hxy
    · exact Set.sUnion_subset fun s hs => (hc hs).2.1
    · obtain ⟨s, hs⟩ := hne
      exact (hc hs).2.2.trans (Set.subset_sUnion_of_mem hs)
  obtain ⟨M, hCM, hMmax⟩ := zorn_subset_nonempty P hchain C ⟨hC, hCS, subset_rfl⟩
  refine ⟨M, hMmax.prop.1, hMmax.prop.2.1, hMmax.prop.2.2, fun M' hM' hM'S hMM' => ?_⟩
  exact (hMmax.eq_of_subset ⟨hM', hM'S, hMmax.prop.2.2.trans hMM'⟩ hMM').symm

private lemma exists_maximal_chain_superset {C : Set L} (hC : IsChain (· ≤ ·) C) :
    ∃ M : Set L, IsMaximalChain M ∧ C ⊆ M := by
  obtain ⟨M, hM, _, hCM, hmax⟩ := exists_maximal_chain_in_subset (S := Set.univ) hC (Set.subset_univ _)
  exact ⟨M, ⟨hM, fun M' hM' hMM' => hmax M' hM' (Set.subset_univ _) hMM'⟩, hCM⟩

private lemma chain_finite_of_geom (hL : IsGeometricLatticeOfHeight L r) {C : Set L}
    (hC : IsChain (· ≤ ·) C) : C.Finite ∧ C.ncard ≤ r + 1 := by
  obtain ⟨M, hM, hCM⟩ := exists_maximal_chain_superset hC
  have hMcard : M.encard = ((r + 1 : ℕ) : ENat) := hL.2.2 M hM
  have hMfin : M.Finite := Set.finite_of_encard_eq_coe hMcard
  have hCfin : C.Finite := hMfin.subset hCM
  have hle : C.ncard ≤ M.ncard := Set.ncard_le_ncard hCM hMfin
  have hMnc : M.ncard = r + 1 := by
    rw [← ENat.natCast_inj, hMfin.cast_ncard_eq, hMcard]
  exact ⟨hCfin, hle.trans_eq hMnc⟩

private lemma maximal_chain_Iic_mem (x : L) {C : Set L}
    (hC : IsChain (· ≤ ·) C) (hCI : C ⊆ Set.Iic x)
    (hmax : ∀ C' : Set L, IsChain (· ≤ ·) C' → C' ⊆ Set.Iic x → C ⊆ C' → C' = C) :
    x ∈ C := by
  have hC' : IsChain (· ≤ ·) (insert x C) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inr (hCI hb)
    · exact Or.inl (hCI ha)
    · exact hC ha hb hab
  have hsub : insert x C ⊆ Set.Iic x := Set.insert_subset le_rfl hCI
  have heq := hmax (insert x C) hC' hsub (Set.subset_insert x C)
  rw [← heq]
  exact Set.mem_insert x C

private lemma maximal_chain_Ici_mem (x : L) {D : Set L}
    (hD : IsChain (· ≤ ·) D) (hDI : D ⊆ Set.Ici x)
    (hmax : ∀ D' : Set L, IsChain (· ≤ ·) D' → D' ⊆ Set.Ici x → D ⊆ D' → D' = D) :
    x ∈ D := by
  have hD' : IsChain (· ≤ ·) (insert x D) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inl (hDI hb)
    · exact Or.inr (hDI ha)
    · exact hD ha hb hab
  have hsub : insert x D ⊆ Set.Ici x := Set.insert_subset le_rfl hDI
  have heq := hmax (insert x D) hD' hsub (Set.subset_insert x D)
  rw [← heq]
  exact Set.mem_insert x D

private lemma maximal_chain_union (x : L) {C D : Set L}
    (hC : IsChain (· ≤ ·) C) (hCI : C ⊆ Set.Iic x)
    (hCmax : ∀ C', IsChain (· ≤ ·) C' → C' ⊆ Set.Iic x → C ⊆ C' → C' = C)
    (hD : IsChain (· ≤ ·) D) (hDI : D ⊆ Set.Ici x)
    (hDmax : ∀ D', IsChain (· ≤ ·) D' → D' ⊆ Set.Ici x → D ⊆ D' → D' = D) :
    IsMaximalChain (C ∪ D) ∧ C ∩ D = {x} := by
  have hxC : x ∈ C := maximal_chain_Iic_mem x hC hCI hCmax
  have hxD : x ∈ D := maximal_chain_Ici_mem x hD hDI hDmax
  have hinter : C ∩ D = {x} := by
    ext y
    constructor
    · rintro ⟨hyC, hyD⟩
      exact le_antisymm (hCI hyC) (hDI hyD)
    · rintro rfl
      exact ⟨hxC, hxD⟩
  refine ⟨⟨?_, ?_⟩, hinter⟩
  · intro a ha b hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hC ha hb hab
    · exact Or.inl ((hCI ha).trans (hDI hb))
    · exact Or.inr ((hCI hb).trans (hDI ha))
    · exact hD ha hb hab
  · intro M hM hsub
    refine Set.Subset.antisymm (fun z hz => ?_) hsub
    rcases hM.total hz (hsub (Or.inl hxC)) with hzx | hxz
    · left
      have hC' : IsChain (· ≤ ·) (insert z C) :=
        hM.mono (Set.insert_subset hz (Set.subset_union_left.trans hsub))
      have heq := hCmax (insert z C) hC' (Set.insert_subset hzx hCI) (Set.subset_insert z C)
      rw [← heq]
      exact Set.mem_insert z C
    · right
      have hD' : IsChain (· ≤ ·) (insert z D) :=
        hM.mono (Set.insert_subset hz (Set.subset_union_right.trans hsub))
      have heq := hDmax (insert z D) hD' (Set.insert_subset hxz hDI) (Set.subset_insert z D)
      rw [← heq]
      exact Set.mem_insert z D

private lemma maximal_chain_Iic_Ici_card (hL : IsGeometricLatticeOfHeight L r) (x : L)
    {C D : Set L}
    (hC : IsChain (· ≤ ·) C) (hCI : C ⊆ Set.Iic x)
    (hCmax : ∀ C', IsChain (· ≤ ·) C' → C' ⊆ Set.Iic x → C ⊆ C' → C' = C)
    (hD : IsChain (· ≤ ·) D) (hDI : D ⊆ Set.Ici x)
    (hDmax : ∀ D', IsChain (· ≤ ·) D' → D' ⊆ Set.Ici x → D ⊆ D' → D' = D) :
    C.ncard + D.ncard = r + 2 := by
  obtain ⟨hUmax, hinter⟩ := maximal_chain_union x hC hCI hCmax hD hDI hDmax
  have hCfin := (chain_finite_of_geom hL hC).1
  have hDfin := (chain_finite_of_geom hL hD).1
  have hUcard : (C ∪ D).ncard = r + 1 := by
    have h := hL.2.2 (C ∪ D) hUmax
    have hUfin := hCfin.union hDfin
    rw [← ENat.natCast_inj, hUfin.cast_ncard_eq, h]
  have hadd := Set.ncard_union_add_ncard_inter C D hCfin hDfin
  rw [hUcard, hinter, Set.ncard_singleton] at hadd
  omega

private noncomputable def rk (x : L) : ℕ :=
  (Classical.choose (exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl))).ncard - 1

private lemma rk_eq_ncard_sub_one (hL : IsGeometricLatticeOfHeight L r) (x : L)
    {C : Set L} (hC : IsChain (· ≤ ·) C) (hCI : C ⊆ Set.Iic x)
    (hCmax : ∀ C', IsChain (· ≤ ·) C' → C' ⊆ Set.Iic x → C ⊆ C' → C' = C) :
    rk x + 1 = C.ncard := by
  obtain ⟨D, hD, hDI, _, hDmax⟩ := exists_maximal_chain_in_subset (S := Set.Ici x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
  set C0 := Classical.choose (exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl))
  have hC0spec := Classical.choose_spec (exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl))
  have h1 : C0.ncard + D.ncard = r + 2 :=
    maximal_chain_Iic_Ici_card hL x hC0spec.1 hC0spec.2.1 hC0spec.2.2.2 hD hDI hDmax
  have h2 := maximal_chain_Iic_Ici_card hL x hC hCI hCmax hD hDI hDmax
  have hC0pos : 1 ≤ C0.ncard := by
    have hfin := (chain_finite_of_geom hL hC0spec.1).1
    exact Set.ncard_pos hfin |>.mpr ⟨x, hC0spec.2.2.1 (Set.mem_singleton x)⟩
  have hrk_eq : rk x = C0.ncard - 1 := rfl
  omega

private lemma rk_add_Ici_card (hL : IsGeometricLatticeOfHeight L r) (x : L)
    {D : Set L} (hD : IsChain (· ≤ ·) D) (hDI : D ⊆ Set.Ici x)
    (hDmax : ∀ D', IsChain (· ≤ ·) D' → D' ⊆ Set.Ici x → D ⊆ D' → D' = D) :
    rk x + D.ncard = r + 1 := by
  obtain ⟨C, hC, hCI, _, hCmax⟩ := exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
  have h1 := maximal_chain_Iic_Ici_card hL x hC hCI hCmax hD hDI hDmax
  have h2 := rk_eq_ncard_sub_one hL x hC hCI hCmax
  omega

private lemma rk_le_height (hL : IsGeometricLatticeOfHeight L r) (x : L) : rk x ≤ r := by
  obtain ⟨D, hD, hDI, hsub, hDmax⟩ := exists_maximal_chain_in_subset (S := Set.Ici x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
  have h1 := rk_add_Ici_card hL x hD hDI hDmax
  have hpos : 1 ≤ D.ncard :=
    (Set.ncard_pos (chain_finite_of_geom hL hD).1).mpr ⟨x, hsub (Set.mem_singleton x)⟩
  omega

private lemma rk_bot (hL : IsGeometricLatticeOfHeight L r) : rk (⊥ : L) = 0 := by
  have hmax : ∀ C' : Set L, IsChain (· ≤ ·) C' → C' ⊆ Set.Iic (⊥ : L) → ({⊥} : Set L) ⊆ C' →
      C' = {⊥} := by
    intro C' _ hI hsub
    refine Set.Subset.antisymm (fun y hy => ?_) hsub
    exact Set.mem_singleton_iff.mpr (le_bot_iff.mp (hI hy))
  have h := rk_eq_ncard_sub_one hL (⊥ : L) Set.subsingleton_singleton.isChain
    (Set.singleton_subset_iff.mpr le_rfl) hmax
  rw [Set.ncard_singleton] at h
  omega

private lemma rk_top (hL : IsGeometricLatticeOfHeight L r) : rk (⊤ : L) = r := by
  have hmax : ∀ D' : Set L, IsChain (· ≤ ·) D' → D' ⊆ Set.Ici (⊤ : L) → ({⊤} : Set L) ⊆ D' →
      D' = {⊤} := by
    intro D' _ hI hsub
    refine Set.Subset.antisymm (fun y hy => ?_) hsub
    exact Set.mem_singleton_iff.mpr (top_le_iff.mp (hI hy))
  have h := rk_add_Ici_card hL (⊤ : L) Set.subsingleton_singleton.isChain
    (Set.singleton_subset_iff.mpr le_rfl) hmax
  rw [Set.ncard_singleton] at h
  omega

private lemma rk_lt_of_lt (hL : IsGeometricLatticeOfHeight L r) {x y : L} (hxy : x < y) :
    rk x < rk y := by
  obtain ⟨C, hC, hCI, _, hCmax⟩ := exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
    (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
  have hyC : y ∉ C := fun hy => (hCI hy).not_gt hxy
  have hC' : IsChain (· ≤ ·) (insert y C) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inr ((hCI hb).trans hxy.le)
    · exact Or.inl ((hCI ha).trans hxy.le)
    · exact hC ha hb hab
  have hC'sub : insert y C ⊆ Set.Iic y :=
    Set.insert_subset le_rfl (hCI.trans (Set.Iic_subset_Iic.mpr hxy.le))
  obtain ⟨M, hM, hMI, hsub, hMmax⟩ := exists_maximal_chain_in_subset hC' hC'sub
  have hCfin := (chain_finite_of_geom hL hC).1
  have hMfin := (chain_finite_of_geom hL hM).1
  have hle : (insert y C).ncard ≤ M.ncard := Set.ncard_le_ncard hsub hMfin
  rw [Set.ncard_insert_of_notMem hyC hCfin] at hle
  have hrx := rk_eq_ncard_sub_one hL x hC hCI hCmax
  have hry := rk_eq_ncard_sub_one hL y hM hMI hMmax
  omega

private lemma rk_le_of_le (hL : IsGeometricLatticeOfHeight L r) {x y : L} (hxy : x ≤ y) :
    rk x ≤ rk y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (rk_lt_of_lt hL hlt).le

private lemma eq_of_le_of_rk_eq (hL : IsGeometricLatticeOfHeight L r) {x y : L}
    (hxy : x ≤ y) (hrk : rk x = rk y) : x = y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  · exfalso; exact (rk_lt_of_lt hL hlt).ne hrk

private lemma covBy_iff_lt_and_rk_eq (hL : IsGeometricLatticeOfHeight L r) {x y : L} :
    x ⋖ y ↔ x < y ∧ rk y = rk x + 1 := by
  constructor
  · intro hcov
    refine ⟨hcov.lt, ?_⟩
    obtain ⟨C, hC, hCI, _, hCmax⟩ := exists_maximal_chain_in_subset (S := Set.Iic x) (C := {x})
      (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
    obtain ⟨D, hD, hDI, _, hDmax⟩ := exists_maximal_chain_in_subset (S := Set.Ici y) (C := {y})
      (Set.subsingleton_singleton.isChain) (Set.singleton_subset_iff.mpr le_rfl)
    have hxC : x ∈ C := maximal_chain_Iic_mem x hC hCI hCmax
    have hyD : y ∈ D := maximal_chain_Ici_mem y hD hDI hDmax
    have hdisj : Disjoint C D := Set.disjoint_left.mpr fun z hzC hzD =>
      ((hCI hzC).trans_lt hcov.lt).not_ge (hDI hzD)
    have hUmax : IsMaximalChain (C ∪ D) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hC ha hb hab
        · exact Or.inl ((hCI ha).trans (hcov.lt.le.trans (hDI hb)))
        · exact Or.inr ((hCI hb).trans (hcov.lt.le.trans (hDI ha)))
        · exact hD ha hb hab
      · intro M hM hsub
        refine Set.Subset.antisymm (fun z hz => ?_) hsub
        rcases hM.total hz (hsub (Or.inl hxC)) with hzx | hxz
        · left
          have hC' := hM.mono (Set.insert_subset hz (Set.subset_union_left.trans hsub))
          have heq := hCmax (insert z C) hC' (Set.insert_subset hzx hCI) (Set.subset_insert z C)
          rw [← heq]; exact Set.mem_insert z C
        · rcases hM.total hz (hsub (Or.inr hyD)) with hzy | hyz
          · rcases hxz.eq_or_lt with rfl | hxz'
            · exact Or.inl hxC
            · rcases hzy.eq_or_lt with rfl | hzy'
              · exact Or.inr hyD
              · exact (hcov.2 hxz' hzy').elim
          · right
            have hD' := hM.mono (Set.insert_subset hz (Set.subset_union_right.trans hsub))
            have heq := hDmax (insert z D) hD' (Set.insert_subset hyz hDI) (Set.subset_insert z D)
            rw [← heq]; exact Set.mem_insert z D
    have hCfin := (chain_finite_of_geom hL hC).1
    have hDfin := (chain_finite_of_geom hL hD).1
    have hUcard : (C ∪ D).ncard = r + 1 := by
      have h := hL.2.2 (C ∪ D) hUmax
      rw [← ENat.natCast_inj, (hCfin.union hDfin).cast_ncard_eq, h]
    have hadd := Set.ncard_union_eq hdisj hCfin hDfin
    have hrx := rk_eq_ncard_sub_one hL x hC hCI hCmax
    have hry := rk_add_Ici_card hL y hD hDI hDmax
    omega
  · rintro ⟨hlt, hrk⟩
    refine ⟨hlt, fun z hxz hzy => ?_⟩
    have h1 := rk_lt_of_lt hL hxz
    have h2 := rk_lt_of_lt hL hzy
    omega

private lemma isAtom_iff_rk_eq_one (hL : IsGeometricLatticeOfHeight L r) {x : L} :
    IsAtom x ↔ rk x = 1 := by
  rw [isAtom_iff_bot_covBy, covBy_iff_lt_and_rk_eq hL, rk_bot hL]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨bot_lt_iff_ne_bot.mpr ?_, h⟩
    intro hbot
    rw [hbot, rk_bot hL] at h
    omega

private lemma isCoatom_iff_rk_eq_pred (hL : IsGeometricLatticeOfHeight L r) (hr : 1 ≤ r) {x : L} :
    IsCoatom x ↔ rk x = r - 1 := by
  rw [isCoatom_iff_covBy_top, covBy_iff_lt_and_rk_eq hL, rk_top hL]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h
    refine ⟨lt_top_iff_ne_top.mpr ?_, by omega⟩
    intro htop
    rw [htop, rk_top hL] at h
    omega

private lemma rk_sup_atom (hL : IsGeometricLatticeOfHeight L r) {x p : L}
    (hp : IsAtom p) (hpx : ¬ p ≤ x) : rk (x ⊔ p) = rk x + 1 := by
  have hinf : p ⊓ x = ⊥ := by
    have hlt : p ⊓ x < p := lt_of_le_of_ne inf_le_left fun heq => hpx (heq ▸ inf_le_right)
    exact hp.2 (p ⊓ x) hlt
  have hcov1 : (p ⊓ x) ⋖ p := by
    rw [hinf]
    exact isAtom_iff_bot_covBy.mp hp
  have hcov2 : x ⋖ p ⊔ x := hL.2.1 p x hcov1
  rw [sup_comm] at hcov2
  exact ((covBy_iff_lt_and_rk_eq hL).mp hcov2).2

private lemma rk_sup_atom_le (hL : IsGeometricLatticeOfHeight L r) {x p : L} (hp : IsAtom p) :
    rk (x ⊔ p) ≤ rk x + 1 := by
  by_cases hpx : p ≤ x
  · rw [sup_eq_left.mpr hpx]; omega
  · rw [rk_sup_atom hL hp hpx]

private lemma rk_sup_add_rk_inf_le (hL : IsGeometricLatticeOfHeight L r) (x y : L) :
    rk (x ⊔ y) + rk (x ⊓ y) ≤ rk x + rk y := by
  have haux : ∀ (k : ℕ) (z : L), z ≤ y → rk y - rk z = k → rk (x ⊔ y) ≤ rk (x ⊔ z) + k := by
    intro k
    induction k with
    | zero =>
      intro z hzy hk
      have hrz : rk z = rk y := by
        have := rk_le_of_le hL hzy
        omega
      have heq := eq_of_le_of_rk_eq hL hzy hrz
      subst heq
      simp
    | succ k ih =>
      intro z hzy hk
      have hnyz : ¬ y ≤ z := by
        intro hyz
        have := eq_of_le_of_rk_eq hL hzy (le_antisymm (rk_le_of_le hL hzy) (rk_le_of_le hL hyz))
        subst this
        omega
      obtain ⟨p, hp, hpy, hpnz⟩ := exists_atom_le_of_not_le hL.1 hnyz
      have hz'y : z ⊔ p ≤ y := sup_le hzy hpy
      have hrz' : rk (z ⊔ p) = rk z + 1 := rk_sup_atom hL hp hpnz
      have hk' : rk y - rk (z ⊔ p) = k := by omega
      have h1 := ih (z ⊔ p) hz'y hk'
      have h2 : rk (x ⊔ (z ⊔ p)) ≤ rk (x ⊔ z) + 1 := by
        rw [← sup_assoc]
        exact rk_sup_atom_le hL hp
      omega
  have h := haux (rk y - rk (x ⊓ y)) (x ⊓ y) inf_le_right rfl
  rw [sup_inf_self] at h
  have hle : rk (x ⊓ y) ≤ rk y := rk_le_of_le hL inf_le_right
  omega

private lemma exists_covBy_le_not_le (hL : IsGeometricLatticeOfHeight L r)
    {v z w : L} (hzv : z ≤ v) (hwv : w ≤ v) (hzlt : rk z < rk v)
    (hzw : rk (z ⊔ w) = rk z + 1) :
    ∃ h : L, z ≤ h ∧ h ⋖ v ∧ ¬ w ≤ h := by
  have haux : ∀ (k : ℕ) (z : L), z ≤ v → rk z < rk v → rk v - 1 - rk z = k →
      rk (z ⊔ w) = rk z + 1 → ∃ h : L, z ≤ h ∧ h ⋖ v ∧ ¬ w ≤ h := by
    intro k
    induction k with
    | zero =>
      intro z hzv hzlt hk hzw
      refine ⟨z, le_rfl, (covBy_iff_lt_and_rk_eq hL).mpr ⟨lt_of_le_of_ne hzv ?_, by omega⟩, ?_⟩
      · intro heq; rw [heq] at hzlt; exact lt_irrefl _ hzlt
      · intro hwz
        rw [sup_eq_left.mpr hwz] at hzw
        omega
    | succ k ih =>
      intro z hzv hzlt hk hzw
      have hlt_zw : rk (z ⊔ w) < rk v := by omega
      have hnv : ¬ v ≤ z ⊔ w := fun h => (rk_le_of_le hL h).not_gt hlt_zw
      obtain ⟨q, hq, hqv, hnq⟩ := exists_atom_le_of_not_le hL.1 hnv
      have hnqz : ¬ q ≤ z := fun h => hnq (h.trans le_sup_left)
      have hrz' : rk (z ⊔ q) = rk z + 1 := rk_sup_atom hL hq hnqz
      have hrz'w : rk ((z ⊔ q) ⊔ w) = rk (z ⊔ q) + 1 := by
        have heq : (z ⊔ q) ⊔ w = (z ⊔ w) ⊔ q := by rw [sup_right_comm]
        rw [heq, rk_sup_atom hL hq hnq, hzw, hrz']
      obtain ⟨h, hzh, hcov, hnw⟩ := ih (z ⊔ q) (sup_le hzv hqv) (by omega) (by omega) hrz'w
      exact ⟨h, le_sup_left.trans hzh, hcov, hnw⟩
  exact haux (rk v - 1 - rk z) z hzv hzlt rfl hzw

private lemma exists_coatom_le_not_le (hL : IsGeometricLatticeOfHeight L r) (hr : 1 ≤ r)
    {z w : L} (hz : rk z ≤ r - 1) (hzw : rk (z ⊔ w) = rk z + 1) :
    ∃ h : L, IsCoatom h ∧ z ≤ h ∧ ¬ w ≤ h := by
  have hzlt : rk z < rk (⊤ : L) := by rw [rk_top hL]; omega
  obtain ⟨h, hzh, hcov, hnw⟩ := exists_covBy_le_not_le hL le_top le_top hzlt hzw
  exact ⟨h, isCoatom_iff_covBy_top.mpr hcov, hzh, hnw⟩

private lemma finite_of_finite_atoms_le (hL : IsGeometricLatticeOfHeight L r) {x : L}
    (hfin : {p : L | IsAtom p ∧ p ≤ x}.Finite) : (Set.Iic x).Finite := by
  classical
  have hsub : Set.Iic x ⊆ (fun s : Set L => sSup s) '' (Set.powerset {p : L | IsAtom p ∧ p ≤ x}) := by
    intro y hy
    obtain ⟨s, rfl, hs⟩ := eq_sSup_atoms hL.1 y
    refine ⟨s, fun p hp => ⟨hs p hp, (le_sSup hp).trans hy⟩, rfl⟩
  exact (hfin.powerset.image _).subset hsub

private lemma infinite_atoms (hL : IsGeometricLatticeOfHeight L r) [Infinite L] :
    Set.Infinite {p : L | IsAtom p} := by
  intro hfin
  have htop : (Set.Iic (⊤ : L)).Finite :=
    finite_of_finite_atoms_le hL (hfin.subset fun _ h => h.1)
  have huniv : (Set.univ : Set L).Finite := by
    convert htop using 1
    ext x; simp
  exact Set.infinite_univ huniv

open Classical in
/-- Dowling-Wilson injectivity on any finite interval `[u, v]` of height `d ≥ 1`. -/
private lemma interval_radon_injective (hL : IsGeometricLatticeOfHeight L r) :
    ∀ (d : ℕ), 1 ≤ d → ∀ (u v : L), u ≤ v → rk v - rk u = d → (Set.Icc u v).Finite →
      ∀ (A H : Finset L),
        (∀ x, x ∈ A ↔ u ⋖ x ∧ x ≤ v) →
        (∀ h, h ∈ H ↔ u ≤ h ∧ h ⋖ v) →
        ∀ f : L → ℚ, (∀ h ∈ H, ∑ x ∈ A.filter (fun x => ¬ x ≤ h), f x = 0) →
          ∀ x ∈ A, f x = 0 := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro _ u v huv hdiff hfin A H hA hH f hf
    by_cases hd0 : d = 0
    · subst hd0
      have hcov : u ⋖ v := (covBy_iff_lt_and_rk_eq hL).mpr
        ⟨lt_of_le_of_ne huv (fun h => by rw [h] at hdiff; omega), by omega⟩
      have huH : u ∈ H := (hH u).mpr ⟨le_rfl, hcov⟩
      have hvA : v ∈ A := (hA v).mpr ⟨hcov, le_rfl⟩
      have hAeq : A = {v} := by
        ext x
        rw [hA, Finset.mem_singleton]
        constructor
        · rintro ⟨hux, hxv⟩
          have hr1 := ((covBy_iff_lt_and_rk_eq hL).mp hux).2
          exact eq_of_le_of_rk_eq hL hxv (by omega)
        · rintro rfl; exact ⟨hcov, le_rfl⟩
      have hsum := hf u huH
      rw [hAeq, Finset.filter_singleton, if_pos hcov.lt.not_ge, Finset.sum_singleton] at hsum
      intro x hx
      rw [hAeq, Finset.mem_singleton] at hx
      rwa [hx]
    · have hdpos : 1 ≤ d := by omega
      classical
      have hconst : ∀ p ∈ A, f p = ∑ x ∈ A, f x := by
        intro p hp
        have hup : u ⋖ p := ((hA p).mp hp).1
        have hpv : p ≤ v := ((hA p).mp hp).2
        have hrp : rk p = rk u + 1 := ((covBy_iff_lt_and_rk_eq hL).mp hup).2
        have hfin_p : (Set.Icc p v).Finite :=
          hfin.subset (Set.Icc_subset_Icc_left hup.lt.le)
        have hAp_fin : {ℓ : L | p ⋖ ℓ ∧ ℓ ≤ v}.Finite :=
          hfin_p.subset fun ℓ hℓ => ⟨hℓ.1.lt.le, hℓ.2⟩
        have hHp_fin : {h : L | p ≤ h ∧ h ⋖ v}.Finite :=
          hfin_p.subset fun h hh => ⟨hh.1, hh.2.lt.le⟩
        let Ap : Finset L := hAp_fin.toFinset
        let Hp : Finset L := hHp_fin.toFinset
        have hAp : ∀ ℓ, ℓ ∈ Ap ↔ p ⋖ ℓ ∧ ℓ ≤ v := fun ℓ => Set.Finite.mem_toFinset _
        have hHp : ∀ h, h ∈ Hp ↔ p ≤ h ∧ h ⋖ v := fun h => Set.Finite.mem_toFinset _
        let fp : L → ℚ := fun ℓ => ∑ x ∈ (A.erase p).filter (fun x => x ≤ ℓ), f x
        have hjoin_mem : ∀ x ∈ A.erase p, x ⊔ p ∈ Ap := by
          intro x hx
          have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
          have hxA := (hA x).mp (Finset.mem_erase.mp hx).2
          have hinf : x ⊓ p = u := by
            have hu_le : u ≤ x ⊓ p := le_inf hxA.1.lt.le hup.lt.le
            rcases hu_le.eq_or_lt with heq | hlt
            · exact heq.symm
            · exfalso
              have hle1 : x ⊓ p ≤ x := inf_le_left
              rcases hle1.eq_or_lt with h1 | h1
              · have hxp_le : x ≤ p := h1 ▸ inf_le_right
                rcases hxp_le.eq_or_lt with h2 | h2
                · exact hxp h2
                · exact hup.2 hxA.1.lt h2
              · exact hxA.1.2 hlt h1
          have hcov_xp : p ⋖ x ⊔ p := hL.2.1 x p (hinf.symm ▸ hxA.1)
          exact (hAp _).mpr ⟨hcov_xp, sup_le hxA.2 hpv⟩
        have hjoin_eq : ∀ x ∈ A.erase p, ∀ ℓ ∈ Ap, x ≤ ℓ ↔ x ⊔ p = ℓ := by
          intro x hx ℓ hℓ
          have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
          have hxA := (hA x).mp (Finset.mem_erase.mp hx).2
          have hℓp := (hAp ℓ).mp hℓ
          constructor
          · intro hxℓ
            have hle : x ⊔ p ≤ ℓ := sup_le hxℓ hℓp.1.lt.le
            have hr1 : rk (x ⊔ p) = rk p + 1 :=
              ((covBy_iff_lt_and_rk_eq hL).mp ((hAp _).mp (hjoin_mem x hx)).1).2
            have hr2 : rk ℓ = rk p + 1 := ((covBy_iff_lt_and_rk_eq hL).mp hℓp.1).2
            exact eq_of_le_of_rk_eq hL hle (by omega)
          · intro heq; rw [← heq]; exact le_sup_left
        have hfp_zero : ∀ h ∈ Hp, ∑ ℓ ∈ Ap.filter (fun ℓ => ¬ ℓ ≤ h), fp ℓ = 0 := by
          intro h hh
          have hph : p ≤ h := ((hHp h).mp hh).1
          have hhH : h ∈ H := (hH h).mpr ⟨hup.lt.le.trans hph, ((hHp h).mp hh).2⟩
          have hfib : ∑ ℓ ∈ Ap.filter (fun ℓ => ¬ ℓ ≤ h), fp ℓ =
              ∑ x ∈ A.filter (fun x => ¬ x ≤ h), f x := by
            let Sx : Finset L := (A.erase p).filter (fun x => ¬ x ⊔ p ≤ h)
            have h1 : ∑ ℓ ∈ Ap.filter (fun ℓ => ¬ ℓ ≤ h), fp ℓ =
                ∑ ℓ ∈ Ap.filter (fun ℓ => ¬ ℓ ≤ h),
                  ∑ x ∈ Sx.filter (fun x => x ⊔ p = ℓ), f x := by
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext x
              simp only [Sx, Finset.mem_filter]
              constructor
              · rintro ⟨hx, hxℓ⟩
                have heq := (hjoin_eq x hx ℓ (Finset.mem_filter.mp hℓ).1).mp hxℓ
                exact ⟨⟨hx, heq ▸ (Finset.mem_filter.mp hℓ).2⟩, heq⟩
              · rintro ⟨⟨hx, _⟩, heq⟩
                exact ⟨hx, (hjoin_eq x hx ℓ (Finset.mem_filter.mp hℓ).1).mpr heq⟩
            have hmaps_fib : ∀ x ∈ Sx, x ⊔ p ∈ Ap.filter (fun ℓ => ¬ ℓ ≤ h) := by
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hjoin_mem x hx'.1, hx'.2⟩
            rw [h1, Finset.sum_fiberwise_of_maps_to hmaps_fib]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x
            simp only [Sx, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hxA⟩, hnh⟩
              exact ⟨hxA, fun hxh => hnh (sup_le hxh hph)⟩
            · rintro ⟨hxA, hnh⟩
              refine ⟨⟨?_, hxA⟩, fun hle => hnh (le_sup_left.trans hle)⟩
              rintro rfl; exact hnh hph
          rw [hfib]
          exact hf h hhH
        have hfp_all : ∀ ℓ ∈ Ap, fp ℓ = 0 :=
          ih hdpos p v hpv (by omega) hfin_p Ap Hp hAp hHp fp hfp_zero
        have hsum_er : ∑ x ∈ A.erase p, f x = 0 := by
          have h1 : ∑ ℓ ∈ Ap, fp ℓ = ∑ x ∈ A.erase p, f x := by
            have h2 : ∑ ℓ ∈ Ap, fp ℓ =
                ∑ ℓ ∈ Ap, ∑ x ∈ (A.erase p).filter (fun x => x ⊔ p = ℓ), f x := by
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext x
              simp only [Finset.mem_filter]
              exact and_congr_right fun hx => hjoin_eq x hx ℓ hℓ
            rw [h2, Finset.sum_fiberwise_of_maps_to hjoin_mem]
          rw [← h1]
          exact Finset.sum_eq_zero hfp_all
        have hadd := Finset.add_sum_erase A f hp
        linarith
      set c : ℚ := ∑ x ∈ A, f x
      have huv_lt : rk u < rk v := by omega
      have hnv : ¬ v ≤ u := fun h => (rk_le_of_le hL h).not_gt huv_lt
      obtain ⟨q, hq, hqv, hnq⟩ := exists_atom_le_of_not_le hL.1 hnv
      have hruq : rk (u ⊔ q) = rk u + 1 := rk_sup_atom hL hq hnq
      have hup0 : u ⋖ u ⊔ q := (covBy_iff_lt_and_rk_eq hL).mpr
        ⟨lt_of_le_of_ne le_sup_left (fun h => hnq (h.symm ▸ le_sup_right)), hruq⟩
      have huqA : u ⊔ q ∈ A := (hA _).mpr ⟨hup0, sup_le huv hqv⟩
      obtain ⟨h0, huh0, hh0v, hnuq⟩ := exists_covBy_le_not_le hL huv (sup_le huv hqv) huv_lt
        (by rw [sup_eq_right.mpr le_sup_left, hruq])
      have hh0H : h0 ∈ H := (hH h0).mpr ⟨huh0, hh0v⟩
      have hsum0 := hf h0 hh0H
      have hsum_c : ∑ x ∈ A.filter (fun x => ¬ x ≤ h0), f x =
          ((A.filter (fun x => ¬ x ≤ h0)).card : ℚ) * c := by
        rw [Finset.sum_congr rfl (fun x hx => hconst x (Finset.mem_filter.mp hx).1),
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_c] at hsum0
      have hne : (A.filter (fun x => ¬ x ≤ h0)).Nonempty :=
        ⟨u ⊔ q, Finset.mem_filter.mpr ⟨huqA, hnuq⟩⟩
      have hcard_pos : ((A.filter (fun x => ¬ x ≤ h0)).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      have hc0 : c = 0 := (mul_eq_zero.mp hsum0).resolve_left hcard_pos
      intro x hx
      rw [hconst x hx, hc0]

private lemma interval_atoms_le_coatoms (hL : IsGeometricLatticeOfHeight L r)
    {u v : L} (huv : u ≤ v) (hpos : 1 ≤ rk v - rk u) (hfin : (Set.Icc u v).Finite) :
    {x : L | u ⋖ x ∧ x ≤ v}.ncard ≤ {h : L | u ≤ h ∧ h ⋖ v}.ncard := by
  classical
  have hAfin : {x : L | u ⋖ x ∧ x ≤ v}.Finite := hfin.subset fun x hx => ⟨hx.1.lt.le, hx.2⟩
  have hHfin : {h : L | u ≤ h ∧ h ⋖ v}.Finite := hfin.subset fun h hh => ⟨hh.1, hh.2.lt.le⟩
  let A : Finset L := hAfin.toFinset
  let H : Finset L := hHfin.toFinset
  have hA : ∀ x, x ∈ A ↔ u ⋖ x ∧ x ≤ v := fun x => Set.Finite.mem_toFinset _
  have hH : ∀ h, h ∈ H ↔ u ≤ h ∧ h ⋖ v := fun h => Set.Finite.mem_toFinset _
  let T : (↥A → ℚ) →ₗ[ℚ] (↥H → ℚ) :=
    { toFun := fun f h => ∑ x ∈ A.filter (fun x => ¬ x ≤ h.1),
        if hx : x ∈ A then f ⟨x, hx⟩ else 0
      map_add' := fun f g => by
        ext h
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      map_smul' := fun c f => by
        ext h
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have h0 : ∀ h ∈ H, ∑ x ∈ A.filter (fun x => ¬ x ≤ h),
        (if hx : x ∈ A then f ⟨x, hx⟩ else 0) = 0 := by
      intro h hh
      exact congrFun (LinearMap.mem_ker.mp hf) ⟨h, hh⟩
    have hall := interval_radon_injective hL (rk v - rk u) hpos u v huv rfl hfin A H hA hH
      (fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0) h0
    ext ⟨x, hx⟩
    have := hall x hx
    simpa [hx] using this
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_coe] at hrank
  have hAc : A.card = {x : L | u ⋖ x ∧ x ≤ v}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; exact hA x
  have hHc : H.card = {h : L | u ≤ h ∧ h ⋖ v}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext h; exact hH h
  omega

/-- If an atom `b` lies below only finitely many coatoms, then it lies below only finitely many
rank-2 elements (lines). -/
private lemma finite_lines_through (hL : IsGeometricLatticeOfHeight L r) (hr : 3 ≤ r)
    {b : L} (hb : IsAtom b) (hfin : {h : L | IsCoatom h ∧ b ≤ h}.Finite) :
    {ℓ : L | rk ℓ = 2 ∧ b ≤ ℓ}.Finite := by
  classical
  let φ : L → Set L := fun ℓ => {h : L | IsCoatom h ∧ ℓ ≤ h}
  have hinj : Set.InjOn φ {ℓ : L | rk ℓ = 2 ∧ b ≤ ℓ} := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    have hr1 : rk ℓ₁ = 2 := h₁.1
    have hr2 : rk ℓ₂ = 2 := h₂.1
    by_contra hne
    have hinf_le : b ≤ ℓ₁ ⊓ ℓ₂ := le_inf h₁.2 h₂.2
    have hinf_lt : ℓ₁ ⊓ ℓ₂ < ℓ₁ := by
      refine lt_of_le_of_ne inf_le_left fun h => hne ?_
      have hle : ℓ₁ ≤ ℓ₂ := h ▸ inf_le_right
      exact eq_of_le_of_rk_eq hL hle (by omega)
    have hinf_rk : rk (ℓ₁ ⊓ ℓ₂) = 1 := by
      have h1 := rk_le_of_le hL hinf_le
      have h2 := rk_lt_of_lt hL hinf_lt
      have hrb := (isAtom_iff_rk_eq_one hL).mp hb
      omega
    have hsup_le : rk (ℓ₁ ⊔ ℓ₂) ≤ 3 := by
      have hsub := rk_sup_add_rk_inf_le hL ℓ₁ ℓ₂
      omega
    have hsup_gt : 2 < rk (ℓ₁ ⊔ ℓ₂) := by
      have hlt : ℓ₁ < ℓ₁ ⊔ ℓ₂ := lt_of_le_of_ne le_sup_left fun h => hne
        (eq_of_le_of_rk_eq hL (le_sup_right.trans h.symm.le) (by omega)).symm
      have := rk_lt_of_lt hL hlt
      omega
    have hsup_rk : rk (ℓ₁ ⊔ ℓ₂) = rk ℓ₁ + 1 := by omega
    obtain ⟨h, hh, hℓ₁h, hnℓ₂h⟩ := exists_coatom_le_not_le hL (by omega) (by omega) hsup_rk
    have hmem : h ∈ φ ℓ₁ := ⟨hh, hℓ₁h⟩
    rw [heq] at hmem
    exact hnℓ₂h hmem.2
  have hmaps : Set.MapsTo φ {ℓ : L | rk ℓ = 2 ∧ b ≤ ℓ} (Set.powerset {h : L | IsCoatom h ∧ b ≤ h}) := by
    intro ℓ hℓ h hh
    exact ⟨hh.1, hℓ.2.trans hh.2⟩
  exact Set.Finite.of_finite_image (hfin.powerset.subset hmaps.image_subset) hinj

/-- If a rank-2 flat `ℓ` contains infinitely many atoms, then every atom `q ≰ ℓ` lies below
infinitely many coatoms. -/
private lemma infinite_coatoms_of_not_le_inf_line (hL : IsGeometricLatticeOfHeight L r) (hr : 3 ≤ r)
    {ℓ q : L} (hℓ : rk ℓ = 2) (hℓ_inf : Set.Infinite {p : L | IsAtom p ∧ p ≤ ℓ})
    (hq : IsAtom q) (hnq : ¬ q ≤ ℓ) :
    Set.Infinite {h : L | IsCoatom h ∧ q ≤ h} := by
  have hex : ∀ p : L, IsAtom p → p ≤ ℓ → ∃ h : L, IsCoatom h ∧ q ≤ h ∧ h ⊓ ℓ = p := by
    intro p hp hpℓ
    have hq_ne_p : ¬ q ≤ p := fun h => hnq (h.trans hpℓ)
    have hrqp : rk (q ⊔ p) = 2 := by
      rw [sup_comm, rk_sup_atom hL hq hq_ne_p, (isAtom_iff_rk_eq_one hL).mp hp]
    have hqpℓ : (q ⊔ p) ⊔ ℓ = ℓ ⊔ q := by
      rw [sup_assoc, sup_eq_right.mpr hpℓ, sup_comm]
    have hrqpℓ : rk ((q ⊔ p) ⊔ ℓ) = rk (q ⊔ p) + 1 := by
      rw [hqpℓ, rk_sup_atom hL hq hnq, hℓ, hrqp]
    obtain ⟨h, hh, hqph, hnℓh⟩ := exists_coatom_le_not_le hL (by omega) (by omega) hrqpℓ
    refine ⟨h, hh, le_sup_left.trans hqph, ?_⟩
    have hp_le : p ≤ h ⊓ ℓ := le_inf (le_sup_right.trans hqph) hpℓ
    have hlt : h ⊓ ℓ < ℓ := lt_of_le_of_ne inf_le_right fun heq => hnℓh (heq ▸ inf_le_left)
    have hr1 := rk_le_of_le hL hp_le
    have hr2 := rk_lt_of_lt hL hlt
    have hrp := (isAtom_iff_rk_eq_one hL).mp hp
    exact (eq_of_le_of_rk_eq hL hp_le (by omega)).symm
  choose f hf using fun p : {p : L // IsAtom p ∧ p ≤ ℓ} => hex p.1 p.2.1 p.2.2
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    apply Subtype.ext
    rw [← (hf p₁).2.2, ← (hf p₂).2.2, heq]
  haveI : Infinite {p : L // IsAtom p ∧ p ≤ ℓ} := hℓ_inf.to_subtype
  have hrange_inf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
  exact hrange_inf.mono (by rintro h ⟨p, rfl⟩; exact ⟨(hf p).1, (hf p).2.1⟩)

end GeometricLattice

/-- Shifting a bijection along an infinite alternating path produces a non-surjective matching. -/
private lemma no_infinite_alt_path {L : Type} [CompleteLattice L] {a : Atom L}
    {m : AtomWithout L a → Coatom L}
    (hm_inj : Function.Injective m)
    (hm_le : ∀ b : AtomWithout L a, b.1 ≤ (m b).1)
    (hcrit : ∀ n : AtomWithout L a → Coatom L,
      Function.Injective n → (∀ b, b.1 ≤ (n b).1) → Function.Surjective n)
    (seq : ℕ → AtomWithout L a) (hseq_inj : Function.Injective seq)
    (hstep : ∀ k : ℕ, (seq k).1 ≤ (m (seq (k + 1))).1) : False := by
  classical
  let n : AtomWithout L a → Coatom L := fun b =>
    if h : ∃ k, seq k = b then m (seq (Classical.choose h + 1)) else m b
  have hn_seq : ∀ k : ℕ, n (seq k) = m (seq (k + 1)) := by
    intro k
    have hex : ∃ j, seq j = seq k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := hseq_inj (Classical.choose_spec hex)
    simp only [n, dif_pos hex, hch]
  have hn_other : ∀ b : AtomWithout L a, (¬ ∃ k, seq k = b) → n b = m b := by
    intro b hb
    simp only [n, dif_neg hb]
  have hn_inj : Function.Injective n := by
    intro x y hxy
    by_cases hx : ∃ k, seq k = x <;> by_cases hy : ∃ j, seq j = y
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [hn_seq, hn_seq] at hxy
      have := hseq_inj (hm_inj hxy)
      congr 1; omega
    · obtain ⟨k, rfl⟩ := hx
      rw [hn_seq, hn_other y hy] at hxy
      exact (hy ⟨k + 1, hm_inj hxy⟩).elim
    · obtain ⟨j, rfl⟩ := hy
      rw [hn_other x hx, hn_seq] at hxy
      exact (hx ⟨j + 1, (hm_inj hxy).symm⟩).elim
    · rw [hn_other x hx, hn_other y hy] at hxy
      exact hm_inj hxy
  have hn_le : ∀ b : AtomWithout L a, b.1 ≤ (n b).1 := by
    intro b
    by_cases hb : ∃ k, seq k = b
    · obtain ⟨k, rfl⟩ := hb
      rw [hn_seq]
      exact hstep k
    · rw [hn_other b hb]
      exact hm_le b
  obtain ⟨b, hb⟩ := hcrit n hn_inj hn_le (m (seq 0))
  by_cases hbr : ∃ k, seq k = b
  · obtain ⟨k, rfl⟩ := hbr
    rw [hn_seq] at hb
    have := hseq_inj (hm_inj hb)
    omega
  · rw [hn_other b hbr] at hb
    exact hbr ⟨0, (hm_inj hb).symm⟩

end OMA_mo_203288

theorem OMA.solution : type_of% @OMA.S_mo_203288.main := by
  classical
  intro L _ _ _ r hr hL a m hm_inj hm_le hcrit
  open OMA.S_mo_203288 OMA_mo_203288 in
  have hm_surj : Function.Surjective m := hcrit m hm_inj hm_le
  have hA_inf : Set.Infinite {p : L | IsAtom p} := infinite_atoms hL
  have hB_inf : Infinite (AtomWithout L a) := by
    have hdiff : ({p : L | IsAtom p} \ {a.1}).Infinite := hA_inf.diff (Set.finite_singleton a.1)
    let e : ↥({p : L | IsAtom p} \ {a.1}) ≃ AtomWithout L a :=
      { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
        invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.infinite_iff.mp hdiff.to_subtype
  -- Step 1: F := {b : B | b lies below only finitely many coatoms} must be infinite.
  let F : Set (AtomWithout L a) := {b | {h : L | IsCoatom h ∧ b.1 ≤ h}.Finite}
  have hF_inf : F.Infinite := by
    intro hF_fin
    have hI_inf : (Fᶜ : Set (AtomWithout L a)).Infinite := hF_fin.infinite_compl
    have hstep : ∀ b ∈ Fᶜ, ∀ S : Finset (AtomWithout L a),
        ∃ b' ∈ Fᶜ, b' ∉ S ∧ b.1 ≤ (m b').1 := by
      intro b hb S
      have hinf_h : {h : L | IsCoatom h ∧ b.1 ≤ h}.Infinite := hb
      have hinf_pre : {b' : AtomWithout L a | b.1 ≤ (m b').1}.Infinite := by
        let g : {b' : AtomWithout L a | b.1 ≤ (m b').1} → {h : L | IsCoatom h ∧ b.1 ≤ h} :=
          fun x => ⟨(m x.1).1, (m x.1).2, x.2⟩
        have hg_surj : Function.Surjective g := by
          rintro ⟨h, hh, hbh⟩
          obtain ⟨b', hb'⟩ := hm_surj ⟨h, hh⟩
          refine ⟨⟨b', by simpa [hb'] using hbh⟩, ?_⟩
          dsimp only [g]
          apply Subtype.ext
          exact congrArg (fun x : Coatom L => x.1) hb'
        haveI : Infinite {h : L | IsCoatom h ∧ b.1 ≤ h} := hinf_h.to_subtype
        exact Set.infinite_coe_iff.mp (Infinite.of_surjective g hg_surj)
      have hfin_bad : (F ∪ (S : Set (AtomWithout L a))).Finite := hF_fin.union S.finite_toSet
      obtain ⟨b', hb'_le, hb'_not⟩ := (hinf_pre.diff hfin_bad).nonempty
      refine ⟨b', fun h => hb'_not (Or.inl h), fun h => hb'_not (Or.inr h), hb'_le⟩
    obtain ⟨b0, hb0⟩ := hI_inf.nonempty
    let buildStep : {p : AtomWithout L a × Finset (AtomWithout L a) //
        p.1 ∈ Fᶜ ∧ ∀ x ∈ p.2, x ≠ p.1} →
        {p : AtomWithout L a × Finset (AtomWithout L a) //
        p.1 ∈ Fᶜ ∧ ∀ x ∈ p.2, x ≠ p.1} := fun prev =>
      let S := insert prev.1.1 prev.1.2
      let hex := hstep prev.1.1 prev.2.1 S
      ⟨(Classical.choose hex, S), (Classical.choose_spec hex).1,
        fun x hx hxeq => (Classical.choose_spec hex).2.1 (by dsimp only at hxeq; exact hxeq ▸ hx)⟩
    let build : ℕ → {p : AtomWithout L a × Finset (AtomWithout L a) //
        p.1 ∈ Fᶜ ∧ ∀ x ∈ p.2, x ≠ p.1} :=
      Nat.rec ⟨(b0, ∅), hb0, fun _ h => (Finset.notMem_empty _ h).elim⟩ (fun _ prev => buildStep prev)
    let seq : ℕ → AtomWithout L a := fun k => (build k).1.1
    have hmem_prev : ∀ j k, j < k → seq j ∈ (build k).1.2 := by
      intro j k hjk
      induction k with
      | zero => omega
      | succ k ih =>
        change seq j ∈ insert (build k).1.1 (build k).1.2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · exact Finset.mem_insert_of_mem (ih hlt)
        · exact Finset.mem_insert_self _ _
    have hseq_inj : Function.Injective seq := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (build j).2.2 (seq i) (hmem_prev i j hlt) hij
      · exact (build i).2.2 (seq j) (hmem_prev j i hgt) hij.symm
    have hseq_step : ∀ k, (seq k).1 ≤ (m (seq (k + 1))).1 := by
      intro k
      exact (Classical.choose_spec (hstep (build k).1.1 (build k).2.1
        (insert (build k).1.1 (build k).1.2))).2.2
    exact no_infinite_alt_path hm_inj hm_le hcrit seq hseq_inj hseq_step
  -- Step 2: Find an infinite rank-2 flat ℓ containing all of F, with K := A \ ℓ finite.
  obtain ⟨b1, hb1⟩ := hF_inf.nonempty
  have hlines_b1 : {ℓ : L | rk ℓ = 2 ∧ b1.1 ≤ ℓ}.Finite :=
    finite_lines_through hL hr b1.2.1 hb1
  have hF_sub_lines : (F \ {b1}) ⊆ ⋃ ℓ ∈ {ℓ : L | rk ℓ = 2 ∧ b1.1 ≤ ℓ},
      {b : AtomWithout L a | b ∈ F ∧ b.1 ≤ ℓ} := by
    intro b ⟨hbF, hbb1⟩
    have hne : b.1 ≠ b1.1 := fun h => hbb1 (Set.mem_singleton_iff.mpr (Subtype.ext h))
    have hnotle : ¬ b.1 ≤ b1.1 := fun h => by
      rcases (le_iff_eq_or_lt.mp h) with heq | hlt
      · exact hne heq
      · exact b.2.1.1 (b1.2.1.2 b.1 hlt)
    have hrk2 : rk (b1.1 ⊔ b.1) = 2 := by
      rw [rk_sup_atom hL b.2.1 hnotle, (isAtom_iff_rk_eq_one hL).mp b1.2.1]
    exact Set.mem_biUnion ⟨hrk2, le_sup_left⟩ ⟨hbF, le_sup_right⟩
  have hF_diff_inf : (F \ {b1}).Infinite := hF_inf.diff (Set.finite_singleton b1)
  have hex_line : ∃ ℓ ∈ {ℓ : L | rk ℓ = 2 ∧ b1.1 ≤ ℓ},
      {b : AtomWithout L a | b ∈ F ∧ b.1 ≤ ℓ}.Infinite := by
    by_contra hall
    push_neg at hall
    have hfin_U : (⋃ ℓ ∈ {ℓ : L | rk ℓ = 2 ∧ b1.1 ≤ ℓ},
        {b : AtomWithout L a | b ∈ F ∧ b.1 ≤ ℓ}).Finite :=
      hlines_b1.biUnion fun ℓ hℓ => hall ℓ hℓ
    exact hF_diff_inf (hfin_U.subset hF_sub_lines)
  obtain ⟨ℓ, ⟨hℓ_rk, hb1_ℓ⟩, hFℓ_inf⟩ := hex_line
  have hℓ_atoms_inf : {p : L | IsAtom p ∧ p ≤ ℓ}.Infinite := by
    have hinj : Set.InjOn (Subtype.val : AtomWithout L a → L)
        {b : AtomWithout L a | b ∈ F ∧ b.1 ≤ ℓ} :=
      fun _ _ _ _ h => Subtype.ext h
    exact (hFℓ_inf.image hinj).mono (by rintro p ⟨b, ⟨_, hbℓ⟩, rfl⟩; exact ⟨b.2.1, hbℓ⟩)
  have hF_sub_ℓ : ∀ b ∈ F, b.1 ≤ ℓ := by
    intro b hbF
    by_contra hnb
    exact infinite_coatoms_of_not_le_inf_line hL hr hℓ_rk hℓ_atoms_inf b.2.1 hnb hbF
  let K : Set L := {q : L | IsAtom q ∧ ¬ q ≤ ℓ}
  have hK_fin : K.Finite := by
    by_contra hK_inf
    have hK_sub : K ⊆ ⋃ ℓ' ∈ {ℓ' : L | rk ℓ' = 2 ∧ b1.1 ≤ ℓ'},
        {q : L | q ∈ K ∧ q ≤ ℓ'} := by
      intro q ⟨hq, hnq⟩
      have hnqb1 : ¬ q ≤ b1.1 := fun h => hnq (h.trans hb1_ℓ)
      have hrk2 : rk (b1.1 ⊔ q) = 2 := by
        rw [rk_sup_atom hL hq hnqb1, (isAtom_iff_rk_eq_one hL).mp b1.2.1]
      exact Set.mem_biUnion ⟨hrk2, le_sup_left⟩ ⟨⟨hq, hnq⟩, le_sup_right⟩
    have hex_ℓ2 : ∃ ℓ' ∈ {ℓ' : L | rk ℓ' = 2 ∧ b1.1 ≤ ℓ'},
        {q : L | q ∈ K ∧ q ≤ ℓ'}.Infinite := by
      by_contra hall
      push_neg at hall
      have hfin_U : (⋃ ℓ' ∈ {ℓ' : L | rk ℓ' = 2 ∧ b1.1 ≤ ℓ'},
          {q : L | q ∈ K ∧ q ≤ ℓ'}).Finite :=
        hlines_b1.biUnion fun ℓ' hℓ' => hall ℓ' hℓ'
      exact hK_inf (hfin_U.subset hK_sub)
    obtain ⟨ℓ2, ⟨hℓ2_rk, hb1_ℓ2⟩, hKℓ2_inf⟩ := hex_ℓ2
    have hℓ2_ne : ℓ2 ≠ ℓ := by
      rintro rfl
      obtain ⟨q, ⟨_, hnq⟩, hqℓ⟩ := hKℓ2_inf.nonempty
      exact hnq hqℓ
    have hℓ2_atoms_inf : {p : L | IsAtom p ∧ p ≤ ℓ2}.Infinite :=
      hKℓ2_inf.mono (by rintro q ⟨hq, hq2⟩; exact ⟨hq.1, hq2⟩)
    obtain ⟨p, hpF, hpb1⟩ := hF_diff_inf.nonempty
    have hp_ℓ : p.1 ≤ ℓ := hF_sub_ℓ p hpF
    have hnp_ℓ2 : ¬ p.1 ≤ ℓ2 := by
      intro hp2
      have hne : p.1 ≠ b1.1 := fun h => hpb1 (Set.mem_singleton_iff.mpr (Subtype.ext h))
      have hnpb1 : ¬ p.1 ≤ b1.1 := fun h => by
        rcases le_iff_eq_or_lt.mp h with heq | hlt
        · exact hne heq
        · exact p.2.1.1 (b1.2.1.2 p.1 hlt)
      have hr2 : rk (b1.1 ⊔ p.1) = 2 := by
        rw [rk_sup_atom hL p.2.1 hnpb1, (isAtom_iff_rk_eq_one hL).mp b1.2.1]
      have heq1 : b1.1 ⊔ p.1 = ℓ := eq_of_le_of_rk_eq hL (sup_le hb1_ℓ hp_ℓ) (by omega)
      have heq2 : b1.1 ⊔ p.1 = ℓ2 := eq_of_le_of_rk_eq hL (sup_le hb1_ℓ2 hp2) (by omega)
      exact hℓ2_ne (heq2.symm.trans heq1)
    exact infinite_coatoms_of_not_le_inf_line hL hr hℓ2_rk hℓ2_atoms_inf p.2.1 hnp_ℓ2 hpF
  -- Step 3: Set X = sSup K and analyze rk X ∈ {r - 2, r - 1, r}.
  let X : L := sSup K
  have hX_sup_ℓ : X ⊔ ℓ = ⊤ := by
    apply eq_top_iff.mpr
    obtain ⟨s, hs_eq, hs_at⟩ := eq_sSup_atoms hL.1 (⊤ : L)
    rw [hs_eq]
    refine sSup_le fun p hp => ?_
    by_cases hpℓ : p ≤ ℓ
    · exact hpℓ.trans le_sup_right
    · exact (le_sSup ⟨hs_at p hp, hpℓ⟩ : p ≤ X).trans le_sup_left
  have hrkX_ge : r - 2 ≤ rk X := by
    have hsub := rk_sup_add_rk_inf_le hL X ℓ
    rw [hX_sup_ℓ, rk_top hL, hℓ_rk] at hsub
    omega
  by_cases hcase : r - 1 ≤ rk X
  · -- Case 1: rk X ≥ r - 1. Almost every atom p ≤ ℓ lies in at least two coatoms meeting ℓ at p.
    let E : Set L := if rk X = r then ∅ else {p : L | IsAtom p ∧ p ≤ ℓ ∧ p ≤ X}
    have hE_fin : E.Finite := by
      by_cases hXtop : rk X = r
      · simp [E, hXtop]
      · simp only [E, if_neg hXtop]
        refine Set.Subsingleton.finite fun p₁ h₁ p₂ h₂ => ?_
        by_contra hne
        have hnp : ¬ p₂ ≤ p₁ := fun h => by
          rcases le_iff_eq_or_lt.mp h with heq | hlt
          · exact hne heq.symm
          · exact h₂.1.1 (h₁.1.2 p₂ hlt)
        have hr2 : rk (p₁ ⊔ p₂) = 2 := by
          rw [rk_sup_atom hL h₂.1 hnp, (isAtom_iff_rk_eq_one hL).mp h₁.1]
        have hℓeq : p₁ ⊔ p₂ = ℓ := eq_of_le_of_rk_eq hL (sup_le h₁.2.1 h₂.2.1) (by omega)
        have hℓX : ℓ ≤ X := hℓeq ▸ sup_le h₁.2.2 h₂.2.2
        have hXeq : X = ⊤ := by rw [← hX_sup_ℓ, sup_eq_left.mpr hℓX]
        rw [hXeq, rk_top hL] at hXtop
        exact hXtop rfl
    let Pgood : Set L := {p : L | IsAtom p ∧ p ≤ ℓ} \ E
    have hP_inf : Pgood.Infinite := hℓ_atoms_inf.diff hE_fin
    have hex_K : ∀ p : ↥Pgood, ∃ b : AtomWithout L a, b.1 ∈ K ∧ (m b).1 ⊓ ℓ = p.1 := by
      rintro ⟨p, ⟨hp, hpℓ⟩, hpE⟩
      have hrp : rk p = 1 := (isAtom_iff_rk_eq_one hL).mp hp
      have hrpℓ : rk (p ⊔ ℓ) = rk p + 1 := by
        rw [sup_eq_right.mpr hpℓ, hℓ_rk, hrp]
      obtain ⟨h1, hh1, hph1, hnℓh1⟩ := exists_coatom_le_not_le hL (by omega) (by omega) hrpℓ
      have hh1_inf : h1 ⊓ ℓ = p := by
        have hle : p ≤ h1 ⊓ ℓ := le_inf hph1 hpℓ
        have hlt : h1 ⊓ ℓ < ℓ := lt_of_le_of_ne inf_le_right fun h => hnℓh1 (h ▸ inf_le_left)
        have h1' := rk_le_of_le hL hle
        have h2' := rk_lt_of_lt hL hlt
        exact (eq_of_le_of_rk_eq hL hle (by omega)).symm
      have hnXh1 : ¬ X ≤ h1 := by
        intro hXh1
        by_cases hXtop : rk X = r
        · have hXeq : X = ⊤ := eq_of_le_of_rk_eq hL le_top (by rw [rk_top hL, hXtop])
          rw [hXeq] at hXh1
          exact hh1.1 (top_le_iff.mp hXh1)
        · have hrX : rk X = r - 1 := by have := rk_le_height hL X; omega
          have hrh1 : rk h1 = r - 1 := (isCoatom_iff_rk_eq_pred hL (by omega)).mp hh1
          have hXeq : X = h1 := eq_of_le_of_rk_eq hL hXh1 (by omega)
          apply hpE
          simp only [E, if_neg hXtop]
          exact ⟨hp, hpℓ, hXeq ▸ hph1⟩
      have hex_k : ∃ k ∈ K, ¬ k ≤ h1 := by
        by_contra hall
        push_neg at hall
        exact hnXh1 (sSup_le hall)
      obtain ⟨k, ⟨hk, hnkℓ⟩, hnkh1⟩ := hex_k
      have hnkp : ¬ k ≤ p := fun h => hnkℓ (h.trans hpℓ)
      have hrpk : rk (p ⊔ k) = 2 := by rw [rk_sup_atom hL hk hnkp, hrp]
      have hrpkℓ : rk ((p ⊔ k) ⊔ ℓ) = rk (p ⊔ k) + 1 := by
        have heq : (p ⊔ k) ⊔ ℓ = ℓ ⊔ k := by
          rw [sup_right_comm, sup_eq_right.mpr hpℓ]
        rw [heq, rk_sup_atom hL hk hnkℓ, hℓ_rk, hrpk]
      obtain ⟨h2, hh2, hpkh2, hnℓh2⟩ := exists_coatom_le_not_le hL (by omega) (by omega) hrpkℓ
      have hh2_inf : h2 ⊓ ℓ = p := by
        have hle : p ≤ h2 ⊓ ℓ := le_inf (le_sup_left.trans hpkh2) hpℓ
        have hlt : h2 ⊓ ℓ < ℓ := lt_of_le_of_ne inf_le_right fun h => hnℓh2 (h ▸ inf_le_left)
        have h1' := rk_le_of_le hL hle
        have h2' := rk_lt_of_lt hL hlt
        exact (eq_of_le_of_rk_eq hL hle (by omega)).symm
      have hh12 : h1 ≠ h2 := fun heq => hnkh1 (heq ▸ le_sup_right.trans hpkh2)
      obtain ⟨b1, hb1_eq⟩ := hm_surj ⟨h1, hh1⟩
      obtain ⟨b2, hb2_eq⟩ := hm_surj ⟨h2, hh2⟩
      have hb12 : b1 ≠ b2 := fun heq => hh12 (by
        have := congrArg (fun x : AtomWithout L a => (m x).1) heq
        simpa [hb1_eq, hb2_eq] using this)
      by_cases hb1K : b1.1 ∈ K
      · exact ⟨b1, hb1K, by simpa [hb1_eq] using hh1_inf⟩
      · by_cases hb2K : b2.1 ∈ K
        · exact ⟨b2, hb2K, by simpa [hb2_eq] using hh2_inf⟩
        · exfalso
          have hb1ℓ : b1.1 ≤ ℓ := by
            by_contra h; exact hb1K ⟨b1.2.1, h⟩
          have hb2ℓ : b2.1 ≤ ℓ := by
            by_contra h; exact hb2K ⟨b2.2.1, h⟩
          have hb1_le_p : b1.1 ≤ p := by
            rw [← hh1_inf]
            exact le_inf (by simpa [hb1_eq] using hm_le b1) hb1ℓ
          have hb2_le_p : b2.1 ≤ p := by
            rw [← hh2_inf]
            exact le_inf (by simpa [hb2_eq] using hm_le b2) hb2ℓ
          have hb1p : b1.1 = p :=
            eq_of_le_of_rk_eq hL hb1_le_p (by rw [(isAtom_iff_rk_eq_one hL).mp b1.2.1, hrp])
          have hb2p : b2.1 = p :=
            eq_of_le_of_rk_eq hL hb2_le_p (by rw [(isAtom_iff_rk_eq_one hL).mp b2.2.1, hrp])
          exact hb12 (Subtype.ext (hb1p.trans hb2p.symm))
    choose g hg using hex_K
    have hinj : Function.Injective (fun p : ↥Pgood => (g p).1) := by
      intro p₁ p₂ heq
      have hgeq : g p₁ = g p₂ := Subtype.ext heq
      apply Subtype.ext
      rw [← (hg p₁).2, ← (hg p₂).2, hgeq]
    haveI : Infinite ↥Pgood := hP_inf.to_subtype
    have hrange_inf : (Set.range (fun p : ↥Pgood => (g p).1)).Infinite :=
      Set.infinite_range_of_injective hinj
    exact hrange_inf (hK_fin.subset (by rintro _ ⟨p, rfl⟩; exact (hg p).1))
  · -- Case 2: rk X = r - 2.
    have hrkX : rk X = r - 2 := by omega
    have hX_inf_ℓ : X ⊓ ℓ = ⊥ := by
      have hsub := rk_sup_add_rk_inf_le hL X ℓ
      rw [hX_sup_ℓ, rk_top hL, hrkX, hℓ_rk] at hsub
      exact (eq_of_le_of_rk_eq hL bot_le (by rw [rk_bot hL]; omega)).symm
    have hK_eq_atomsX : K = {p : L | IsAtom p ∧ p ≤ X} := by
      ext p
      constructor
      · intro hp; exact ⟨hp.1, le_sSup hp⟩
      · rintro ⟨hp, hpX⟩
        refine ⟨hp, fun hpℓ => hp.1 ?_⟩
        exact le_bot_iff.mp (hX_inf_ℓ ▸ le_inf hpX hpℓ)
    have hIicX_fin : (Set.Iic X).Finite :=
      finite_of_finite_atoms_le hL (hK_eq_atomsX ▸ hK_fin)
    have hIccX_fin : (Set.Icc (⊥ : L) X).Finite := hIicX_fin.subset fun _ h => h.2
    have hdw := interval_atoms_le_coatoms hL (u := ⊥) (v := X) bot_le
      (by rw [rk_bot hL, hrkX]; omega) hIccX_fin
    have hK_eq_cov : K = {x : L | (⊥ : L) ⋖ x ∧ x ≤ X} := by
      rw [hK_eq_atomsX]
      ext x
      simp only [Set.mem_setOf_eq, isAtom_iff_bot_covBy]
    have hcovX_eq : {h : L | (⊥ : L) ≤ h ∧ h ⋖ X} = {y : L | y ⋖ X} := by
      ext y; simp
    rw [← hK_eq_cov, hcovX_eq] at hdw
    -- Classify coatoms into H1 = {h | ℓ ≤ h} and {X ⊔ p | p atom ≤ ℓ}.
    let H1 : Set (Coatom L) := {h : Coatom L | ℓ ≤ h.1}
    have hH1_eq : ∀ h ∈ H1, h.1 = (h.1 ⊓ X) ⊔ ℓ := by
      intro h hh
      refine le_antisymm ?_ (sup_le inf_le_left hh)
      obtain ⟨s, hs_eq, hs_at⟩ := eq_sSup_atoms hL.1 h.1
      conv_lhs => rw [hs_eq]
      refine sSup_le fun q hq => ?_
      have hqh : q ≤ h.1 := hs_eq ▸ le_sSup hq
      by_cases hqℓ : q ≤ ℓ
      · exact hqℓ.trans le_sup_right
      · exact (le_inf hqh (le_sSup ⟨hs_at q hq, hqℓ⟩ : q ≤ X)).trans le_sup_left
    have hH1_fin : H1.Finite := by
      have hinj : Set.InjOn (fun h : Coatom L => h.1 ⊓ X) H1 := by
        intro h₁ hh₁ h₂ hh₂ heq
        dsimp only at heq
        apply Subtype.ext
        rw [hH1_eq h₁ hh₁, hH1_eq h₂ hh₂, heq]
      have hmaps : Set.MapsTo (fun h : Coatom L => h.1 ⊓ X) H1 (Set.Iic X) :=
        fun _ _ => inf_le_right
      exact Set.Finite.of_finite_image (hIicX_fin.subset hmaps.image_subset) hinj
    have hcovX_le_H1 : {y : L | y ⋖ X}.ncard ≤ H1.ncard := by
      have hcoatom_sup : ∀ y : L, y ⋖ X → IsCoatom (y ⊔ ℓ) := by
        intro y hy
        have hry : rk y = r - 3 := by
          have := ((covBy_iff_lt_and_rk_eq hL).mp hy).2
          omega
        have hle1 : rk (y ⊔ ℓ) ≤ r - 1 := by
          have hsub := rk_sup_add_rk_inf_le hL y ℓ
          omega
        have hge1 : r - 1 ≤ rk (y ⊔ ℓ) := by
          have hnXy : ¬ X ≤ y := hy.lt.not_ge
          obtain ⟨k, hk, hkX, hnky⟩ := exists_atom_le_of_not_le hL.1 hnXy
          have hyk : y ⊔ k = X :=
            eq_of_le_of_rk_eq hL (sup_le hy.lt.le hkX) (by rw [rk_sup_atom hL hk hnky]; omega)
          have hsup : (y ⊔ ℓ) ⊔ k = ⊤ := by
            rw [sup_right_comm, hyk, hX_sup_ℓ]
          have hle2 := rk_sup_atom_le hL (x := y ⊔ ℓ) hk
          rw [hsup, rk_top hL] at hle2
          omega
        exact (isCoatom_iff_rk_eq_pred hL (by omega)).mpr (by omega)
      have hinf_back : ∀ y : L, y ⋖ X → (y ⊔ ℓ) ⊓ X = y := by
        intro y hy
        have h1 : y ≤ (y ⊔ ℓ) ⊓ X := le_inf le_sup_left hy.lt.le
        have h2 : (y ⊔ ℓ) ⊓ X ≤ X := inf_le_right
        rcases h1.eq_or_lt with heq | hlt
        · exact heq.symm
        · exfalso
          rcases h2.eq_or_lt with heq | hlt2
          · have hXle : X ≤ y ⊔ ℓ := heq ▸ inf_le_left
            have htop : (⊤ : L) ≤ y ⊔ ℓ := hX_sup_ℓ ▸ sup_le hXle le_sup_right
            exact (hcoatom_sup y hy).1 (top_le_iff.mp htop)
          · exact hy.2 hlt hlt2
      let ψ : L → Coatom L := fun y =>
        if hy : y ⋖ X then ⟨y ⊔ ℓ, hcoatom_sup y hy⟩ else ⟨(m b1).1, (m b1).2⟩
      have hmaps : Set.MapsTo ψ {y : L | y ⋖ X} H1 := by
        intro y hy
        have hy' : y ⋖ X := hy
        change ℓ ≤ (ψ y).1
        simp only [ψ, dif_pos hy']
        exact le_sup_right
      have hinj : Set.InjOn ψ {y : L | y ⋖ X} := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hy₁' : y₁ ⋖ X := hy₁
        have hy₂' : y₂ ⋖ X := hy₂
        have hval : y₁ ⊔ ℓ = y₂ ⊔ ℓ := by
          have := congrArg Subtype.val heq
          simpa only [ψ, dif_pos hy₁', dif_pos hy₂'] using this
        rw [← hinf_back y₁ hy₁', ← hinf_back y₂ hy₂', hval]
      have hcov_fin : {y : L | y ⋖ X}.Finite := hIicX_fin.subset fun y hy => hy.lt.le
      calc {y : L | y ⋖ X}.ncard
          = (ψ '' {y : L | y ⋖ X}).ncard := (Set.InjOn.ncard_image hinj).symm
        _ ≤ H1.ncard := Set.ncard_le_ncard hmaps.image_subset hH1_fin
    have hK_le_H1 : K.ncard ≤ H1.ncard := hdw.trans hcovX_le_H1
    have hXp_coatom : ∀ p : L, IsAtom p → p ≤ ℓ → IsCoatom (X ⊔ p) ∧ (X ⊔ p) ⊓ ℓ = p := by
      intro p hp hpℓ
      have hnpX : ¬ p ≤ X := fun h => hp.1 (le_bot_iff.mp (hX_inf_ℓ ▸ le_inf h hpℓ))
      have hrXp : rk (X ⊔ p) = r - 1 := by rw [rk_sup_atom hL hp hnpX, hrkX]; omega
      have hco : IsCoatom (X ⊔ p) := (isCoatom_iff_rk_eq_pred hL (by omega)).mpr hrXp
      refine ⟨hco, ?_⟩
      have hle : p ≤ (X ⊔ p) ⊓ ℓ := le_inf le_sup_right hpℓ
      have hnℓ : ¬ ℓ ≤ X ⊔ p := fun h => hco.1 (top_le_iff.mp (hX_sup_ℓ ▸ sup_le le_sup_left h))
      have hlt : (X ⊔ p) ⊓ ℓ < ℓ := lt_of_le_of_ne inf_le_right fun h => hnℓ (h ▸ inf_le_left)
      have h1 := rk_le_of_le hL hle
      have h2 := rk_lt_of_lt hL hlt
      have hrp := (isAtom_iff_rk_eq_one hL).mp hp
      exact (eq_of_le_of_rk_eq hL hle (by omega)).symm
    have hnotH1_eq : ∀ h : Coatom L, h ∉ H1 →
        ∃ p : L, IsAtom p ∧ p ≤ ℓ ∧ h.1 = X ⊔ p ∧ h.1 ⊓ ℓ = p := by
      intro h hh
      have hnℓ : ¬ ℓ ≤ h.1 := hh
      have hinf_ne_bot : h.1 ⊓ ℓ ≠ ⊥ := by
        intro hbot
        have hhleX : h.1 ≤ X := by
          obtain ⟨s, hs_eq, hs_at⟩ := eq_sSup_atoms hL.1 h.1
          rw [hs_eq]
          refine sSup_le fun q hq => le_sSup ⟨hs_at q hq, fun hqℓ => (hs_at q hq).1 ?_⟩
          exact le_bot_iff.mp (hbot ▸ le_inf (hs_eq ▸ le_sSup hq) hqℓ)
        have h1 := rk_le_of_le hL hhleX
        have h2 := (isCoatom_iff_rk_eq_pred hL (by omega)).mp h.2
        omega
      have hlt : h.1 ⊓ ℓ < ℓ := lt_of_le_of_ne inf_le_right fun heq => hnℓ (heq ▸ inf_le_left)
      have hgt : ⊥ < h.1 ⊓ ℓ := bot_lt_iff_ne_bot.mpr hinf_ne_bot
      have hr_inf : rk (h.1 ⊓ ℓ) = 1 := by
        have h1 := rk_lt_of_lt hL hgt
        have h2 := rk_lt_of_lt hL hlt
        rw [rk_bot hL] at h1
        omega
      have hp_at : IsAtom (h.1 ⊓ ℓ) := (isAtom_iff_rk_eq_one hL).mpr hr_inf
      have hhle : h.1 ≤ X ⊔ (h.1 ⊓ ℓ) := by
        obtain ⟨s, hs_eq, hs_at⟩ := eq_sSup_atoms hL.1 h.1
        conv_lhs => rw [hs_eq]
        refine sSup_le fun q hq => ?_
        have hqh : q ≤ h.1 := hs_eq ▸ le_sSup hq
        by_cases hqℓ : q ≤ ℓ
        · exact (le_inf hqh hqℓ).trans le_sup_right
        · exact (le_sSup ⟨hs_at q hq, hqℓ⟩ : q ≤ X).trans le_sup_left
      have hr_rhs : rk (X ⊔ (h.1 ⊓ ℓ)) = r - 1 :=
        (isCoatom_iff_rk_eq_pred hL (by omega)).mp (hXp_coatom (h.1 ⊓ ℓ) hp_at inf_le_right).1
      have hr_h : rk h.1 = r - 1 := (isCoatom_iff_rk_eq_pred hL (by omega)).mp h.2
      exact ⟨h.1 ⊓ ℓ, hp_at, inf_le_right, eq_of_le_of_rk_eq hL hhle (by omega), rfl⟩
    -- Finite counting contradiction.
    let BK : Set (AtomWithout L a) := {b | ¬ b.1 ≤ ℓ}
    let S : Set (AtomWithout L a) := {b | b.1 ≤ ℓ ∧ m b ∈ H1}
    have hBK_fin : BK.Finite := by
      have hinj : Set.InjOn (Subtype.val : AtomWithout L a → L) BK := fun _ _ _ _ h => Subtype.ext h
      have hmaps : Set.MapsTo (Subtype.val : AtomWithout L a → L) BK K :=
        fun b hb => ⟨b.2.1, hb⟩
      exact Set.Finite.of_finite_image (hK_fin.subset hmaps.image_subset) hinj
    have hS_fin : S.Finite := by
      have hinj : Set.InjOn m S := hm_inj.injOn
      have hmaps : Set.MapsTo m S H1 := fun _ hb => hb.2
      exact Set.Finite.of_finite_image (hH1_fin.subset hmaps.image_subset) hinj
    have hdisj_BKS : Disjoint BK S := Set.disjoint_left.mpr fun _ hb1 hb2 => hb1 hb2.1
    let HS : Set (Coatom L) := {h : Coatom L | ∃ b ∈ S, h.1 = X ⊔ b.1}
    have hHS_card : HS.ncard = S.ncard ∧ HS.Finite := by
      let φ : AtomWithout L a → Coatom L := fun b =>
        if hb : b.1 ≤ ℓ then ⟨X ⊔ b.1, (hXp_coatom b.1 b.2.1 hb).1⟩ else m b
      have hEq : φ '' S = HS := by
        ext h
        constructor
        · rintro ⟨b, hbS, rfl⟩
          exact ⟨b, hbS, by simp [φ, dif_pos hbS.1]⟩
        · rintro ⟨b, hbS, hheq⟩
          refine ⟨b, hbS, ?_⟩
          apply Subtype.ext
          simp [φ, dif_pos hbS.1, hheq]
      have hinj : Set.InjOn φ S := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hval : X ⊔ b₁.1 = X ⊔ b₂.1 := by
          have := congrArg Subtype.val heq
          simpa [φ, dif_pos hb₁.1, dif_pos hb₂.1] using this
        apply Subtype.ext
        rw [← (hXp_coatom b₁.1 b₁.2.1 hb₁.1).2, ← (hXp_coatom b₂.1 b₂.2.1 hb₂.1).2, hval]
      rw [← hEq]
      exact ⟨Set.ncard_image_of_injOn hinj, hS_fin.image φ⟩
    have hdisj_H1_HS : Disjoint H1 HS := by
      refine Set.disjoint_left.mpr fun h hh1 hhS => ?_
      obtain ⟨b, hbS, hheq⟩ := hhS
      have hco := (hXp_coatom b.1 b.2.1 hbS.1).1
      have htop : (⊤ : L) ≤ X ⊔ b.1 := hX_sup_ℓ ▸ sup_le le_sup_left (hheq ▸ hh1)
      exact hco.1 (top_le_iff.mp htop)
    by_cases haℓ : a.1 ≤ ℓ
    · let ha_co : Coatom L := ⟨X ⊔ a.1, (hXp_coatom a.1 a.2 haℓ).1⟩
      let TH : Set (Coatom L) := H1 ∪ HS ∪ {ha_co}
      have hha_not_H1 : ha_co ∉ H1 := by
        intro hh
        exact ha_co.2.1 (top_le_iff.mp (hX_sup_ℓ ▸ sup_le le_sup_left hh))
      have hha_not_HS : ha_co ∉ HS := by
        rintro ⟨b, hbS, heq⟩
        have hba : b.1 = a.1 :=
          calc b.1 = (X ⊔ b.1) ⊓ ℓ := (hXp_coatom b.1 b.2.1 hbS.1).2.symm
            _ = (X ⊔ a.1) ⊓ ℓ := congrArg (· ⊓ ℓ) heq.symm
            _ = a.1 := (hXp_coatom a.1 a.2 haℓ).2
        exact b.2.2 hba
      have hTH_sub : TH ⊆ m '' (BK ∪ S) := by
        intro h hh
        obtain ⟨b, rfl⟩ := hm_surj h
        refine ⟨b, ?_, rfl⟩
        by_cases hbℓ : b.1 ≤ ℓ
        · right
          by_cases hmH1 : m b ∈ H1
          · exact ⟨hbℓ, hmH1⟩
          · exfalso
            obtain ⟨p, hp, hpℓ, hmeq, hminf⟩ := hnotH1_eq (m b) hmH1
            have hbp : b.1 = p := by
              have hle : b.1 ≤ p := hminf ▸ le_inf (hm_le b) hbℓ
              exact eq_of_le_of_rk_eq hL hle
                (by rw [(isAtom_iff_rk_eq_one hL).mp b.2.1, (isAtom_iff_rk_eq_one hL).mp hp])
            have hmb_eq : (m b).1 = X ⊔ b.1 := hbp ▸ hmeq
            rcases hh with (hh1 | ⟨b', hb'S, hb'eq⟩) | hha
            · exact hmH1 hh1
            · have hbb' : b.1 = b'.1 := by
                rw [← (hXp_coatom b.1 b.2.1 hbℓ).2, ← (hXp_coatom b'.1 b'.2.1 hb'S.1).2,
                  ← hmb_eq, ← hb'eq]
              have hbeq : b = b' := Subtype.ext hbb'
              exact hmH1 (hbeq ▸ hb'S.2)
            · have hba : b.1 = a.1 := by
                have hval : (m b).1 = X ⊔ a.1 := congrArg Subtype.val hha
                calc b.1 = (X ⊔ b.1) ⊓ ℓ := (hXp_coatom b.1 b.2.1 hbℓ).2.symm
                  _ = (m b).1 ⊓ ℓ := congrArg (· ⊓ ℓ) hmb_eq.symm
                  _ = (X ⊔ a.1) ⊓ ℓ := congrArg (· ⊓ ℓ) hval
                  _ = a.1 := (hXp_coatom a.1 a.2 haℓ).2
              exact b.2.2 hba
        · left; exact hbℓ
      have hBK_card : BK.ncard = K.ncard := by
        have hEq : (Subtype.val : AtomWithout L a → L) '' BK = K := by
          ext q
          constructor
          · rintro ⟨b, hb, rfl⟩; exact ⟨b.2.1, hb⟩
          · rintro ⟨hq, hnq⟩
            have hqa : q ≠ a.1 := fun h => hnq (h ▸ haℓ)
            exact ⟨⟨q, hq, hqa⟩, hnq, rfl⟩
        have hinj : Set.InjOn (Subtype.val : AtomWithout L a → L) BK := fun _ _ _ _ h => Subtype.ext h
        rw [← hEq, Set.ncard_image_of_injOn hinj]
      have hTH_card : TH.ncard = H1.ncard + S.ncard + 1 := by
        have hnotU : ha_co ∉ H1 ∪ HS := fun h => h.elim hha_not_H1 hha_not_HS
        have hUfin : (H1 ∪ HS).Finite := hH1_fin.union hHS_card.2
        rw [show TH = insert ha_co (H1 ∪ HS) by ext x; simp [TH, or_comm],
          Set.ncard_insert_of_notMem hnotU hUfin,
          Set.ncard_union_eq hdisj_H1_HS hH1_fin hHS_card.2, hHS_card.1]
      have hle := Set.ncard_le_ncard hTH_sub ((hBK_fin.union hS_fin).image m)
      rw [hTH_card, Set.ncard_image_of_injective _ hm_inj,
        Set.ncard_union_eq hdisj_BKS hBK_fin hS_fin, hBK_card] at hle
      omega
    · let TH : Set (Coatom L) := H1 ∪ HS
      have hTH_sub : TH ⊆ m '' (BK ∪ S) := by
        intro h hh
        obtain ⟨b, rfl⟩ := hm_surj h
        refine ⟨b, ?_, rfl⟩
        by_cases hbℓ : b.1 ≤ ℓ
        · right
          by_cases hmH1 : m b ∈ H1
          · exact ⟨hbℓ, hmH1⟩
          · exfalso
            obtain ⟨p, hp, hpℓ, hmeq, hminf⟩ := hnotH1_eq (m b) hmH1
            have hbp : b.1 = p := by
              have hle : b.1 ≤ p := hminf ▸ le_inf (hm_le b) hbℓ
              exact eq_of_le_of_rk_eq hL hle
                (by rw [(isAtom_iff_rk_eq_one hL).mp b.2.1, (isAtom_iff_rk_eq_one hL).mp hp])
            have hmb_eq : (m b).1 = X ⊔ b.1 := hbp ▸ hmeq
            rcases hh with hh1 | ⟨b', hb'S, hb'eq⟩
            · exact hmH1 hh1
            · have hbb' : b.1 = b'.1 := by
                rw [← (hXp_coatom b.1 b.2.1 hbℓ).2, ← (hXp_coatom b'.1 b'.2.1 hb'S.1).2,
                  ← hmb_eq, ← hb'eq]
              have hbeq : b = b' := Subtype.ext hbb'
              exact hmH1 (hbeq ▸ hb'S.2)
        · left; exact hbℓ
      have hBK_card : BK.ncard + 1 = K.ncard := by
        have haK : a.1 ∈ K := ⟨a.2, haℓ⟩
        have hEq : insert a.1 ((Subtype.val : AtomWithout L a → L) '' BK) = K := by
          ext q
          constructor
          · rintro (rfl | ⟨b, hb, rfl⟩)
            · exact haK
            · exact ⟨b.2.1, hb⟩
          · rintro ⟨hq, hnq⟩
            by_cases hqa : q = a.1
            · left; exact hqa
            · right; exact ⟨⟨q, hq, hqa⟩, hnq, rfl⟩
        have hnotmem : a.1 ∉ (Subtype.val : AtomWithout L a → L) '' BK := by
          rintro ⟨b, _, hba⟩; exact b.2.2 hba
        have hinj : Set.InjOn (Subtype.val : AtomWithout L a → L) BK := fun _ _ _ _ h => Subtype.ext h
        rw [← hEq, Set.ncard_insert_of_notMem hnotmem (hBK_fin.image _),
          Set.ncard_image_of_injOn hinj]
      have hTH_card : TH.ncard = H1.ncard + S.ncard := by
        rw [Set.ncard_union_eq hdisj_H1_HS hH1_fin hHS_card.2, hHS_card.1]
      have hle := Set.ncard_le_ncard hTH_sub ((hBK_fin.union hS_fin).image m)
      rw [hTH_card, Set.ncard_image_of_injective _ hm_inj,
        Set.ncard_union_eq hdisj_BKS hBK_fin hS_fin] at hle
      omega
