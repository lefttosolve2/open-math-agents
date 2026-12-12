import OMAStatements.S_mo_393256

namespace OMA.S_mo_393256

section BasicSimplexLemmas

variable {V : Type}

private theorem sSubset_refl (σ : V → Bool) : sSubset σ σ :=
  fun _ h => h

private theorem sSubset_trans {σ τ ρ : V → Bool} (h1 : sSubset σ τ) (h2 : sSubset τ ρ) :
    sSubset σ ρ :=
  fun v hv => h2 v (h1 v hv)

private theorem sStrict_irrefl {σ : V → Bool} (h : sStrict σ σ) : False := by
  rcases h.2 with ⟨v, ht, hf⟩
  rw [ht] at hf
  cases hf

private theorem sStrict_trans {σ τ ρ : V → Bool} (h1 : sStrict σ τ) (h2 : sStrict τ ρ) :
    sStrict σ ρ := by
  refine ⟨sSubset_trans h1.1 h2.1, ?_⟩
  rcases h1.2 with ⟨v, hvτ, hvσ⟩
  exact ⟨v, h2.1 v hvτ, hvσ⟩

private theorem sSubset_sStrict_trans {σ τ ρ : V → Bool} (h1 : sSubset σ τ) (h2 : sStrict τ ρ) :
    sStrict σ ρ := by
  refine ⟨sSubset_trans h1 h2.1, ?_⟩
  rcases h2.2 with ⟨v, hvρ, hvτ⟩
  refine ⟨v, hvρ, ?_⟩
  cases hσv : σ v with
  | false => rfl
  | true => exact absurd (h1 v hσv) (by rw [hvτ]; intro h; cases h)

private theorem sStrict_sSubset_trans {σ τ ρ : V → Bool} (h1 : sStrict σ τ) (h2 : sSubset τ ρ) :
    sStrict σ ρ := by
  refine ⟨sSubset_trans h1.1 h2, ?_⟩
  rcases h1.2 with ⟨v, hvτ, hvσ⟩
  exact ⟨v, h2 v hvτ, hvσ⟩

private theorem sSubset_eq_of_not_sStrict {σ τ : V → Bool}
    (hsub : sSubset σ τ) (hnot : ¬ sStrict σ τ) : τ = σ := by
  funext v
  cases hτ : τ v with
  | false =>
    cases hσ : σ v with
    | false => rfl
    | true => exact absurd (hsub v hσ) (by rw [hτ]; intro h; cases h)
  | true =>
    cases hσ : σ v with
    | true => rfl
    | false => exact absurd ⟨hsub, v, hτ, hσ⟩ hnot

private theorem sUnion_sDiff {σ τ : V → Bool} (hsub : sSubset σ τ) :
    sUnion σ (sDiff τ σ) = τ := by
  funext v
  unfold sUnion sDiff
  cases hσ : σ v with
  | true => exact (hsub v hσ).symm
  | false => cases τ v <;> rfl

private theorem sDiff_sUnion {σ η : V → Bool} (hdisj : sDisjoint σ η) :
    sDiff (sUnion σ η) σ = η := by
  funext v
  unfold sDiff sUnion
  cases hσ : σ v with
  | true => exact (hdisj v hσ).symm
  | false => cases η v <;> rfl

private theorem sDiff_disjoint (τ σ : V → Bool) : sDisjoint σ (sDiff τ σ) := by
  intro v hσ
  unfold sDiff
  rw [hσ]
  cases τ v <;> rfl

private theorem sDiff_subset (τ σ : V → Bool) : sSubset (sDiff τ σ) τ := by
  intro v hv
  unfold sDiff at hv
  cases hτ : τ v with
  | true => rfl
  | false => rw [hτ] at hv; cases hv

private theorem sDiff_nonempty_of_sStrict {σ τ : V → Bool} (h : sStrict σ τ) :
    sNonempty (sDiff τ σ) := by
  rcases h.2 with ⟨v, hτ, hσ⟩
  exact ⟨v, by unfold sDiff; rw [hτ, hσ]; rfl⟩

private theorem sStrict_sDiff {σ τ₁ τ₂ : V → Bool}
    (hsub : sSubset σ τ₁) (h : sStrict τ₁ τ₂) :
    sStrict (sDiff τ₁ σ) (sDiff τ₂ σ) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    unfold sDiff at hv ⊢
    cases hτ₁ : τ₁ v with
    | false => rw [hτ₁] at hv; cases hv
    | true =>
      rw [hτ₁] at hv
      rw [h.1 v hτ₁]
      exact hv
  · rcases h.2 with ⟨v, hτ₂, hτ₁⟩
    have hσv : σ v = false := by
      cases hσ : σ v with
      | false => rfl
      | true => exact absurd (hsub v hσ) (by rw [hτ₁]; intro e; cases e)
    refine ⟨v, ?_, ?_⟩
    · unfold sDiff; rw [hτ₂, hσv]; rfl
    · unfold sDiff; rw [hτ₁]; rfl

private theorem sStrict_sUnion {σ η₁ η₂ : V → Bool}
    (hdisj₂ : sDisjoint σ η₂) (h : sStrict η₁ η₂) :
    sStrict (sUnion σ η₁) (sUnion σ η₂) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    unfold sUnion at hv ⊢
    cases hσ : σ v with
    | true => rfl
    | false =>
      rw [hσ] at hv
      exact h.1 v hv
  · rcases h.2 with ⟨v, hη₂, hη₁⟩
    have hσv : σ v = false := by
      cases hσ : σ v with
      | false => rfl
      | true => exact absurd (hdisj₂ v hσ) (by rw [hη₂]; intro e; cases e)
    refine ⟨v, ?_, ?_⟩
    · unfold sUnion; rw [hσv, hη₂]; rfl
    · unfold sUnion; rw [hσv, hη₁]; rfl

private theorem sStrict_sUnion_left {σ η : V → Bool}
    (hdisj : sDisjoint σ η) (hne : sNonempty η) :
    sStrict σ (sUnion σ η) := by
  refine ⟨?_, ?_⟩
  · intro v hσ
    unfold sUnion
    rw [hσ]
    rfl
  · rcases hne with ⟨v, hv⟩
    have hσv : σ v = false := by
      cases hσ : σ v with
      | false => rfl
      | true => exact absurd (hdisj v hσ) (by rw [hv]; intro e; cases e)
    exact ⟨v, by unfold sUnion; rw [hσv, hv]; rfl, hσv⟩

end BasicSimplexLemmas

section ChainLemmas

variable {V : Type}

private theorem chainLast_exists {c : List (V → Bool)} (hne : c ≠ []) :
    ∃ σ, chainLast c = some σ ∧ σ ∈ c := by
  induction c with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, rfl, List.Mem.head _⟩
    | cons b bs =>
      rcases ih (by intro h; cases h) with ⟨σ, hlast, hmem⟩
      exact ⟨σ, hlast, List.Mem.tail _ hmem⟩

private theorem chainLast_le_all {c : List (V → Bool)} (hd : IsStrictDesc c)
    {σ : V → Bool} (hlast : chainLast c = some σ) :
    ∀ τ, τ ∈ c → τ = σ ∨ sStrict σ τ := by
  induction c with
  | nil => cases hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      injection hlast with ha
      subst ha
      intro τ hmem
      cases hmem with
      | head => exact Or.inl rfl
      | tail _ hm => cases hm
    | cons b bs =>
      rcases hd with ⟨hba, hd'⟩
      have hrec := ih hd' hlast
      intro τ hmem
      cases hmem with
      | head =>
        rcases hrec b (List.Mem.head _) with rfl | hσb
        · exact Or.inr hba
        · exact Or.inr (sStrict_trans hσb hba)
      | tail _ hm => exact hrec τ hm

private theorem chainLast_append_singleton (c : List (V → Bool)) (σ : V → Bool) :
    chainLast (c ++ [σ]) = some σ := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => exact ih

private theorem isStrictDesc_append_singleton {c : List (V → Bool)} {σ : V → Bool}
    (hd : IsStrictDesc c) (hall : ∀ τ, τ ∈ c → sStrict σ τ) :
    IsStrictDesc (c ++ [σ]) := by
  induction c with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨hall a (List.Mem.head _), trivial⟩
    | cons b bs =>
      exact ⟨hd.1, ih hd.2 (fun τ hτ => hall τ (List.Mem.tail _ hτ))⟩

private theorem isStrictDesc_init_of_append {c : List (V → Bool)} {σ : V → Bool}
    (hd : IsStrictDesc (c ++ [σ])) :
    IsStrictDesc c ∧ ∀ τ, τ ∈ c → sStrict σ τ := by
  induction c with
  | nil =>
    exact ⟨trivial, fun _ h => by cases h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨trivial, fun τ hτ => by
        cases hτ with
        | head => exact hd.1
        | tail _ hm => cases hm⟩
    | cons b bs =>
      rcases ih hd.2 with ⟨hd', hall'⟩
      refine ⟨⟨hd.1, hd'⟩, fun τ hτ => ?_⟩
      cases hτ with
      | head => exact sStrict_trans (hall' b (List.Mem.head _)) hd.1
      | tail _ hm => exact hall' τ hm

private theorem isStrictDesc_head_gt_all {a : V → Bool} {rest : List (V → Bool)}
    (hd : IsStrictDesc (a :: rest)) :
    ∀ τ, τ ∈ rest → sStrict τ a := by
  induction rest generalizing a with
  | nil => intro _ h; cases h
  | cons b bs ih =>
    intro τ hτ
    cases hτ with
    | head => exact hd.1
    | tail _ hm => exact sStrict_trans (ih hd.2 τ hm) hd.1

private theorem list_split_last {c : List (V → Bool)} {σ : V → Bool}
    (hlast : chainLast c = some σ) :
    c = [σ] ∨ ∃ c', c' ≠ [] ∧ c = c' ++ [σ] := by
  induction c with
  | nil => cases hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      injection hlast with ha
      subst ha
      exact Or.inl rfl
    | cons b bs =>
      rcases ih hlast with h1 | ⟨c', hcne, hc⟩
      · exact Or.inr ⟨[a], (by intro h; cases h), (by rw [h1]; rfl)⟩
      · exact Or.inr ⟨a :: c', (by intro h; cases h), (by rw [hc]; rfl)⟩

private theorem isStrictDesc_append_split {c_hi c_lo : List (V → Bool)} {σ : V → Bool}
    (hd : IsStrictDesc (c_hi ++ σ :: c_lo)) :
    IsStrictDesc c_hi ∧ (∀ τ, τ ∈ c_hi → sStrict σ τ) ∧
    IsStrictDesc c_lo ∧ (∀ τ, τ ∈ c_lo → sStrict τ σ) := by
  induction c_hi with
  | nil =>
    have hlo_desc : IsStrictDesc c_lo := by
      cases c_lo with
      | nil => trivial
      | cons b bs => exact hd.2
    exact ⟨trivial, (fun _ h => by cases h), hlo_desc, isStrictDesc_head_gt_all hd⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      rcases ih hd.2 with ⟨_, _, hlo_d, hlo_all⟩
      exact ⟨trivial, (fun τ hτ => by
        cases hτ with
        | head => exact hd.1
        | tail _ hm => cases hm), hlo_d, hlo_all⟩
    | cons b bs =>
      rcases ih hd.2 with ⟨hhi_d, hhi_all, hlo_d, hlo_all⟩
      refine ⟨⟨hd.1, hhi_d⟩, fun τ hτ => ?_, hlo_d, hlo_all⟩
      cases hτ with
      | head => exact sStrict_trans (hhi_all b (List.Mem.head _)) hd.1
      | tail _ hm => exact hhi_all τ hm

private theorem isStrictDesc_append_join {c_hi c_lo : List (V → Bool)}
    (hd_hi : IsStrictDesc c_hi) (hd_lo : IsStrictDesc c_lo)
    (hcross : ∀ a b, a ∈ c_hi → b ∈ c_lo → sStrict b a) :
    IsStrictDesc (c_hi ++ c_lo) := by
  induction c_hi with
  | nil => exact hd_lo
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases c_lo with
      | nil => trivial
      | cons b bs =>
        exact ⟨hcross a b (List.Mem.head _) (List.Mem.head _), hd_lo⟩
    | cons x xs =>
      exact ⟨hd_hi.1, ih hd_hi.2 (fun u b hu hb => hcross u b (List.Mem.tail _ hu) hb)⟩

private theorem isStrictDesc_map {V W : Type} (f : (V → Bool) → (W → Bool))
    (c : List (V → Bool)) (hd : IsStrictDesc c)
    (hf : ∀ a b, a ∈ c → b ∈ c → sStrict b a → sStrict (f b) (f a)) :
    IsStrictDesc (c.map f) := by
  induction c with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      refine ⟨hf a b (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) hd.1, ?_⟩
      exact ih hd.2 (fun u v hu hv huv => hf u v (List.Mem.tail _ hu) (List.Mem.tail _ hv) huv)

end ChainLemmas

section Part1

private theorem part1_dual_blocks (V : Type) (K : SimpComplex V) :
    (∀ σ c, InOpenDual K σ c → InClosedDual K σ c) ∧
    (∀ σ c, InDualBdry K σ c → InClosedDual K σ c) ∧
    (∀ σ c, ¬ (InOpenDual K σ c ∧ InDualBdry K σ c)) ∧
    (∀ σ c, InClosedDual K σ c → ¬ InDualBdry K σ c → InOpenDual K σ c) ∧
    (∀ c, IsSdSimplex K c →
      ∃ σ, K.mem σ ∧ InOpenDual K σ c ∧ ∀ σ', InOpenDual K σ' c → σ' = σ) ∧
    (∀ σ c, InDualBdry K σ c ↔ ∃ τ, K.mem τ ∧ sStrict σ τ ∧ InClosedDual K τ c) ∧
    (∀ (eqb : V → V → Bool), (∀ x y, eqb x y = true ↔ x = y) →
      ∀ σ c, IsSdSimplex K c →
        (InClosedDual K σ c ↔ ∀ v, σ v = true → InClosedDual K (eqb v) c)) ∧
    (∀ σ, K.mem σ →
      (∀ c, InDualBdry K σ c → InOpenDual K σ (c ++ [σ])) ∧
      (∀ c, InOpenDual K σ c → c = [σ] ∨ ∃ c', InDualBdry K σ c' ∧ c = c' ++ [σ])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- OpenDual ⊆ ClosedDual
    intro σ c ⟨hsd, hlast⟩
    refine ⟨hsd, fun τ hτ => ?_⟩
    rcases chainLast_le_all hsd.2.2 hlast τ hτ with rfl | hst
    · exact sSubset_refl _
    · exact hst.1
  · -- DualBdry ⊆ ClosedDual
    intro σ c ⟨hsd, hall⟩
    exact ⟨hsd, fun τ hτ => (hall τ hτ).1⟩
  · -- Disjointness of OpenDual and DualBdry
    intro σ c ⟨⟨hsd, hlast⟩, ⟨_, hall⟩⟩
    rcases chainLast_exists hsd.1 with ⟨σ', hlast', hmem'⟩
    rw [hlast] at hlast'
    injection hlast' with heq
    subst heq
    exact sStrict_irrefl (hall σ hmem')
  · -- ClosedDual ∧ ¬ DualBdry → OpenDual
    intro σ c ⟨hsd, hall⟩ hnot
    rcases chainLast_exists hsd.1 with ⟨τ, hlast, hmem⟩
    have hnot_st : ¬ sStrict σ τ := by
      intro hst
      apply hnot
      refine ⟨hsd, fun ρ hρ => ?_⟩
      rcases chainLast_le_all hsd.2.2 hlast ρ hρ with rfl | hτρ
      · exact hst
      · exact sStrict_trans hst hτρ
    have heq : τ = σ := sSubset_eq_of_not_sStrict (hall τ hmem) hnot_st
    subst heq
    exact ⟨hsd, hlast⟩
  · -- Open dual blocks partition sd K
    intro c hsd
    rcases chainLast_exists hsd.1 with ⟨σ, hlast, hmem⟩
    refine ⟨σ, hsd.2.1 σ hmem, ⟨hsd, hlast⟩, ?_⟩
    intro σ' ⟨_, hlast'⟩
    rw [hlast] at hlast'
    injection hlast' with heq
    exact heq.symm
  · -- DualBdry σ c ↔ ∃ τ ≻ σ, ClosedDual τ c
    intro σ c
    constructor
    · intro ⟨hsd, hall⟩
      rcases chainLast_exists hsd.1 with ⟨τ, hlast, hmem⟩
      refine ⟨τ, hsd.2.1 τ hmem, hall τ hmem, ⟨hsd, fun ρ hρ => ?_⟩⟩
      rcases chainLast_le_all hsd.2.2 hlast ρ hρ with rfl | hτρ
      · exact sSubset_refl _
      · exact hτρ.1
    · rintro ⟨τ, _, hστ, ⟨hsd, hall⟩⟩
      exact ⟨hsd, fun ρ hρ => sStrict_sSubset_trans hστ (hall ρ hρ)⟩
  · -- Vertex-intersection characterization
    intro eqb heqb σ c hsd
    constructor
    · intro ⟨_, hall⟩ v hv
      refine ⟨hsd, fun τ hτ u hu => ?_⟩
      have huv : v = u := (heqb v u).mp hu
      subst huv
      exact hall τ hτ v hv
    · intro hinter
      refine ⟨hsd, fun τ hτ v hv => ?_⟩
      exact (hinter v hv).2 τ hτ v ((heqb v v).mpr rfl)
  · -- Cone structure D̄(σ) = Ḋ(σ) * σ̂
    intro σ hσ
    constructor
    · intro c ⟨hsd, hall⟩
      refine ⟨⟨?_, ?_, isStrictDesc_append_singleton hsd.2.2 hall⟩, chainLast_append_singleton c σ⟩
      · intro hnil
        cases c with
        | nil => cases hnil
        | cons _ _ => cases hnil
      · intro τ hτ
        rcases List.mem_append.mp hτ with h1 | h2
        · exact hsd.2.1 τ h1
        · cases h2 with
          | head => exact hσ
          | tail _ hm => cases hm
    · intro c ⟨hsd, hlast⟩
      rcases list_split_last hlast with rfl | ⟨c', hcne, rfl⟩
      · exact Or.inl rfl
      · rcases isStrictDesc_init_of_append hsd.2.2 with ⟨hd', hall'⟩
        refine Or.inr ⟨c', ⟨⟨hcne, ?_, hd'⟩, hall'⟩, rfl⟩
        intro τ hτ
        exact hsd.2.1 τ (List.mem_append.mpr (Or.inl hτ))

end Part1

section Part2

private theorem part2_link_iso (V : Type) (K : SimpComplex V) (σ : V → Bool) (hσ : K.mem σ) :
    (∀ c, InDualBdry K σ c → IsSdSimplex (linkComplex K σ) (dualToLink σ c)) ∧
    (∀ c, IsSdSimplex (linkComplex K σ) c → InDualBdry K σ (linkToDual σ c)) ∧
    (∀ c, InDualBdry K σ c → linkToDual σ (dualToLink σ c) = c) ∧
    (∀ c, IsSdSimplex (linkComplex K σ) c → dualToLink σ (linkToDual σ c) = c) ∧
    (∀ c,
      (IsSdSimplex K c ∧ (∀ τ, τ ∈ c → τ ≠ σ) ∧
        ∃ c_hi c_lo, c = c_hi ++ c_lo ∧ IsSdSimplex K (c_hi ++ σ :: c_lo)) ↔
      (∃ c_hi c_lo, c = c_hi ++ c_lo ∧ (c_hi ≠ [] ∨ c_lo ≠ []) ∧
        (c_hi = [] ∨ InDualBdry K σ c_hi) ∧
        (c_lo = [] ∨ InSdBdry K σ c_lo))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- dualToLink maps Ḋ(σ) to sd(Lk(σ, K))
    intro c ⟨hsd, hall⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      cases c with
      | nil => exact hsd.1 rfl
      | cons _ _ => cases hnil
    · intro η hη
      rcases List.mem_map.mp hη with ⟨τ, hτc, rfl⟩
      have hστ := hall τ hτc
      have hKτ := hsd.2.1 τ hτc
      refine ⟨K.down_closed hKτ (sDiff_nonempty_of_sStrict hστ) (sDiff_subset τ σ),
              sDiff_disjoint τ σ, ?_⟩
      rw [sUnion_sDiff hστ.1]
      exact hKτ
    · exact isStrictDesc_map (fun τ => sDiff τ σ) c hsd.2.2
        (fun a b _ hb hba => sStrict_sDiff (hall b hb).1 hba)
  · -- linkToDual maps sd(Lk(σ, K)) to Ḋ(σ)
    intro c hsd
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro hnil
      cases c with
      | nil => exact hsd.1 rfl
      | cons _ _ => cases hnil
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨η, hηc, rfl⟩
      exact (hsd.2.1 η hηc).2.2
    · exact isStrictDesc_map (fun η => sUnion σ η) c hsd.2.2
        (fun a b ha _ hba => sStrict_sUnion (hsd.2.1 a ha).2.1 hba)
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨η, hηc, rfl⟩
      have hlk := hsd.2.1 η hηc
      exact sStrict_sUnion_left hlk.2.1 (K.nonempty η hlk.1)
  · -- linkToDual ∘ dualToLink = id on Ḋ(σ)
    intro c ⟨_, hall⟩
    unfold linkToDual dualToLink
    rw [List.map_map]
    have hmap : ∀ (l : List (V → Bool)), (∀ τ, τ ∈ l → sSubset σ τ) →
        l.map ((fun η => sUnion σ η) ∘ (fun τ => sDiff τ σ)) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.map_cons, Function.comp_apply, sUnion_sDiff (hl a (List.Mem.head _)),
            ih (fun τ hτ => hl τ (List.Mem.tail _ hτ))]
    exact hmap c (fun τ hτ => (hall τ hτ).1)
  · -- dualToLink ∘ linkToDual = id on sd(Lk(σ, K))
    intro c hsd
    unfold dualToLink linkToDual
    rw [List.map_map]
    have hmap : ∀ (l : List (V → Bool)), (∀ η, η ∈ l → sDisjoint σ η) →
        l.map ((fun τ => sDiff τ σ) ∘ (fun η => sUnion σ η)) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.map_cons, Function.comp_apply, sDiff_sUnion (hl a (List.Mem.head _)),
            ih (fun η hη => hl η (List.Mem.tail _ hη))]
    exact hmap c (fun η hη => (hsd.2.1 η hη).2.1)
  · -- Join decomposition Lk(σ̂, sd K) = Ḋ(σ) * sd(∂σ)
    intro c
    constructor
    · rintro ⟨hsd, _, c_hi, c_lo, rfl, hsd_ins⟩
      rcases isStrictDesc_append_split hsd_ins.2.2 with ⟨hhi_d, hhi_gt, hlo_d, hlo_lt⟩
      refine ⟨c_hi, c_lo, rfl, ?_, ?_, ?_⟩
      · cases c_hi with
        | nil =>
          cases c_lo with
          | nil => exact absurd rfl hsd.1
          | cons _ _ => exact Or.inr (by intro h; cases h)
        | cons _ _ => exact Or.inl (by intro h; cases h)
      · cases c_hi with
        | nil => exact Or.inl rfl
        | cons a as =>
          refine Or.inr ⟨⟨(by intro h; cases h), ?_, hhi_d⟩, hhi_gt⟩
          intro τ hτ
          exact hsd.2.1 τ (List.mem_append.mpr (Or.inl hτ))
      · cases c_lo with
        | nil => exact Or.inl rfl
        | cons b bs =>
          refine Or.inr ⟨⟨(by intro h; cases h), ?_, hlo_d⟩, hlo_lt⟩
          intro τ hτ
          exact hsd.2.1 τ (List.mem_append.mpr (Or.inr hτ))
    · rintro ⟨c_hi, c_lo, rfl, hne_either, hhi, hlo⟩
      have hhi_desc : IsStrictDesc c_hi := by
        rcases hhi with rfl | h
        · trivial
        · exact h.1.2.2
      have hlo_desc : IsStrictDesc c_lo := by
        rcases hlo with rfl | h
        · trivial
        · exact h.1.2.2
      have hhi_gt : ∀ τ, τ ∈ c_hi → sStrict σ τ := by
        rcases hhi with rfl | h
        · intro _ hm; cases hm
        · exact h.2
      have hlo_lt : ∀ τ, τ ∈ c_lo → sStrict τ σ := by
        rcases hlo with rfl | h
        · intro _ hm; cases hm
        · exact h.2
      have hhi_mem : ∀ τ, τ ∈ c_hi → K.mem τ := by
        rcases hhi with rfl | h
        · intro _ hm; cases hm
        · exact h.1.2.1
      have hlo_mem : ∀ τ, τ ∈ c_lo → K.mem τ := by
        rcases hlo with rfl | h
        · intro _ hm; cases hm
        · exact h.1.2.1
      have hne_app : c_hi ++ c_lo ≠ [] := by
        intro hnil
        rcases hne_either with h1 | h2
        · cases c_hi with
          | nil => exact h1 rfl
          | cons _ _ => cases hnil
        · cases c_hi with
          | nil => exact h2 hnil
          | cons _ _ => cases hnil
      have hsd_app : IsSdSimplex K (c_hi ++ c_lo) := by
        refine ⟨hne_app, ?_, isStrictDesc_append_join hhi_desc hlo_desc
          (fun a b ha hb => sStrict_trans (hlo_lt b hb) (hhi_gt a ha))⟩
        intro τ hτ
        rcases List.mem_append.mp hτ with h1 | h2
        · exact hhi_mem τ h1
        · exact hlo_mem τ h2
      refine ⟨hsd_app, ?_, c_hi, c_lo, rfl, ?_⟩
      · intro τ hτ heq
        subst heq
        rcases List.mem_append.mp hτ with h1 | h2
        · exact sStrict_irrefl (hhi_gt τ h1)
        · exact sStrict_irrefl (hlo_lt τ h2)
      · refine ⟨?_, ?_, ?_⟩
        · intro hnil
          cases c_hi with
          | nil => cases hnil
          | cons _ _ => cases hnil
        · intro τ hτ
          rcases List.mem_append.mp hτ with h1 | h2
          · exact hhi_mem τ h1
          · cases h2 with
            | head => exact hσ
            | tail _ hm => exact hlo_mem τ hm
        · have hσ_lo : IsStrictDesc (σ :: c_lo) := by
            cases c_lo with
            | nil => trivial
            | cons b bs => exact ⟨hlo_lt b (List.Mem.head _), hlo_desc⟩
          refine isStrictDesc_append_join hhi_desc hσ_lo ?_
          intro a b ha hb
          cases hb with
          | head => exact hhi_gt a ha
          | tail _ hm => exact sStrict_trans (hlo_lt b hm) (hhi_gt a ha)

end Part2

section Part3

private theorem doubleSuspEdge_mem {V : Type} (L : SimpComplex V) :
    (doubleSuspComplex L).mem doubleSuspEdge := by
  refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
  · intro h; cases h.2
  · intro _
    refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
    · intro h; cases h.2
    · intro hne
      rcases hne with ⟨v, hv⟩
      cases hv

private theorem embed_in_link {V : Type} (L : SimpComplex V) (η : V → Bool) (hη : L.mem η) :
    (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η) := by
  rcases L.nonempty η hη with ⟨v₀, hv₀⟩
  refine ⟨?_, ?_, ?_⟩
  · -- embedInDoubleSusp η ∈ Σ² L
    refine ⟨⟨Sum.inr (Sum.inr v₀), hv₀⟩, ?_, ?_⟩
    · intro h; cases h.1
    · intro _
      refine ⟨⟨Sum.inr v₀, hv₀⟩, ?_, ?_⟩
      · intro h; cases h.1
      · intro _; exact hη
  · -- disjoint from doubleSuspEdge
    intro x hx
    cases x with
    | inl b => rfl
    | inr y =>
      cases y with
      | inl b => rfl
      | inr v => cases hx
  · -- union with doubleSuspEdge ∈ Σ² L
    refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
    · intro h; cases h.2
    · intro _
      refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
      · intro h; cases h.2
      · intro _
        exact hη

private theorem link_coords_zero {V : Type} (L : SimpComplex V)
    (τ : Sum Bool (Sum Bool V) → Bool)
    (hτ : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    τ (Sum.inl false) = false ∧ τ (Sum.inl true) = false ∧
    τ (Sum.inr (Sum.inl false)) = false ∧ τ (Sum.inr (Sum.inl true)) = false := by
  have h1 : τ (Sum.inl false) = false := hτ.2.1 (Sum.inl false) rfl
  have h2 : τ (Sum.inl true) = false := by
    cases h : τ (Sum.inl true) with
    | false => rfl
    | true =>
      have hbad := hτ.2.2.2.1
      exact absurd ⟨rfl, by unfold sUnion; rw [h]; rfl⟩ hbad
  have h3 : τ (Sum.inr (Sum.inl false)) = false := hτ.2.1 (Sum.inr (Sum.inl false)) rfl
  have h4 : τ (Sum.inr (Sum.inl true)) = false := by
    cases h : τ (Sum.inr (Sum.inl true)) with
    | false => rfl
    | true =>
      have hinner := hτ.2.2.2.2 ⟨Sum.inl false, rfl⟩
      have hbad := hinner.2.1
      exact absurd ⟨rfl, by dsimp; unfold sUnion; rw [h]; rfl⟩ hbad
  exact ⟨h1, h2, h3, h4⟩

private theorem proj_in_L {V : Type} (L : SimpComplex V)
    (τ : Sum Bool (Sum Bool V) → Bool)
    (hτ : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    L.mem (projFromDoubleSusp τ) := by
  rcases link_coords_zero L τ hτ with ⟨h1, h2, h3, h4⟩
  rcases (doubleSuspComplex L).nonempty τ hτ.1 with ⟨x, hx⟩
  have hneV : sNonempty (projFromDoubleSusp τ) := by
    cases x with
    | inl b =>
      cases b with
      | false => rw [h1] at hx; cases hx
      | true => rw [h2] at hx; cases hx
    | inr y =>
      cases y with
      | inl b =>
        cases b with
        | false => rw [h3] at hx; cases hx
        | true => rw [h4] at hx; cases hx
      | inr v => exact ⟨v, hx⟩
  have hinner := hτ.1.2.2 (by rcases hneV with ⟨v, hv⟩; exact ⟨Sum.inr v, hv⟩)
  exact hinner.2.2 hneV

private theorem embed_proj_eq {V : Type} (L : SimpComplex V)
    (τ : Sum Bool (Sum Bool V) → Bool)
    (hτ : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    embedInDoubleSusp (projFromDoubleSusp τ) = τ := by
  rcases link_coords_zero L τ hτ with ⟨h1, h2, h3, h4⟩
  funext x
  cases x with
  | inl b =>
    cases b with
    | false => exact h1.symm
    | true => exact h2.symm
  | inr y =>
    cases y with
    | inl b =>
      cases b with
      | false => exact h3.symm
      | true => exact h4.symm
    | inr v => rfl

private theorem sStrict_embed {V : Type} {η₁ η₂ : V → Bool} (h : sStrict η₁ η₂) :
    sStrict (embedInDoubleSusp η₁) (embedInDoubleSusp η₂) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    cases x with
    | inl _ => cases hx
    | inr y =>
      cases y with
      | inl _ => cases hx
      | inr v => exact h.1 v hx
  · rcases h.2 with ⟨v, hv2, hv1⟩
    exact ⟨Sum.inr (Sum.inr v), hv2, hv1⟩

private theorem sStrict_proj {V : Type} (L : SimpComplex V)
    {τ₁ τ₂ : Sum Bool (Sum Bool V) → Bool}
    (hτ₂ : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ₂)
    (h : sStrict τ₁ τ₂) :
    sStrict (projFromDoubleSusp τ₁) (projFromDoubleSusp τ₂) := by
  refine ⟨fun v hv => h.1 (Sum.inr (Sum.inr v)) hv, ?_⟩
  rcases link_coords_zero L τ₂ hτ₂ with ⟨h1, h2, h3, h4⟩
  rcases h.2 with ⟨x, hx2, hx1⟩
  cases x with
  | inl b =>
    cases b with
    | false => rw [h1] at hx2; cases hx2
    | true => rw [h2] at hx2; cases hx2
  | inr y =>
    cases y with
    | inl b =>
      cases b with
      | false => rw [h3] at hx2; cases hx2
      | true => rw [h4] at hx2; cases hx2
    | inr v => exact ⟨v, hx2, hx1⟩

private theorem part3_double_susp (V : Type) (L : SimpComplex V) :
    (doubleSuspComplex L).mem doubleSuspEdge ∧
    (∀ η, L.mem η → (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η)) ∧
    (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ → L.mem (projFromDoubleSusp τ)) ∧
    (∀ η : V → Bool, projFromDoubleSusp (embedInDoubleSusp η) = η) ∧
    (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ →
      embedInDoubleSusp (projFromDoubleSusp τ) = τ) ∧
    (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
      IsSdSimplex L ((dualToLink doubleSuspEdge c).map projFromDoubleSusp)) ∧
    (∀ c, IsSdSimplex L c →
      InDualBdry (doubleSuspComplex L) doubleSuspEdge
        (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))) ∧
    (∀ c, IsSdSimplex L c →
      ((dualToLink doubleSuspEdge
        (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))).map projFromDoubleSusp) = c) ∧
    (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
      linkToDual doubleSuspEdge
        (((dualToLink doubleSuspEdge c).map projFromDoubleSusp).map embedInDoubleSusp) = c) := by
  have he := doubleSuspEdge_mem L
  have hp2 := part2_link_iso _ (doubleSuspComplex L) doubleSuspEdge he
  refine ⟨he, embed_in_link L, proj_in_L L, fun _ => rfl, embed_proj_eq L, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hsd := hp2.1 c hc
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      cases c with
      | nil => exact hc.1.1 rfl
      | cons _ _ => cases hnil
    · intro η hη
      rcases List.mem_map.mp hη with ⟨τ, hτ, rfl⟩
      exact proj_in_L L τ (hsd.2.1 τ hτ)
    · exact isStrictDesc_map projFromDoubleSusp _ hsd.2.2
        (fun a _ ha _ hba => sStrict_proj L (hsd.2.1 a ha) hba)
  · intro c hsd
    have hsd_emb : IsSdSimplex (linkComplex (doubleSuspComplex L) doubleSuspEdge)
        (c.map embedInDoubleSusp) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        cases c with
        | nil => exact hsd.1 rfl
        | cons _ _ => cases hnil
      · intro τ hτ
        rcases List.mem_map.mp hτ with ⟨η, hη, rfl⟩
        exact embed_in_link L η (hsd.2.1 η hη)
      · exact isStrictDesc_map embedInDoubleSusp c hsd.2.2
          (fun _ _ _ _ hba => sStrict_embed hba)
    exact hp2.2.1 _ hsd_emb
  · intro c hsd
    have hsd_emb : IsSdSimplex (linkComplex (doubleSuspComplex L) doubleSuspEdge)
        (c.map embedInDoubleSusp) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        cases c with
        | nil => exact hsd.1 rfl
        | cons _ _ => cases hnil
      · intro τ hτ
        rcases List.mem_map.mp hτ with ⟨η, hη, rfl⟩
        exact embed_in_link L η (hsd.2.1 η hη)
      · exact isStrictDesc_map embedInDoubleSusp c hsd.2.2
          (fun _ _ _ _ hba => sStrict_embed hba)
    rw [hp2.2.2.2.1 _ hsd_emb, List.map_map]
    have hcomp : projFromDoubleSusp ∘ (@embedInDoubleSusp V) = id := funext (fun _ => rfl)
    rw [hcomp, List.map_id]
  · intro c hc
    have hsd := hp2.1 c hc
    rw [List.map_map]
    have hmap : ∀ (l : List (Sum Bool (Sum Bool V) → Bool)),
        (∀ τ, τ ∈ l → (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) →
        l.map (embedInDoubleSusp ∘ projFromDoubleSusp) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.map_cons, Function.comp_apply,
            embed_proj_eq L a (hl a (List.Mem.head _)),
            ih (fun τ hτ => hl τ (List.Mem.tail _ hτ))]
    rw [hmap _ hsd.2.1]
    exact hp2.2.2.1 c hc

end Part3

section Part4

private theorem fin3_other_ne (v : Fin 3) : ∃ w : Fin 3, w ≠ v := by
  match v with
  | ⟨0, _⟩ => exact ⟨⟨1, by omega⟩, by intro h; cases h⟩
  | ⟨1, _⟩ => exact ⟨⟨0, by omega⟩, by intro h; cases h⟩
  | ⟨2, _⟩ => exact ⟨⟨0, by omega⟩, by intro h; cases h⟩

private theorem fin3_third (u v : Fin 3) (huv : u ≠ v) :
    ∃ w : Fin 3, w ≠ u ∧ w ≠ v ∧ ∀ x : Fin 3, x = u ∨ x = v ∨ x = w := by
  match u, v with
  | ⟨0, _⟩, ⟨1, _⟩ =>
    exact ⟨⟨2, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)⟩
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact ⟨⟨2, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)⟩
  | ⟨0, _⟩, ⟨2, _⟩ =>
    exact ⟨⟨1, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inr rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inl rfl)⟩
  | ⟨2, _⟩, ⟨0, _⟩ =>
    exact ⟨⟨1, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨1, _⟩ => exact Or.inr (Or.inr rfl)
      | ⟨2, _⟩ => exact Or.inl rfl⟩
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact ⟨⟨0, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inr (Or.inr rfl)
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inr (Or.inl rfl)⟩
  | ⟨2, _⟩, ⟨1, _⟩ =>
    exact ⟨⟨0, by omega⟩, (by intro h; cases h), (by intro h; cases h), fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inr (Or.inr rfl)
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inl rfl⟩
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl huv
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl huv
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl huv

private theorem part4_bdDelta2 :
    (∀ v : Fin 3,
      bdDelta2.mem (fin3Single v) ∧
      ∀ η, (linkComplex bdDelta2 (fin3Single v)).mem η ↔
        ∃ w : Fin 3, w ≠ v ∧ η = fin3Single w) ∧
    (∀ e : Fin 3 → Bool, bdDelta2.mem e → (∃ u v : Fin 3, u ≠ v ∧ e u = true ∧ e v = true) →
      ∀ η, ¬ (linkComplex bdDelta2 e).mem η) := by
  constructor
  · intro v
    refine ⟨⟨⟨v, by unfold fin3Single; simp⟩, ?_⟩, ?_⟩
    · rcases fin3_other_ne v with ⟨w, hw⟩
      exact ⟨w, by unfold fin3Single; exact decide_eq_false hw⟩
    · intro η
      constructor
      · intro hlk
        rcases hlk.1.1 with ⟨w, hw⟩
        have hwv : w ≠ v := by
          intro heq
          subst heq
          have hdisj := hlk.2.1 w (by unfold fin3Single; simp)
          rw [hw] at hdisj
          cases hdisj
        rcases fin3_third v w hwv.symm with ⟨z, hzv, hzw, hall⟩
        have hηv : η v = false := hlk.2.1 v (by unfold fin3Single; simp)
        have hηz : η z = false := by
          rcases hlk.2.2.2 with ⟨x, hx⟩
          rcases hall x with hxv | hxw | hxz
          · rw [hxv] at hx; unfold sUnion fin3Single at hx; simp at hx
          · rw [hxw] at hx; unfold sUnion at hx; rw [hw, Bool.or_true] at hx; cases hx
          · rw [hxz] at hx; unfold sUnion at hx
            cases hηz' : η z with
            | false => rfl
            | true => rw [hηz', Bool.or_true] at hx; cases hx
        refine ⟨w, hwv, ?_⟩
        funext x
        rcases hall x with rfl | rfl | rfl
        · rw [hηv]; unfold fin3Single; exact (decide_eq_false hwv.symm).symm
        · rw [hw]; unfold fin3Single; simp
        · rw [hηz]; unfold fin3Single; exact (decide_eq_false hzw).symm
      · rintro ⟨w, hwv, rfl⟩
        rcases fin3_third v w hwv.symm with ⟨z, hzv, hzw, _⟩
        refine ⟨⟨⟨w, by unfold fin3Single; simp⟩, ⟨v, by unfold fin3Single; exact decide_eq_false hwv.symm⟩⟩,
                ?_, ?_⟩
        · intro x hx
          unfold fin3Single at hx ⊢
          have hxv : x = v := of_decide_eq_true hx
          subst hxv
          exact decide_eq_false hwv.symm
        · refine ⟨⟨v, by unfold sUnion fin3Single; simp⟩, ⟨z, ?_⟩⟩
          unfold sUnion fin3Single
          rw [decide_eq_false hzv, decide_eq_false hzw]
          rfl
  · intro e _ ⟨u, v, huv, heu, hev⟩ η hlk
    rcases fin3_third u v huv with ⟨w, hwu, hwv, hall⟩
    rcases hlk.1.1 with ⟨x, hx⟩
    have hηw : η w = true := by
      rcases hall x with hxu | hxv | hxw
      · rw [hxu] at hx; have hd := hlk.2.1 u heu; rw [hx] at hd; cases hd
      · rw [hxv] at hx; have hd := hlk.2.1 v hev; rw [hx] at hd; cases hd
      · rw [hxw] at hx; exact hx
    rcases hlk.2.2.2 with ⟨y, hy⟩
    rcases hall y with hyu | hyv | hyw
    · rw [hyu] at hy; unfold sUnion at hy; rw [heu] at hy; cases hy
    · rw [hyv] at hy; unfold sUnion at hy; rw [hev] at hy; cases hy
    · rw [hyw] at hy; unfold sUnion at hy; rw [hηw, Bool.or_true] at hy; cases hy

end Part4

end OMA.S_mo_393256

theorem OMA.solution : type_of% @OMA.S_mo_393256.main :=
  ⟨OMA.S_mo_393256.part1_dual_blocks,
   OMA.S_mo_393256.part2_link_iso,
   OMA.S_mo_393256.part3_double_susp,
   OMA.S_mo_393256.part4_bdDelta2⟩
