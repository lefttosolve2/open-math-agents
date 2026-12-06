import OMAStatements.S_mo_269749

open OMA.S_mo_269749

namespace OMA.P_mo_269749

/-! ### Part 0: Explicit-topology continuity helpers -/

private lemma cont_comp {α β γ : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β}
    (hg : @Continuous β γ tβ tγ g) (hf : @Continuous α β tα tβ f) :
    @Continuous α γ tα tγ (g ∘ f) :=
  (@continuous_def α γ tα tγ).mpr fun U hU =>
    (@continuous_def α β tα tβ).mp hf (g ⁻¹' U) ((@continuous_def β γ tβ tγ).mp hg U hU)

private lemma cont_const {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (b : β) : @Continuous α β tα tβ (fun _ => b) :=
  @continuous_const α β tα tβ b

private lemma cont_id {α : Type} (tα : TopologicalSpace α) :
    @Continuous α α tα tα id :=
  @continuous_id α tα

private lemma cont_fst {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β) :
    @Continuous (α × β) α (@instTopologicalSpaceProd α β tα tβ) tα Prod.fst :=
  @continuous_fst α β tα tβ

private lemma cont_snd {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β) :
    @Continuous (α × β) β (@instTopologicalSpaceProd α β tα tβ) tβ Prod.snd :=
  @continuous_snd α β tα tβ

private lemma cont_prodMk {α β γ : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {f : α → β} {g : α → γ}
    (hf : @Continuous α β tα tβ f) (hg : @Continuous α γ tα tγ g) :
    @Continuous α (β × γ) tα (@instTopologicalSpaceProd β γ tβ tγ) (fun a => (f a, g a)) := by
  let _ := tα; let _ := tβ; let _ := tγ
  exact hf.prodMk hg

/-! ### Part 1: Kelleyfication and Whitehead's lemma for `unitInterval` -/

private def kelleyIsOpen {X : Type} (inst : TopologicalSpace X) (U : Set X) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (g : K → X), @Continuous K X _ inst g → IsOpen (g ⁻¹' U)

private def kelleyTop {X : Type} (inst : TopologicalSpace X) : TopologicalSpace X where
  IsOpen := kelleyIsOpen inst
  isOpen_univ := fun _ _ _ _ _ _ => isOpen_univ
  isOpen_inter := fun _ _ hs ht K _ _ _ g hg => (hs K g hg).inter (ht K g hg)
  isOpen_sUnion := fun S hS K _ _ _ g hg => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun u hu => hS u hu K g hg

private lemma kelleyTop_le {X : Type} (inst : TopologicalSpace X) :
    kelleyTop inst ≤ inst := by
  intro U hU K _ _ _ g hg
  exact @Continuous.isOpen_preimage K X _ inst g hg U hU

private lemma kelleyTop_continuous_id {X : Type} (inst : TopologicalSpace X) :
    @Continuous X X (kelleyTop inst) inst id := by
  rw [@continuous_def X X (kelleyTop inst) inst]
  intro U hU
  exact kelleyTop_le inst U hU

private lemma kelleyTop_t2 {X : Type} (inst : TopologicalSpace X)
    (hT2 : @T2Space X inst) : @T2Space X (kelleyTop inst) := by
  refine @T2Space.mk X (kelleyTop inst) ?_
  intro x y hxy
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := @t2_separation X inst hT2 x y hxy
  exact ⟨U, V, kelleyTop_le inst U hUo, kelleyTop_le inst V hVo, hxU, hyV, hUV⟩

private lemma kelleyTop_continuous_of_cg {Z X : Type} [instZ : TopologicalSpace Z]
    (hZ : IsCompactlyGenerated Z) (inst : TopologicalSpace X) {f : Z → X}
    (hf : @Continuous Z X instZ inst f) :
    @Continuous Z X instZ (kelleyTop inst) f := by
  rw [@continuous_def Z X instZ (kelleyTop inst)]
  intro U hU
  apply hZ
  intro K instK _ _ g hg
  have hfg : @Continuous K X instK inst (f ∘ g) := cont_comp instK instZ inst hf hg
  simpa [Set.preimage_comp] using hU K (f ∘ g) hfg

private lemma compact_t2_isCompactlyGenerated (K : Type) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : IsCompactlyGenerated K := by
  intro U hU
  simpa using hU K id continuous_id

private lemma kelleyTop_isCompactlyGenerated {X : Type} (inst : TopologicalSpace X) :
    @IsCompactlyGenerated X (kelleyTop inst) := by
  intro U hU K instK _ _ g hg
  have hg' : @Continuous K X instK (kelleyTop inst) g :=
    kelleyTop_continuous_of_cg (compact_t2_isCompactlyGenerated K) inst hg
  exact hU K g hg'

private lemma unitInterval_compact_nbhd (t₀ : unitInterval) {U₀ : Set unitInterval}
    (hU₀ : IsOpen U₀) (ht₀ : t₀ ∈ U₀) :
    ∃ W C : Set unitInterval, IsOpen W ∧ t₀ ∈ W ∧ IsCompact C ∧ W ⊆ C ∧ C ⊆ U₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀ t₀ ht₀
  refine ⟨Metric.ball t₀ (r / 2), Metric.closedBall t₀ (r / 2),
    Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    Metric.isClosed_closedBall.isCompact, Metric.ball_subset_closedBall,
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩

private lemma finset_isOpen_biInter {K ι : Type} [TopologicalSpace K]
    (s : Finset ι) (U : ι → Set K) (hUo : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isOpen_univ]
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hUo a).inter ih

private lemma tube_lemma {K C : Type} [TopologicalSpace K] [TopologicalSpace C]
    [CompactSpace C] {O : Set (K × C)} (hO : IsOpen O) {k₀ : K}
    (hk₀ : ∀ c : C, (k₀, c) ∈ O) :
    ∃ N : Set K, IsOpen N ∧ k₀ ∈ N ∧ ∀ k ∈ N, ∀ c : C, (k, c) ∈ O := by
  have hcov : ∀ c : C, ∃ (U : Set K) (V : Set C),
      IsOpen U ∧ IsOpen V ∧ k₀ ∈ U ∧ c ∈ V ∧ U ×ˢ V ⊆ O := by
    intro c
    obtain ⟨U, V, hUo, hVo, hkU, hcV, hUV⟩ := isOpen_prod_iff.mp hO k₀ c (hk₀ c)
    exact ⟨U, V, hUo, hVo, hkU, hcV, hUV⟩
  choose U V hUo hVo hkU hcV hUV using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo (fun c _ => Set.mem_iUnion.mpr ⟨c, hcV c⟩)
  refine ⟨⋂ c ∈ s, U c, finset_isOpen_biInter s U hUo, ?_, ?_⟩
  · exact Set.mem_iInter₂.mpr (fun c _ => hkU c)
  · intro k hk c
    have hc : c ∈ ⋃ i ∈ s, V i := hs (Set.mem_univ c)
    rcases Set.mem_iUnion₂.mp hc with ⟨i, hi, hci⟩
    exact hUV i ⟨Set.mem_iInter₂.mp hk i hi, hci⟩

private lemma isCompactlyGenerated_prod_unitInterval {Z : Type} [TopologicalSpace Z]
    (hZ : IsCompactlyGenerated Z) : IsCompactlyGenerated (Z × unitInterval) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨z₀, t₀⟩ hzt
  let g₀ : unitInterval → Z × unitInterval := fun t => (z₀, t)
  have hg₀ : Continuous g₀ := continuous_const.prodMk continuous_id
  have hU₀ : IsOpen (g₀ ⁻¹' U) := hU unitInterval g₀ hg₀
  obtain ⟨W, C, hWo, htW, hCc, hWC, hCU⟩ := unitInterval_compact_nbhd t₀ hU₀ hzt
  let V : Set Z := { z : Z | ∀ t ∈ C, (z, t) ∈ U }
  have hVopen : IsOpen V := by
    apply hZ
    intro K _ _ _ φ hφ
    rw [isOpen_iff_mem_nhds]
    intro k₀ hk₀
    haveI : CompactSpace C := isCompact_iff_compactSpace.mp hCc
    let g : K × C → Z × unitInterval := fun p => (φ p.1, p.2.1)
    have hg : Continuous g := (hφ.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hO : IsOpen (g ⁻¹' U) := hU (K × C) g hg
    obtain ⟨N, hNo, hkN, hN⟩ := tube_lemma hO (fun c => hk₀ c.1 c.2)
    exact Filter.mem_of_superset (hNo.mem_nhds hkN) (fun k hk t ht => hN k hk ⟨t, ht⟩)
  have hVW : V ×ˢ W ⊆ U := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact hz t (hWC ht)
  exact Filter.mem_of_superset ((hVopen.prod hWo).mem_nhds ⟨fun t ht => hCU ht, htW⟩) hVW

/-! ### Part 2: Compact Hausdorff sequence space `Option ℕ` -/

private def seqIsOpen (U : Set (Option ℕ)) : Prop :=
  none ∈ U → { n : ℕ | some n ∉ U }.Finite

private def seqTop : TopologicalSpace (Option ℕ) where
  IsOpen := seqIsOpen
  isOpen_univ := fun _ => by simp
  isOpen_inter := fun U V hs ht h => ((hs h.1).union (ht h.2)).subset fun n hn => by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hn ⟨hnot.1, hnot.2⟩
  isOpen_sUnion := fun S hS h => by
    rcases Set.mem_sUnion.mp h with ⟨u, hu, hnu⟩
    exact (hS u hu hnu).subset fun _ hn hnu' => hn (Set.mem_sUnion.mpr ⟨u, hu, hnu'⟩)

private lemma seqTop_compact : @CompactSpace (Option ℕ) seqTop := by
  classical
  let _ := seqTop
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ none))
  have hU₀ : seqIsOpen (U i₀) := hUo i₀
  have hfin : { n : ℕ | some n ∉ U i₀ }.Finite := hU₀ hi₀
  have hchoose : ∀ n ∈ hfin.toFinset, ∃ i : ι, some n ∈ U i := fun n _ =>
    Set.mem_iUnion.mp (hcov (Set.mem_univ (some n)))
  choose g hg using hchoose
  refine ⟨insert i₀ (hfin.toFinset.attach.image fun x => g x.1 x.2), ?_⟩
  intro x _
  cases x with
  | none => exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | some n =>
    by_cases hn : some n ∈ U i₀
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
    · have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hn
      exact Set.mem_iUnion₂.mpr ⟨g n hmem,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨n, hmem⟩, Finset.mem_attach _ _, rfl⟩),
        hg n hmem⟩

private lemma seqTop_t2 : @T2Space (Option ℕ) seqTop := by
  letI := seqTop
  refine @T2Space.mk (Option ℕ) seqTop ?_
  intro x y hxy
  have hopen_s : ∀ n : ℕ, seqTop.IsOpen ({some n} : Set (Option ℕ)) := fun n h => by
    exfalso; simp at h
  have hopen_c : ∀ n : ℕ, seqTop.IsOpen (({some n} : Set (Option ℕ))ᶜ) := fun n _ =>
    (Set.finite_singleton n).subset fun m hm => by
      have h1 : some m = some n := by simpa using hm
      exact Option.some.inj h1
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some n => exact ⟨{some n}ᶜ, {some n}, hopen_c n, hopen_s n, by simp, rfl, disjoint_compl_left⟩
  | some n =>
    cases y with
    | none => exact ⟨{some n}, {some n}ᶜ, hopen_s n, hopen_c n, rfl, by simp, disjoint_compl_right⟩
    | some m =>
      have hnm : n ≠ m := fun h => hxy (congrArg some h)
      refine ⟨{some n}, {some m}, hopen_s n, hopen_s m, rfl, rfl, ?_⟩
      simp [hnm]

/-! ### Part 3: The totally disconnected `k`-space `YSpace` -/

private abbrev YSpace := Option (ℕ × ℕ)

private def yIsOpen (U : Set YSpace) : Prop :=
  none ∈ U → ∀ n : ℕ, { m : ℕ | some (n, m) ∉ U }.Finite

private def yTop : TopologicalSpace YSpace where
  IsOpen := yIsOpen
  isOpen_univ := fun _ _ => by simp
  isOpen_inter := fun U V hs ht h n =>
    ((hs h.1 n).union (ht h.2 n)).subset fun m hm => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hm ⟨hnot.1, hnot.2⟩
  isOpen_sUnion := fun S hS h n => by
    rcases Set.mem_sUnion.mp h with ⟨u, hu, hnu⟩
    exact (hS u hu hnu n).subset fun _ hm hmu => hm (Set.mem_sUnion.mpr ⟨u, hu, hmu⟩)

private lemma yTop_open_single (p : ℕ × ℕ) : yTop.IsOpen ({some p} : Set YSpace) := fun h => by
  exfalso; simp at h

private lemma yTop_open_compl_single (p : ℕ × ℕ) : yTop.IsOpen (({some p} : Set YSpace)ᶜ) := fun _ n =>
  (Set.finite_singleton p.2).subset fun m hm => by
    have h1 : some (n, m) = some p := by simpa using hm
    exact congrArg Prod.snd (Option.some.inj h1)

private lemma yTop_t2 : @T2Space YSpace yTop := by
  letI := yTop
  refine @T2Space.mk YSpace yTop ?_
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some p =>
      exact ⟨{some p}ᶜ, {some p}, yTop_open_compl_single p, yTop_open_single p,
        by simp, rfl, disjoint_compl_left⟩
  | some p =>
    cases y with
    | none =>
      exact ⟨{some p}, {some p}ᶜ, yTop_open_single p, yTop_open_compl_single p,
        rfl, by simp, disjoint_compl_right⟩
    | some q =>
      have hpq : p ≠ q := fun h => hxy (congrArg some h)
      refine ⟨{some p}, {some q}, yTop_open_single p, yTop_open_single q, rfl, rfl, ?_⟩
      simp [hpq]

private lemma yTop_totallyDisconnected : @TotallyDisconnectedSpace YSpace yTop := by
  letI := yTop
  refine @TotallyDisconnectedSpace.mk YSpace yTop ?_
  intro s _ hs x hx y hy
  by_contra hxy
  have sep : ∀ p : ℕ × ℕ, ∀ a b : YSpace, a ∈ s → b ∈ s → a = some p → b ≠ some p → False := by
    intro p a b ha hb hap hbp
    have hdisj : s ⊆ {some p} ∪ ({some p} : Set YSpace)ᶜ := by simp
    obtain ⟨w, _, hw1, hw2⟩ := hs {some p} ({some p}ᶜ) (yTop_open_single p)
      (yTop_open_compl_single p) hdisj ⟨a, ha, hap⟩ ⟨b, hb, hbp⟩
    exact hw2 hw1
  cases x with
  | none =>
    cases y with
    | none => exact hxy rfl
    | some q => exact sep q (some q) none hy hx rfl (by simp)
  | some p => exact sep p (some p) y hx hy rfl (fun h => hxy h.symm)

private lemma yTop_isCompactlyGenerated : @IsCompactlyGenerated YSpace yTop := by
  letI := yTop
  intro U hU
  change yIsOpen U
  intro hnone n
  let g : Option ℕ → YSpace := fun k => match k with
    | none => none
    | some m => some (n, m)
  have hg : @Continuous (Option ℕ) YSpace seqTop yTop g := by
    rw [@continuous_def (Option ℕ) YSpace seqTop yTop]
    intro V hV
    change seqIsOpen (g ⁻¹' V)
    intro h0
    have hVnone : none ∈ V := h0
    have hVn : { m : ℕ | some (n, m) ∉ V }.Finite := hV hVnone n
    exact hVn.subset fun m hm => by simpa [g] using hm
  have hgU : seqTop.IsOpen (g ⁻¹' U) := @hU (Option ℕ) seqTop seqTop_compact seqTop_t2 g hg
  have h0U : none ∈ g ⁻¹' U := hnone
  exact (hgU h0U).subset fun m hm => by simpa [g] using hm

private lemma yTop_compact_finite_rows {K : Type} [TopologicalSpace K] [CompactSpace K]
    {g₁ : K → YSpace} (hg₁ : @Continuous K YSpace _ yTop g₁) :
    { n : ℕ | ∃ m : ℕ, ∃ k : K, g₁ k = some (n, m) }.Finite := by
  classical
  letI := yTop
  let A : Set ℕ := { n : ℕ | ∃ m : ℕ, ∃ k : K, g₁ k = some (n, m) }
  have hpick : ∀ n ∈ A, ∃ m : ℕ, ∃ k : K, g₁ k = some (n, m) := fun _ hn => hn
  choose mof hmof using hpick
  let D : Set YSpace := { y : YSpace | ∃ (n : ℕ) (hn : n ∈ A), y = some (n, mof n hn) }
  have hDc_open : yTop.IsOpen Dᶜ := by
    change yIsOpen Dᶜ
    intro _ n
    by_cases hn : n ∈ A
    · refine (Set.finite_singleton (mof n hn)).subset fun m hm => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, D] at hm
      rcases hm with ⟨n', hn', heq⟩
      have hpair : (n, m) = (n', mof n' hn') := Option.some.inj heq
      have hnn' : n = n' := congrArg Prod.fst hpair
      subst hnn'
      exact congrArg Prod.snd hpair
    · refine Set.finite_empty.subset fun m hm => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, D] at hm
      rcases hm with ⟨n', hn', heq⟩
      have hnn' : n = n' := congrArg Prod.fst (Option.some.inj heq)
      exact hn (hnn' ▸ hn')
  let U : Option A → Set YSpace := fun o => match o with
    | none => Dᶜ
    | some x => {some (x.1, mof x.1 x.2)}
  have hUopen : ∀ o, yTop.IsOpen (U o) := fun o => match o with
    | none => hDc_open
    | some x => yTop_open_single (x.1, mof x.1 x.2)
  have hcov : Set.univ ⊆ ⋃ o : Option A, g₁ ⁻¹' U o := by
    intro k _
    by_cases hk : g₁ k ∈ D
    · rcases hk with ⟨n, hn, heq⟩
      exact Set.mem_iUnion.mpr ⟨some ⟨n, hn⟩, by simp [U, heq]⟩
    · exact Set.mem_iUnion.mpr ⟨none, hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun o => g₁ ⁻¹' U o)
    (fun o => hg₁.isOpen_preimage (U o) (hUopen o)) hcov
  have hsub : A ⊆ ↑(s.image (fun o => match o with | none => 0 | some x => x.1)) := by
    intro n hn
    obtain ⟨k, hk⟩ := hmof n hn
    have hkcov : k ∈ ⋃ o ∈ s, g₁ ⁻¹' U o := hs (Set.mem_univ k)
    rcases Set.mem_iUnion₂.mp hkcov with ⟨o, ho, hko⟩
    cases o with
    | none => exact absurd ⟨n, hn, hk⟩ hko
    | some x =>
      have hko' : g₁ k = some (x.1, mof x.1 x.2) := hko
      have heq : some (n, mof n hn) = some (x.1, mof x.1 x.2) := hk.symm.trans hko'
      have hnx : n = x.1 := congrArg Prod.fst (Option.some.inj heq)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨some x, ho, hnx.symm⟩)
  exact (Finset.finite_toSet _).subset hsub

/-! ### Part 4: The contractible `k`-space `BSpace` -/

private abbrev IocPos := Set.Ioc (0 : ℝ) 1
private abbrev BSpace := Option ((ℕ → ℕ) × IocPos)

private def bIsOpen (V : Set BSpace) : Prop :=
  (∀ f : ℕ → ℕ, IsOpen { t : IocPos | some (f, t) ∈ V }) ∧
    (none ∈ V → ∀ f : ℕ → ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ t : IocPos, (t : ℝ) < ε → some (f, t) ∈ V)

private def bTop : TopologicalSpace BSpace where
  IsOpen := bIsOpen
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩⟩
  isOpen_inter := fun U V hU hV =>
    ⟨fun f => (hU.1 f).inter (hV.1 f), fun h f => by
      obtain ⟨ε₁, hε₁, h1⟩ := hU.2 h.1 f
      obtain ⟨ε₂, hε₂, h2⟩ := hV.2 h.2 f
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht =>
        ⟨h1 t (lt_of_lt_of_le ht (min_le_left _ _)),
         h2 t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩⟩
  isOpen_sUnion := fun S hS =>
    ⟨fun f => by
      have : { t : IocPos | some (f, t) ∈ ⋃₀ S } = ⋃ u ∈ S, { t : IocPos | some (f, t) ∈ u } := by
        ext t; simp
      rw [this]
      exact isOpen_biUnion fun u hu => (hS u hu).1 f,
    fun h f => by
      rcases Set.mem_sUnion.mp h with ⟨u, hu, hnu⟩
      obtain ⟨ε, hε, huε⟩ := (hS u hu).2 hnu f
      exact ⟨ε, hε, fun t ht => Set.mem_sUnion.mpr ⟨u, hu, huε t ht⟩⟩⟩

private lemma bTop_open_branch_subset (f : ℕ → ℕ) {W : Set IocPos} (hW : IsOpen W) :
    bTop.IsOpen { b : BSpace | ∃ s ∈ W, b = some (f, s) } := by
  refine ⟨fun g => ?_, fun h => by rcases h with ⟨s, _, hs⟩; exact absurd hs (by simp)⟩
  by_cases hgf : g = f
  · subst hgf
    have heq : { s : IocPos | some (g, s) ∈ { b : BSpace | ∃ s' ∈ W, b = some (g, s') } } = W := by
      ext s
      constructor
      · rintro ⟨s', hs', heq⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
        exact hs'
      · intro hs
        exact ⟨s, hs, rfl⟩
    rw [heq]
    exact hW
  · have heq : { s : IocPos | some (g, s) ∈ { b : BSpace | ∃ s' ∈ W, b = some (f, s') } } = ∅ := by
      ext s
      constructor
      · rintro ⟨s', _, heq⟩
        exact absurd (Prod.mk.inj (Option.some.inj heq)).1 hgf
      · intro hs
        exact False.elim hs
    rw [heq]
    exact isOpen_empty

private lemma bTop_open_none_nbhd (f : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    bTop.IsOpen ({none} ∪ { b : BSpace | ∃ g s, b = some (g, s) ∧ (g ≠ f ∨ (s : ℝ) < ε) }) := by
  let U := {none} ∪ { b : BSpace | ∃ g s, b = some (g, s) ∧ (g ≠ f ∨ (s : ℝ) < ε) }
  refine ⟨fun g => ?_, fun _ g => ?_⟩
  · by_cases hgf : g = f
    · subst hgf
      have heq : { s : IocPos | some (g, s) ∈ U } = { s : IocPos | (s : ℝ) < ε } := by
        ext s
        constructor
        · rintro (h | ⟨g', s', heq, hcond⟩)
          · simp at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
            rcases hcond with hne | hlt
            · exact absurd rfl hne
            · exact hlt
        · intro hs
          exact Or.inr ⟨g, s, rfl, Or.inr hs⟩
      rw [heq]
      exact isOpen_lt continuous_subtype_val continuous_const
    · have heq : { s : IocPos | some (g, s) ∈ U } = Set.univ := by
        ext s
        constructor
        · intro _; trivial
        · intro _; exact Or.inr ⟨g, s, rfl, Or.inl hgf⟩
      rw [heq]
      exact isOpen_univ
  · by_cases hgf : g = f
    · subst hgf
      exact ⟨ε, hε, fun s hs => Or.inr ⟨g, s, rfl, Or.inr hs⟩⟩
    · exact ⟨1, one_pos, fun s _ => Or.inr ⟨g, s, rfl, Or.inl hgf⟩⟩

private lemma bTop_t2 : @T2Space BSpace bTop := by
  letI := bTop
  refine @T2Space.mk BSpace bTop ?_
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some p =>
      rcases p with ⟨f, t⟩
      let ε : ℝ := (t : ℝ) / 2
      have hε : 0 < ε := half_pos t.2.1
      let U₁ : Set BSpace := {none} ∪ { b | ∃ g s, b = some (g, s) ∧ (g ≠ f ∨ (s : ℝ) < ε) }
      let U₂ : Set BSpace := { b | ∃ s ∈ { r : IocPos | ε < (r : ℝ) }, b = some (f, s) }
      refine ⟨U₁, U₂, bTop_open_none_nbhd f hε,
        bTop_open_branch_subset f (isOpen_lt continuous_const continuous_subtype_val),
        Or.inl rfl, ⟨t, half_lt_self t.2.1, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro b hb1 ⟨s, hs2, rfl⟩
      rcases hb1 with hb1 | ⟨g, s', heq, hgs⟩
      · simp at hb1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
        rcases hgs with hne | hs1
        · exact hne rfl
        · exact lt_asymm hs1 hs2
  | some p =>
    cases y with
    | none =>
      rcases p with ⟨f, t⟩
      let ε : ℝ := (t : ℝ) / 2
      have hε : 0 < ε := half_pos t.2.1
      let U₁ : Set BSpace := { b | ∃ s ∈ { r : IocPos | ε < (r : ℝ) }, b = some (f, s) }
      let U₂ : Set BSpace := {none} ∪ { b | ∃ g s, b = some (g, s) ∧ (g ≠ f ∨ (s : ℝ) < ε) }
      refine ⟨U₁, U₂,
        bTop_open_branch_subset f (isOpen_lt continuous_const continuous_subtype_val),
        bTop_open_none_nbhd f hε,
        ⟨t, half_lt_self t.2.1, rfl⟩, Or.inl rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro b ⟨s, hs1, rfl⟩ hb2
      rcases hb2 with hb2 | ⟨g, s', heq, hgs⟩
      · simp at hb2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
        rcases hgs with hne | hs2
        · exact hne rfl
        · exact lt_asymm hs2 hs1
    | some q =>
      rcases p with ⟨f₁, t₁⟩
      rcases q with ⟨f₂, t₂⟩
      by_cases hf : f₁ = f₂
      · subst hf
        have ht : t₁ ≠ t₂ := fun h => hxy (congrArg (fun s => some (f₁, s)) h)
        obtain ⟨W₁, W₂, hW₁, hW₂, ht₁, ht₂, hW⟩ := t2_separation ht
        refine ⟨{ b | ∃ s ∈ W₁, b = some (f₁, s) }, { b | ∃ s ∈ W₂, b = some (f₁, s) },
          bTop_open_branch_subset f₁ hW₁, bTop_open_branch_subset f₁ hW₂,
          ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro b ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
        have hs12 : s₁ = s₂ := (Prod.mk.inj (Option.some.inj heq)).2
        subst hs12
        exact Set.disjoint_left.mp hW hs₁ hs₂
      · refine ⟨{ b | ∃ s ∈ (Set.univ : Set IocPos), b = some (f₁, s) },
          { b | ∃ s ∈ (Set.univ : Set IocPos), b = some (f₂, s) },
          bTop_open_branch_subset f₁ isOpen_univ, bTop_open_branch_subset f₂ isOpen_univ,
          ⟨t₁, trivial, rfl⟩, ⟨t₂, trivial, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro b ⟨s₁, _, rfl⟩ ⟨s₂, _, heq⟩
        exact hf (Prod.mk.inj (Option.some.inj heq)).1

private noncomputable def branchEmb (f : ℕ → ℕ) (t : unitInterval) : BSpace :=
  if ht : (t : ℝ) = 0 then none
  else some (f, ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2⟩)

private lemma branchEmb_continuous (f : ℕ → ℕ) :
    @Continuous unitInterval BSpace _ bTop (branchEmb f) := by
  rw [@continuous_def unitInterval BSpace _ bTop]
  intro W hW
  rw [isOpen_iff_mem_nhds]
  intro t ht
  by_cases ht0 : (t : ℝ) = 0
  · have hnone : none ∈ W := by
      have ht' : branchEmb f t ∈ W := ht
      dsimp only [branchEmb] at ht'
      rwa [dif_pos ht0] at ht'
    obtain ⟨ε, hε, hWε⟩ := hW.2 hnone f
    let A : Set unitInterval := { u : unitInterval | (u : ℝ) < ε }
    have hAo : IsOpen A := isOpen_lt continuous_subtype_val continuous_const
    have htA : t ∈ A := by simp [A, ht0, hε]
    refine Filter.mem_of_superset (hAo.mem_nhds htA) ?_
    intro u hu
    change branchEmb f u ∈ W
    dsimp only [branchEmb]
    by_cases hu0 : (u : ℝ) = 0
    · rwa [dif_pos hu0]
    · rw [dif_neg hu0]
      exact hWε _ hu
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    let iocMap : { u : unitInterval // 0 < (u : ℝ) } → IocPos := fun u =>
      ⟨u.1.1, u.2, u.1.2.2⟩
    have hioc : Continuous iocMap :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    let posSet : Set unitInterval := { u : unitInterval | 0 < (u : ℝ) }
    have hposo : IsOpen posSet := isOpen_lt continuous_const continuous_subtype_val
    let subW : Set unitInterval := Subtype.val '' (iocMap ⁻¹' { s : IocPos | some (f, s) ∈ W })
    have hsubWo : IsOpen subW :=
      hposo.isOpenMap_subtype_val _ ((hW.1 f).preimage hioc)
    have htsub : t ∈ subW := by
      refine ⟨⟨t, hpos⟩, ?_, rfl⟩
      have ht' : branchEmb f t ∈ W := ht
      dsimp only [branchEmb] at ht'
      rw [dif_neg ht0] at ht'
      exact ht'
    refine Filter.mem_of_superset (hsubWo.mem_nhds htsub) ?_
    rintro u ⟨⟨u', hu'⟩, huW, rfl⟩
    have hu0 : (u' : ℝ) ≠ 0 := ne_of_gt hu'
    change branchEmb f u' ∈ W
    dsimp only [branchEmb]
    rw [dif_neg hu0]
    exact huW

private lemma bTop_isCompactlyGenerated : @IsCompactlyGenerated BSpace bTop := by
  letI := bTop
  intro V hV
  refine ⟨fun f => ?_, fun hnone f => ?_⟩
  · have hgV : IsOpen (branchEmb f ⁻¹' V) := hV unitInterval (branchEmb f) (branchEmb_continuous f)
    let incl : IocPos → unitInterval := fun t => ⟨t.1, t.2.1.le, t.2.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have heq : { t : IocPos | some (f, t) ∈ V } = incl ⁻¹' (branchEmb f ⁻¹' V) := by
      ext t
      have ht0 : (incl t : ℝ) ≠ 0 := ne_of_gt t.2.1
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, branchEmb, dif_neg ht0]
      rfl
    rw [heq]
    exact hgV.preimage hincl
  · have hgV : IsOpen (branchEmb f ⁻¹' V) := hV unitInterval (branchEmb f) (branchEmb_continuous f)
    have h0V : (0 : unitInterval) ∈ branchEmb f ⁻¹' V := by
      change branchEmb f 0 ∈ V
      dsimp only [branchEmb]
      simp [hnone]
    rw [Metric.isOpen_iff] at hgV
    obtain ⟨ε, hε, hball⟩ := hgV 0 h0V
    refine ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩
    have htu : (⟨t.1, t.2.1.le, t.2.2⟩ : unitInterval) ∈ Metric.ball (0 : unitInterval) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1.le]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have hmem : branchEmb f ⟨t.1, t.2.1.le, t.2.2⟩ ∈ V := hball htu
    have ht0 : ((⟨t.1, t.2.1.le, t.2.2⟩ : unitInterval) : ℝ) ≠ 0 := ne_of_gt t.2.1
    dsimp only [branchEmb] at hmem
    rw [dif_neg ht0] at hmem
    exact hmem

private noncomputable def bContract (p : BSpace × unitInterval) : BSpace :=
  match p.1 with
  | none => none
  | some (f, t) =>
    if hs : (p.2 : ℝ) = 0 then none
    else some (f, ⟨p.2.1 * t.1,
      mul_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hs)) t.2.1,
      mul_le_one₀ p.2.2.2 t.2.1.le t.2.2⟩)

private lemma bContract_continuous :
    @Continuous (BSpace × unitInterval) BSpace (@instTopologicalSpaceProd BSpace unitInterval bTop _) bTop bContract := by
  letI := bTop
  rw [@continuous_def (BSpace × unitInterval) BSpace (@instTopologicalSpaceProd BSpace unitInterval bTop _) bTop]
  intro V hV
  rw [@isOpen_iff_mem_nhds (BSpace × unitInterval) (@instTopologicalSpaceProd BSpace unitInterval bTop _)]
  rintro ⟨b, s⟩ hbs
  cases b with
  | none =>
    have hnone : none ∈ V := by simpa [bContract] using hbs
    let U : Set BSpace := {none} ∪ { x | ∃ f t, x = some (f, t) ∧
      ∃ ε, (0 < ε ∧ ∀ t' : IocPos, (t' : ℝ) < ε → some (f, t') ∈ V) ∧ (t : ℝ) < ε }
    have hUo : bTop.IsOpen U := by
      refine ⟨fun f => ?_, fun _ f => ?_⟩
      · have heq : { t : IocPos | some (f, t) ∈ U } =
            ⋃ (ε : ℝ) (_ : 0 < ε ∧ ∀ t' : IocPos, (t' : ℝ) < ε → some (f, t') ∈ V),
              { t : IocPos | (t : ℝ) < ε } := by
          ext t
          constructor
          · rintro (h | ⟨f', t', heq, ε, hε, htε⟩)
            · simp at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
              exact Set.mem_iUnion₂.mpr ⟨ε, hε, htε⟩
          · intro ht
            rcases Set.mem_iUnion₂.mp ht with ⟨ε, hε, htε⟩
            exact Or.inr ⟨f, t, rfl, ε, hε, htε⟩
        rw [heq]
        exact isOpen_biUnion fun ε _ => isOpen_lt continuous_subtype_val continuous_const
      · obtain ⟨ε, hε, hVε⟩ := hV.2 hnone f
        exact ⟨ε, hε, fun t ht => Or.inr ⟨f, t, rfl, ε, ⟨hε, hVε⟩, ht⟩⟩
    have hmem : (none, s) ∈ U ×ˢ Set.univ := ⟨Or.inl rfl, trivial⟩
    refine Filter.mem_of_superset ((@IsOpen.prod BSpace unitInterval bTop _ U Set.univ hUo isOpen_univ).mem_nhds hmem) ?_
    rintro ⟨b', s'⟩ ⟨hb', _⟩
    rcases hb' with rfl | ⟨f, t, rfl, ε, ⟨_, hVε⟩, htε⟩
    · simpa [bContract] using hnone
    · by_cases hs' : (s' : ℝ) = 0
      · simpa [bContract, hs'] using hnone
      · simp only [Set.mem_preimage, bContract, dif_neg hs']
        apply hVε
        exact lt_of_le_of_lt (mul_le_of_le_one_left t.2.1.le s'.2.2) htε
  | some p =>
    rcases p with ⟨f, t⟩
    by_cases hs0 : (s : ℝ) = 0
    · have hnone : none ∈ V := by simpa [bContract, hs0] using hbs
      obtain ⟨ε, hε, hVε⟩ := hV.2 hnone f
      let U₁ : Set BSpace := { x | ∃ t' ∈ (Set.univ : Set IocPos), x = some (f, t') }
      let U₂ : Set unitInterval := { u : unitInterval | (u : ℝ) < ε }
      have hU₁o : bTop.IsOpen U₁ := bTop_open_branch_subset f isOpen_univ
      have hU₂o : IsOpen U₂ := isOpen_lt continuous_subtype_val continuous_const
      refine Filter.mem_of_superset ((@IsOpen.prod BSpace unitInterval bTop _ U₁ U₂ hU₁o hU₂o).mem_nhds
        ⟨⟨t, trivial, rfl⟩, by simp [U₂, hs0, hε]⟩) ?_
      rintro ⟨b', s'⟩ ⟨⟨t', _, rfl⟩, hs'⟩
      by_cases hs'0 : (s' : ℝ) = 0
      · simpa [bContract, hs'0] using hnone
      · simp only [Set.mem_preimage, bContract, dif_neg hs'0]
        apply hVε
        exact lt_of_le_of_lt (mul_le_of_le_one_right s'.2.1 t'.2.2) hs'
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      let prodVal : IocPos × { u : unitInterval // 0 < (u : ℝ) } → IocPos := fun q =>
        ⟨q.2.1.1 * q.1.1, mul_pos q.2.2 q.1.2.1, mul_le_one₀ q.2.1.2.2 q.1.2.1.le q.1.2.2⟩
      have hprodVal : Continuous prodVal :=
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _
      have hopen : IsOpen (prodVal ⁻¹' { r : IocPos | some (f, r) ∈ V }) :=
        (hV.1 f).preimage hprodVal
      have hmem : (t, ⟨s, hspos⟩) ∈ prodVal ⁻¹' { r : IocPos | some (f, r) ∈ V } := by
        simpa [prodVal, bContract, hs0] using hbs
      obtain ⟨W₁, W₂, hW₁o, hW₂o, htW₁, hsW₂, hW⟩ := isOpen_prod_iff.mp hopen t ⟨s, hspos⟩ hmem
      let U₁ : Set BSpace := { x | ∃ t' ∈ W₁, x = some (f, t') }
      let posSet : Set unitInterval := { u : unitInterval | 0 < (u : ℝ) }
      have hposo : IsOpen posSet := isOpen_lt continuous_const continuous_subtype_val
      let U₂ : Set unitInterval := Subtype.val '' W₂
      have hU₁o : bTop.IsOpen U₁ := bTop_open_branch_subset f hW₁o
      have hU₂o : IsOpen U₂ := hposo.isOpenMap_subtype_val W₂ hW₂o
      refine Filter.mem_of_superset ((@IsOpen.prod BSpace unitInterval bTop _ U₁ U₂ hU₁o hU₂o).mem_nhds
        ⟨⟨t, htW₁, rfl⟩, ⟨⟨s, hspos⟩, hsW₂, rfl⟩⟩) ?_
      rintro ⟨b', s'⟩ ⟨⟨t', ht', rfl⟩, ⟨⟨u', hu'⟩, huW₂, rfl⟩⟩
      have hu0 : (u' : ℝ) ≠ 0 := ne_of_gt hu'
      have hmem' := hW (⟨ht', huW₂⟩ : (t', ⟨u', hu'⟩) ∈ W₁ ×ˢ W₂)
      simpa [bContract, hu0, prodVal] using hmem'

private lemma bTop_compact_finite_branches {K : Type} [TopologicalSpace K] [CompactSpace K]
    {g₂ : K → BSpace} (hg₂ : @Continuous K BSpace _ bTop g₂) :
    { f : ℕ → ℕ | ∃ t : IocPos, ∃ k : K, g₂ k = some (f, t) }.Finite := by
  classical
  letI := bTop
  let A : Set (ℕ → ℕ) := { f : ℕ → ℕ | ∃ t : IocPos, ∃ k : K, g₂ k = some (f, t) }
  have hpick : ∀ f ∈ A, ∃ t : IocPos, ∃ k : K, g₂ k = some (f, t) := fun _ hf => hf
  choose tof htof using hpick
  let Uinf : Set BSpace := {none} ∪ { b | ∃ f t, b = some (f, t) ∧
    ∀ hf : f ∈ A, (t : ℝ) < (tof f hf : ℝ) / 2 }
  have hUinf_open : bTop.IsOpen Uinf := by
    refine ⟨fun f => ?_, fun _ f => ?_⟩
    · by_cases hf : f ∈ A
      · have heq : { t : IocPos | some (f, t) ∈ Uinf } =
            { t : IocPos | (t : ℝ) < (tof f hf : ℝ) / 2 } := by
          ext t
          constructor
          · rintro (h | ⟨f', t', heq, hlt⟩)
            · simp at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
              exact hlt hf
          · intro ht
            exact Or.inr ⟨f, t, rfl, fun _ => ht⟩
        rw [heq]
        exact isOpen_lt continuous_subtype_val continuous_const
      · have heq : { t : IocPos | some (f, t) ∈ Uinf } = Set.univ := by
          ext t
          constructor
          · intro _; trivial
          · intro _; exact Or.inr ⟨f, t, rfl, fun hf' => absurd hf' hf⟩
        rw [heq]; exact isOpen_univ
    · by_cases hf : f ∈ A
      · exact ⟨(tof f hf : ℝ) / 2, half_pos (tof f hf).2.1, fun t ht =>
          Or.inr ⟨f, t, rfl, fun _ => ht⟩⟩
      · exact ⟨1, one_pos, fun t _ => Or.inr ⟨f, t, rfl, fun hf' => absurd hf' hf⟩⟩
  let U : Option A → Set BSpace := fun o => match o with
    | none => Uinf
    | some x => { b | ∃ t ∈ (Set.univ : Set IocPos), b = some (x.1, t) }
  have hUopen : ∀ o, bTop.IsOpen (U o) := fun o => match o with
    | none => hUinf_open
    | some x => bTop_open_branch_subset x.1 isOpen_univ
  have hcov : Set.univ ⊆ ⋃ o : Option A, g₂ ⁻¹' U o := by
    intro k _
    cases hk : g₂ k with
    | none => exact Set.mem_iUnion.mpr ⟨none, by simp [U, Uinf, hk]⟩
    | some p =>
      rcases p with ⟨f, t⟩
      by_cases hf : f ∈ A
      · exact Set.mem_iUnion.mpr ⟨some ⟨f, hf⟩, ⟨t, trivial, hk⟩⟩
      · exact absurd ⟨t, k, hk⟩ hf
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun o => g₂ ⁻¹' U o)
    (fun o => hg₂.isOpen_preimage (U o) (hUopen o)) hcov
  let proj : Option A → (ℕ → ℕ) := fun o => match o with
    | none => fun _ : ℕ => (0 : ℕ)
    | some x => x.1
  have hsub : A ⊆ ↑(s.image proj) := by
    intro f hf
    obtain ⟨k, hk⟩ := htof f hf
    have hkcov : k ∈ ⋃ o ∈ s, g₂ ⁻¹' U o := hs (Set.mem_univ k)
    rcases Set.mem_iUnion₂.mp hkcov with ⟨o, ho, hko⟩
    cases o with
    | none =>
      exfalso
      have hko' : g₂ k ∈ Uinf := hko
      rw [hk] at hko'
      rcases hko' with h | ⟨f', t', heq, hlt⟩
      · simp at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
        exact lt_asymm (hlt hf) (half_lt_self (tof f hf).2.1)
    | some x =>
      have hko' : g₂ k ∈ { b : BSpace | ∃ t ∈ (Set.univ : Set IocPos), b = some (x.1, t) } := hko
      rw [hk] at hko'
      rcases hko' with ⟨t', _, heq⟩
      have hfx : f = x.1 := (Prod.mk.inj (Option.some.inj heq)).1
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨some x, ho, hfx.symm⟩)
  exact (Finset.finite_toSet _).subset hsub

/-! ### Part 5: `Y × B` is not compactly generated -/

private noncomputable def badSet : Set (YSpace × BSpace) :=
  { p | ∃ (n : ℕ) (f : ℕ → ℕ),
    p = (some (n, f n), some (f, ⟨1 / ((n : ℝ) + 1),
      one_div_pos.mpr (by positivity),
      div_le_one_of_le₀ (by linarith) (by positivity)⟩)) }

private lemma badSet_compl_kelley_open :
    (kelleyTop (@instTopologicalSpaceProd YSpace BSpace yTop bTop)).IsOpen badSetᶜ := by
  let instYB := @instTopologicalSpaceProd YSpace BSpace yTop bTop
  intro K instK _ _ g hg
  let g₁ : K → YSpace := Prod.fst ∘ g
  let g₂ : K → BSpace := Prod.snd ∘ g
  have hg₁ : @Continuous K YSpace instK yTop g₁ :=
    cont_comp instK instYB yTop (cont_fst yTop bTop) hg
  have hg₂ : @Continuous K BSpace instK bTop g₂ :=
    cont_comp instK instYB bTop (cont_snd yTop bTop) hg
  have hA₁ : { n : ℕ | ∃ m : ℕ, ∃ k : K, g₁ k = some (n, m) }.Finite :=
    yTop_compact_finite_rows hg₁
  have hA₂ : { f : ℕ → ℕ | ∃ t : IocPos, ∃ k : K, g₂ k = some (f, t) }.Finite :=
    bTop_compact_finite_branches hg₂
  let S₀ : Set (YSpace × BSpace) :=
    (fun q : ℕ × (ℕ → ℕ) => (some (q.1, q.2 q.1), some (q.2, ⟨1 / ((q.1 : ℝ) + 1),
      one_div_pos.mpr (by positivity),
      div_le_one_of_le₀ (by linarith) (by positivity)⟩))) ''
      ({ n : ℕ | ∃ m : ℕ, ∃ k : K, g₁ k = some (n, m) } ×ˢ
       { f : ℕ → ℕ | ∃ t : IocPos, ∃ k : K, g₂ k = some (f, t) })
  have hS₀fin : S₀.Finite := (hA₁.prod hA₂).image _
  have hT2YB : @T2Space (YSpace × BSpace) instYB := by
    letI := yTop
    letI := bTop
    haveI := yTop_t2
    haveI := bTop_t2
    infer_instance
  have hS₀closed : @IsClosed (YSpace × BSpace) instYB S₀ := by
    letI := instYB
    haveI := hT2YB
    exact hS₀fin.isClosed
  have hpre : g ⁻¹' badSet = g ⁻¹' S₀ := by
    ext k
    constructor
    · intro hk
      rcases hk with ⟨n, f, heq⟩
      have hk1 : g₁ k = some (n, f n) := congrArg Prod.fst heq
      have hk2 : g₂ k = some (f, ⟨1 / ((n : ℝ) + 1), _⟩) := congrArg Prod.snd heq
      exact ⟨(n, f), ⟨⟨f n, k, hk1⟩, ⟨_, k, hk2⟩⟩, heq.symm⟩
    · intro hk
      rcases hk with ⟨⟨n, f⟩, _, heq⟩
      exact ⟨n, f, heq.symm⟩
  have hclosed : IsClosed (g ⁻¹' badSet) := by
    rw [hpre]
    letI := instYB
    exact hS₀closed.preimage hg
  simpa [Set.preimage_compl] using hclosed.isOpen_compl

private lemma not_isCompactlyGenerated_YB :
    ¬ @IsCompactlyGenerated (YSpace × BSpace) (@instTopologicalSpaceProd YSpace BSpace yTop bTop) := by
  let instYB := @instTopologicalSpaceProd YSpace BSpace yTop bTop
  intro hcg
  have hopen : instYB.IsOpen badSetᶜ := by
    apply hcg
    intro K _ _ _ g hg
    exact badSet_compl_kelley_open K g hg
  have h0 : (none, none) ∈ badSetᶜ := by
    rintro ⟨n, f, heq⟩
    simp at heq
  obtain ⟨U, V, hUo, hVo, hnoneU, hnoneV, hUV⟩ :=
    (@isOpen_prod_iff YSpace BSpace yTop bTop badSetᶜ).mp hopen none none h0
  have hUo' : yIsOpen U := hUo
  have hVo' : bIsOpen V := hVo
  have hrow : ∀ n : ℕ, ∃ m : ℕ, some (n, m) ∈ U := by
    intro n
    obtain ⟨m, hm⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff (hUo' hnoneU n))
    exact ⟨m, by_contra fun hnot => hm.2 hnot⟩
  choose f hfU using hrow
  obtain ⟨ε, hε, hfV⟩ := hVo'.2 hnoneV f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hmem : (some (n, f n), some (f, ⟨1 / ((n : ℝ) + 1),
      one_div_pos.mpr (by positivity),
      div_le_one_of_le₀ (by linarith) (by positivity)⟩)) ∈ U ×ˢ V :=
    ⟨hfU n, hfV _ hn⟩
  exact hUV hmem ⟨n, f, rfl⟩

/-! ### Part 6: The Hurewicz fibration in `CG` that is not a Hurewicz fibration in `Top` -/

private abbrev ESpace := YSpace × BSpace
private def eTop : TopologicalSpace ESpace :=
  kelleyTop (@instTopologicalSpaceProd YSpace BSpace yTop bTop)
private def pMap : ESpace → BSpace := Prod.snd

private lemma pMap_hurewicz_CG : @IsHurewiczFibrationCG ESpace BSpace eTop bTop pMap := by
  let instYB := @instTopologicalSpaceProd YSpace BSpace yTop bTop
  have hp : @Continuous ESpace BSpace eTop bTop pMap :=
    cont_comp eTop instYB bTop (cont_snd yTop bTop) (kelleyTop_continuous_id instYB)
  refine ⟨hp, kelleyTop_isCompactlyGenerated instYB, bTop_isCompactlyGenerated, ?_⟩
  intro Z instZ hZ f H hf hH hcompat
  let Ht : Z × unitInterval → ESpace := fun q => ((f q.1).1, H q)
  have hf1 : @Continuous Z YSpace instZ yTop (fun z => (f z).1) :=
    cont_comp instZ instYB yTop (cont_fst yTop bTop)
      (cont_comp instZ eTop instYB (kelleyTop_continuous_id instYB) hf)
  have hHt_YB : @Continuous (Z × unitInterval) (YSpace × BSpace)
      (@instTopologicalSpaceProd Z unitInterval instZ _) instYB Ht :=
    cont_prodMk (@instTopologicalSpaceProd Z unitInterval instZ _) yTop bTop
      (cont_comp (@instTopologicalSpaceProd Z unitInterval instZ _) instZ yTop hf1
        (cont_fst instZ _)) hH
  have hHt : @Continuous (Z × unitInterval) ESpace
      (@instTopologicalSpaceProd Z unitInterval instZ _) eTop Ht :=
    kelleyTop_continuous_of_cg (isCompactlyGenerated_prod_unitInterval hZ) instYB hHt_YB
  refine ⟨Ht, hHt, ?_, ?_⟩
  · intro z
    exact Prod.ext rfl (hcompat z).symm
  · intro _ _
    rfl

private lemma pMap_not_hurewicz_Top : ¬ @IsHurewiczFibrationTop ESpace BSpace eTop bTop pMap := by
  let instYB := @instTopologicalSpaceProd YSpace BSpace yTop bTop
  intro ⟨_, hHLP⟩
  have hZ := @hHLP (YSpace × BSpace) instYB
  let f : YSpace × BSpace → ESpace := fun q => (q.1, none)
  let H : (YSpace × BSpace) × unitInterval → BSpace := fun r => bContract (r.1.2, r.2)
  have hf1 : @Continuous YSpace ESpace yTop eTop (fun y => (y, none)) :=
    kelleyTop_continuous_of_cg (instZ := yTop) yTop_isCompactlyGenerated instYB
      (cont_prodMk yTop yTop bTop (cont_id yTop) (cont_const yTop bTop none))
  have hf : @Continuous (YSpace × BSpace) ESpace instYB eTop f :=
    cont_comp instYB yTop eTop hf1 (cont_fst yTop bTop)
  have hH : @Continuous ((YSpace × BSpace) × unitInterval) BSpace
      (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) bTop H :=
    cont_comp (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _)
      (@instTopologicalSpaceProd BSpace unitInterval bTop _) bTop
      bContract_continuous
      (cont_prodMk (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) bTop _
        (cont_comp (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) instYB bTop
          (cont_snd yTop bTop) (cont_fst instYB _))
        (cont_snd instYB _))
  have hcompat : ∀ q : YSpace × BSpace, pMap (f q) = H (q, 0) := by
    intro ⟨y, b⟩
    cases b <;> simp [pMap, f, H, bContract]
  obtain ⟨Ht, hHt, hHt0, hHtp⟩ := hZ f H hf hH hcompat
  have h_id_eq : ∀ q : YSpace × BSpace, Ht (q, 1) = q := by
    intro q
    let γ : unitInterval → YSpace := fun t => (Ht (q, t)).1
    have hHt1 : @Continuous ((YSpace × BSpace) × unitInterval) YSpace
        (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) yTop
        (fun r => (Ht r).1) :=
      cont_comp (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) instYB yTop
        (cont_fst yTop bTop)
        (cont_comp (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) eTop instYB
          (kelleyTop_continuous_id instYB) hHt)
    have hγ : @Continuous unitInterval YSpace _ yTop γ :=
      cont_comp _ (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) yTop hHt1
        (cont_prodMk _ instYB _ (cont_const _ instYB q) (cont_id _))
    have hconst : γ 1 = γ 0 := by
      letI := yTop
      have hrange : IsPreconnected (Set.range γ) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image γ hγ.continuousOn
      exact yTop_totallyDisconnected.isTotallyDisconnected_univ (Set.range γ)
        (Set.subset_univ _) hrange ⟨1, rfl⟩ ⟨0, rfl⟩
    have hfst : (Ht (q, 1)).1 = q.1 := by
      calc (Ht (q, 1)).1 = γ 1 := rfl
        _ = γ 0 := hconst
        _ = (Ht (q, 0)).1 := rfl
        _ = (f q).1 := congrArg Prod.fst (hHt0 q)
        _ = q.1 := rfl
    have hsnd : (Ht (q, 1)).2 = q.2 := by
      calc (Ht (q, 1)).2 = pMap (Ht (q, 1)) := rfl
        _ = H (q, 1) := hHtp q 1
        _ = q.2 := by
          rcases q with ⟨y, b⟩
          cases b with
          | none => rfl
          | some p =>
            rcases p with ⟨f₀, t₀⟩
            simp [H, bContract]
    exact Prod.ext hfst hsnd
  have hid_cont : @Continuous (YSpace × BSpace) ESpace instYB eTop id := by
    have heq : (id : YSpace × BSpace → ESpace) = fun q => Ht (q, 1) := by
      funext q
      exact (h_id_eq q).symm
    rw [heq]
    exact cont_comp instYB (@instTopologicalSpaceProd (YSpace × BSpace) unitInterval instYB _) eTop hHt
      (cont_prodMk instYB instYB _ (cont_id instYB) (cont_const instYB _ (1 : unitInterval)))
  apply not_isCompactlyGenerated_YB
  intro U hU
  have hUo : eTop.IsOpen U := hU
  exact @Continuous.isOpen_preimage (YSpace × BSpace) ESpace instYB eTop id hid_cont U hUo

end OMA.P_mo_269749

theorem OMA.solution : type_of% @OMA.S_mo_269749.main := by
  refine ⟨OMA.P_mo_269749.ESpace, OMA.P_mo_269749.BSpace,
    OMA.P_mo_269749.eTop, OMA.P_mo_269749.bTop, OMA.P_mo_269749.pMap, ?_, ?_,
    OMA.P_mo_269749.pMap_hurewicz_CG, OMA.P_mo_269749.pMap_not_hurewicz_Top⟩
  · apply OMA.P_mo_269749.kelleyTop_t2
    letI := OMA.P_mo_269749.yTop
    letI := OMA.P_mo_269749.bTop
    haveI := OMA.P_mo_269749.yTop_t2
    haveI := OMA.P_mo_269749.bTop_t2
    infer_instance
  · exact OMA.P_mo_269749.bTop_t2
