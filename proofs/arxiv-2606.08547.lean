import OMAStatements.S_arxiv_2606_08547

namespace OMA.S_arxiv_2606_08547

universe v

open Set TopologicalSpace
open Order Ideal

noncomputable section

section IdealFrame
variable {D : Type v} [DistribLattice D] [OrderBot D]

private def implication (I J : Ideal D) : Ideal D where
  carrier := {b | ∀ a ∈ I, b ⊓ a ∈ J}
  lower' := fun a b hab hb c hc => J.lower (inf_le_inf_right c hab) (hb c hc)
  nonempty' := ⟨⊥, fun a _ => by simp⟩
  directed' := fun a ha b hb =>
    ⟨a ⊔ b, fun c hc => by rw [inf_sup_right]; exact sup_mem (ha c hc) (hb c hc),
      le_sup_left, le_sup_right⟩

private lemma le_implication {I J K : Ideal D} :
    K ≤ implication I J ↔ I ⊓ K ≤ J := by
  constructor
  · intro h z hz
    have hz' : z ⊓ z ∈ J := h hz.2 z hz.1
    simpa using hz'
  · intro h z hz a ha
    exact h ⟨I.lower inf_le_right ha, K.lower inf_le_left hz⟩

private abbrev idealFrame : Order.Frame (Ideal D) := Order.Frame.ofMinimalAxioms
  ⟨fun I S => le_implication.mp <| sSup_le fun J hJ =>
    le_implication.mpr ((le_iSup (fun K : Ideal D => ⨆ _ : K ∈ S, I ⊓ K) J).trans'
      (le_iSup (fun _ : J ∈ S => I ⊓ J) hJ))⟩

private lemma mem_directed_join {S : Set (Ideal D)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (a : D) :
    a ∈ sSup S ↔ ∃ I ∈ S, a ∈ I := by
  let U : Ideal D :=
    { carrier := {b | ∃ I ∈ S, b ∈ I}
      lower' := fun x y hxy ⟨I, hI, hy⟩ => ⟨I, hI, I.lower hxy hy⟩
      nonempty' := by obtain ⟨I, hI⟩ := hne; exact ⟨⊥, I, hI, I.bot_mem⟩
      directed' := by
        rintro x ⟨I, hI, hx⟩ y ⟨J, hJ, hy⟩
        obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
        exact ⟨x ⊔ y, ⟨K, hK, sup_mem (hIK hx) (hJK hy)⟩, le_sup_left, le_sup_right⟩ }
  have eq : sSup S = U :=
    le_antisymm (sSup_le fun I hI b hb => ⟨I, hI, hb⟩)
      (fun x ⟨I, hI, hx⟩ => le_sSup hI hx)
  rw [eq]
  rfl

private lemma principal_compact (a : D) : IsCompactElement (principal a) := by
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le]
  intro S hne hdir hle
  obtain ⟨I, hI, ha⟩ := (mem_directed_join hne hdir a).mp (principal_le_iff.mp hle)
  exact ⟨I, hI, principal_le_iff.mpr ha⟩

private lemma ideal_principals (I : Ideal D) :
    sSup (principal '' (I : Set D)) = I := by
  apply le_antisymm
  · exact sSup_le fun _ ⟨a, ha, ha'⟩ => ha' ▸ principal_le_iff.mpr ha
  · intro a ha
    exact (le_sSup (mem_image_of_mem principal ha)) (mem_principal_self)

private lemma compact_principal {I : Ideal D} (hI : IsCompactElement I) :
    ∃ a : D, I = principal a := by
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hI
  have hdir : DirectedOn (· ≤ ·) (principal '' (I : Set D)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨principal (a ⊔ b), mem_image_of_mem principal (sup_mem ha hb),
      principal_le_iff.mpr le_sup_left, principal_le_iff.mpr le_sup_right⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hI _ (I.nonempty.image principal) hdir
    (ideal_principals I).ge
  exact ⟨a, le_antisymm h (principal_le_iff.mpr ha)⟩

private lemma ideal_algebraic (I : Ideal D) :
    sSup {J : Ideal D | IsCompactElement J ∧ J ≤ I} = I := by
  refine le_antisymm (sSup_le fun _ h => h.2) ?_
  calc
    I = sSup (principal '' (I : Set D)) := (ideal_principals I).symm
    _ ≤ _ := sSup_le_sSup (by rintro _ ⟨a, ha, rfl⟩; exact ⟨principal_compact a, principal_le_iff.mpr ha⟩)

private lemma compact_inf {I J : Ideal D} (hI : IsCompactElement I) (hJ : IsCompactElement J) :
    IsCompactElement (I ⊓ J) := by
  obtain ⟨a, rfl⟩ := compact_principal hI
  obtain ⟨b, rfl⟩ := compact_principal hJ
  have heq : principal a ⊓ principal b = principal (a ⊓ b) := by
    ext x
    simp
  rw [heq]
  exact principal_compact (a ⊓ b)

end IdealFrame

section CloneLattice
variable (X : Type v) [TopologicalSpace X]

/-- A lattice element consists of an open set, all copies over that set,
and finitely many additional copies. -/
private def cloneLattice : Sublattice (Opens X × Set (X × ℕ)) where
  carrier := {a | Prod.fst ⁻¹' (a.1 : Set X) ⊆ a.2 ∧
    (a.2 \ Prod.fst ⁻¹' (a.1 : Set X)).Finite}
  supClosed' := by
    rintro a ⟨ha, hfa⟩ b ⟨hb, hfb⟩
    refine ⟨?_, (hfa.union hfb).subset ?_⟩
    · rintro y (hy | hy)
      · exact Or.inl (ha hy)
      · exact Or.inr (hb hy)
    · rintro y ⟨hy, hy'⟩
      rcases hy with hy | hy
      · exact Or.inl ⟨hy, fun h => hy' (Or.inl h)⟩
      · exact Or.inr ⟨hy, fun h => hy' (Or.inr h)⟩
  infClosed' := by
    rintro a ⟨ha, hfa⟩ b ⟨hb, hfb⟩
    refine ⟨fun _ hy => ⟨ha hy.1, hb hy.2⟩, (hfa.union hfb).subset ?_⟩
    rintro y ⟨hy, hy'⟩
    by_cases h : y.1 ∈ a.1
    · exact Or.inr ⟨hy.2, fun h' => hy' ⟨h, h'⟩⟩
    · exact Or.inl ⟨hy.1, h⟩

private abbrev D (X : Type v) [TopologicalSpace X] := ↥(cloneLattice X)

private def liftOpen (U : Opens X) : D X :=
  ⟨(U, Prod.fst ⁻¹' (U : Set X)), subset_rfl, by simp⟩

private instance : OrderBot (D X) where
  bot := liftOpen X ⊥
  bot_le _ := ⟨bot_le, Set.empty_subset _⟩

private instance : OrderTop (D X) where
  top := liftOpen X ⊤
  le_top _ := ⟨le_top, Set.subset_univ _⟩

private def oneCopy (y : X × ℕ) : D X :=
  ⟨(⊥, {y}), by simp, by simp⟩

private lemma clone_top {a : D X} (h : a.val.1 = ⊤) : a = ⊤ := by
  apply Subtype.ext
  apply Prod.ext h
  exact Set.eq_univ_of_univ_subset (by simpa [h] using a.prop.1)

private lemma separated {a b : D X} (h : ¬ a ≤ b) :
    ∃ c : D X, c ≤ a ∧ c ⊓ b = ⊥ ∧ c ≠ ⊥ := by
  classical
  have witness : ∃ y : X × ℕ, y ∈ a.val.2 ∧ y ∉ b.val.2 := by
    by_cases hb : a.val.2 ⊆ b.val.2
    · have hab : ¬ a.val.1 ≤ b.val.1 := fun h' => h ⟨h', hb⟩
      obtain ⟨x, hxa, hxb⟩ := Set.not_subset.mp hab
      have hinj : Function.Injective fun i : ℕ => (x, i) := fun _ _ h' => congrArg Prod.snd h'
      have hfinite := b.prop.2.preimage hinj.injOn
      obtain ⟨i, hi⟩ := hfinite.exists_notMem
      exact ⟨(x, i), a.prop.1 hxa, fun h' => hi ⟨h', hxb⟩⟩
    · exact Set.not_subset.mp hb
  obtain ⟨y, hya, hyb⟩ := witness
  refine ⟨oneCopy X y, ⟨bot_le, Set.singleton_subset_iff.mpr hya⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact bot_inf_eq (a := b.val.1)
    · exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hyb)
  · intro eq
    have heq := congrArg (fun c : D X => c.val.2) eq
    have hy : y ∈ (oneCopy X y).val.2 := Set.mem_singleton y
    rw [heq] at hy
    exact hy

private local instance : Order.Frame (Ideal (D X)) := idealFrame

private lemma principal_regular (a : D X) :
    (principal a)ᶜᶜ = principal a := by
  refine le_antisymm (fun b hb => ?_) le_compl_compl
  change b ≤ a
  by_contra h
  obtain ⟨c, hcb, hca, hne⟩ := separated X h
  have hd : Disjoint (principal c) (principal a) := by
    rw [disjoint_iff_inf_le]
    intro z hz
    have hle : z ≤ c ⊓ a := le_inf hz.1 hz.2
    change z ≤ (⊥ : D X)
    rwa [hca] at hle
  have hc : c ∈ (principal a)ᶜ := principal_le_iff.mp hd.le_compl_right
  have hc' : c ∈ (principal a)ᶜᶜ := ((principal a)ᶜᶜ).lower hcb hb
  have hbot : (principal a)ᶜᶜ ⊓ (principal a)ᶜ ≤ (⊥ : Ideal (D X)) :=
    disjoint_compl_left.le_bot
  have hz : c ∈ (⊥ : Ideal (D X)) := hbot ⟨hc', hc⟩
  exact hne (le_bot_iff.mp hz)

private lemma d_eq_id (I : Ideal (D X)) : dOperator I = I := by
  unfold dOperator
  have equal : {b : Ideal (D X) | ∃ k : Ideal (D X),
      IsCompactElement k ∧ k ≤ I ∧ b = kᶜᶜ} =
      {k : Ideal (D X) | IsCompactElement k ∧ k ≤ I} := by
    ext b
    constructor
    · rintro ⟨k, hk, hle, rfl⟩
      obtain ⟨a, rfl⟩ := compact_principal hk
      rw [principal_regular X a]
      exact ⟨hk, hle⟩
    · rintro ⟨hb, hle⟩
      refine ⟨b, hb, hle, ?_⟩
      obtain ⟨a, rfl⟩ := compact_principal hb
      exact (principal_regular X a).symm
  rw [equal, ideal_algebraic]

private def vanishing (x : X) : Ideal (D X) where
  carrier := {a | x ∉ a.val.1}
  lower' := fun a b hab hb ha => hb (hab.1 ha)
  nonempty' := ⟨⊥, by change x ∉ (⊥ : Opens X); simp⟩
  directed' := fun a ha b hb =>
    ⟨a ⊔ b, fun h => h.elim ha hb, le_sup_left, le_sup_right⟩

private lemma vanishing_proper (x : X) : vanishing X x ≠ ⊤ := by
  intro h
  have htop : (⊤ : D X) ∈ vanishing X x := by rw [h]; trivial
  exact htop (Set.mem_univ x)

private lemma exists_vanishing [CompactSpace X] (I : Ideal (D X)) (hI : I ≠ ⊤) :
    ∃ x : X, I ≤ vanishing X x := by
  classical
  by_contra! h
  have cover : (Set.univ : Set X) ⊆ ⋃ a : I, (a.val.val.1 : Set X) := by
    intro x _
    by_contra h'
    apply h x
    intro a ha hx
    exact h' (mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a : I => (a.val.val.1 : Set X)) (fun a => a.val.val.1.isOpen) cover
  let b : D X := t.sup Subtype.val
  have sup_in_ideal (s : Finset I) : s.sup Subtype.val ∈ I := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simpa only [Finset.sup_insert, ha] using sup_mem a.prop ih
  have hb : b ∈ I := sup_in_ideal t
  have hbtop : b.val.1 = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hmem, hx⟩ := mem_iUnion.mp ha
    have hle : a.val ≤ b := Finset.le_sup (f := Subtype.val) hmem
    exact hle.1 hx
  have htop : (⊤ : D X) ∈ I := clone_top X hbtop ▸ hb
  apply hI
  exact top_unique (fun a _ => I.lower le_top htop)

private lemma vanishing_order [T1Space X] {x y : X}
    (h : vanishing X x ≤ vanishing X y) : x = y := by
  let U : Opens X := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hmem : liftOpen X U ∈ vanishing X x := by
    exact fun h' => h' rfl
  by_contra hne
  exact h hmem (fun hy => hne hy.symm)

private lemma vanishing_maximal [CompactSpace X] [T1Space X] (x : X) :
    IsCoatom (vanishing X x) := by
  refine ⟨vanishing_proper X x, fun I hI => ?_⟩
  by_contra hproper
  obtain ⟨y, hy⟩ := exists_vanishing X I hproper
  have eq : x = y := vanishing_order X (hI.le.trans hy)
  subst y
  exact hI.not_ge hy

private def point [CompactSpace X] [T1Space X] (x : X) : MaxDSpectrum (Ideal (D X)) :=
  ⟨vanishing X x, d_eq_id X _, vanishing_proper X x,
    fun b _ hb => (vanishing_maximal X x).2 b hb⟩

private lemma point_bijective [CompactSpace X] [T1Space X] :
    Function.Bijective (point X) := by
  constructor
  · intro x y h
    exact vanishing_order X (le_of_eq (congrArg Subtype.val h))
  · intro p
    obtain ⟨x, hx⟩ := exists_vanishing X p.val p.prop.2.1
    refine ⟨x, Subtype.ext (le_antisymm ?_ hx)⟩
    by_contra hn
    have hlt : p.val < vanishing X x := lt_of_le_not_ge hx hn
    exact vanishing_proper X x (p.prop.2.2 _ (d_eq_id X _) hlt)

private lemma preimage_basic [CompactSpace X] [T1Space X] (I : Ideal (D X)) :
    point X ⁻¹' {p : MaxDSpectrum (Ideal (D X)) | ¬ I ≤ p.val} =
      ⋃ a : I, (a.val.val.1 : Set X) := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    by_contra! hn
    exact hx (fun a ha => hn ⟨a, ha⟩)
  · rintro ⟨a, ha⟩ hx
    exact hx a.prop ha

private def spectrumHomeomorph [CompactSpace X] [T1Space X] :
    X ≃ₜ MaxDSpectrum (Ideal (D X)) := by
  let e := Equiv.ofBijective (point X) (point_bijective X)
  refine e.toHomeomorphOfContinuousOpen ?_ ?_
  · change Continuous (point X)
    rw [continuous_generateFrom_iff]
    rintro _ ⟨I, rfl⟩
    rw [preimage_basic X]
    exact isOpen_iUnion (fun a => a.val.val.1.isOpen)
  · intro U hU
    let I := principal (liftOpen X ⟨U, hU⟩)
    have eq : e '' U = {p : MaxDSpectrum (Ideal (D X)) | ¬ I ≤ p.val} := by
      ext p
      obtain ⟨x, rfl⟩ := e.surjective p
      rw [Equiv.image_eq_preimage_symm, mem_preimage, e.symm_apply_apply]
      change x ∈ U ↔ ¬ I ≤ vanishing X x
      rw [principal_le_iff]
      exact not_not.symm
    rw [eq]
    exact isOpen_generateFrom_of_mem ⟨I, rfl⟩

end CloneLattice

end
end OMA.S_arxiv_2606_08547

open OMA.S_arxiv_2606_08547 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08547.main := by
  intro X _ _ _
  exact ⟨Order.Ideal (D X), idealFrame,
    ideal_algebraic, fun _ _ => compact_inf, ⟨spectrumHomeomorph X⟩⟩

