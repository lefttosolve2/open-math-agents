import OMAStatements.S_arxiv_1809_03717

open Set Function

namespace OMA.DirectionalRecurrence

open OMA.S_arxiv_1809_03717 (UniformlyRecurrent)

theorem mem_iterates_closure {α : Type*} [TopologicalSpace α] (f : α → α) (x : α) :
    x ∈ closure (range fun n : ℕ => f^[n] x) :=
  subset_closure ⟨0, rfl⟩

theorem mapsTo_iterates_closure {α : Type*} [TopologicalSpace α] {f : α → α}
    (hf : Continuous f) (x : α) :
    MapsTo f (closure (range fun n : ℕ => f^[n] x))
      (closure (range fun n : ℕ => f^[n] x)) := by
  apply MapsTo.closure _ hf
  rintro _ ⟨n, rfl⟩
  exact ⟨n.succ, iterate_succ_apply' f n x⟩

theorem iterates_closure_subset {α : Type*} [TopologicalSpace α] {f : α → α}
    {s : Set α} (hs : IsClosed s) (hi : MapsTo f s s) {x : α} (hx : x ∈ s) :
    closure (range fun n : ℕ => f^[n] x) ⊆ s := by
  apply closure_minimal _ hs
  rintro _ ⟨n, rfl⟩
  exact hi.iterate n hx

theorem exists_minimal_invariant {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {f : α → α} {s : Set α} (hs : IsClosed s) (hne : s.Nonempty) (hi : MapsTo f s s) :
    ∃ m, Minimal (fun t : Set α => IsClosed t ∧ t.Nonempty ∧ MapsTo f t t) m ∧ m ⊆ s := by
  let family : Set (Set α) := {t | IsClosed t ∧ t.Nonempty ∧ MapsTo f t t}
  have lowerBound : ∀ chain ⊆ family, IsChain (· ⊆ ·) chain → chain.Nonempty →
      ∃ t ∈ family, ∀ u ∈ chain, t ⊆ u := by
    intro chain hfamily hchain hneChain
    have : Nonempty chain := hneChain.to_subtype
    have hreverse : IsChain (· ⊇ ·) chain := hchain.symm
    have hclosed : ∀ t ∈ chain, IsClosed t := fun _ ht => (hfamily ht).1
    refine ⟨⋂₀ chain, ⟨isClosed_sInter hclosed, ?_, ?_⟩, fun t ht => sInter_subset_of_mem ht⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hreverse.directedOn (fun _ ht => (hfamily ht).2.1)
        (fun t ht => (hclosed t ht).isCompact) hclosed
    · intro x hx
      exact mem_sInter.mpr fun t ht => (hfamily ht).2.2 (mem_sInter.mp hx t ht)
  obtain ⟨m, hms, hm⟩ := zorn_superset_nonempty family lowerBound s ⟨hs, hne, hi⟩
  exact ⟨m, hm, hms⟩

theorem exists_open_singleton {α : Type*} [TopologicalSpace α] [T1Space α]
    [BaireSpace α] [Countable α] [Nonempty α] : ∃ z : α, IsOpen ({z} : Set α) := by
  by_contra! h
  have hd : Dense (⋂ z : α, ({z}ᶜ : Set α)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun z => dense_compl_singleton_iff_not_open.mpr (h z))
  obtain ⟨z, hz⟩ := hd.nonempty
  exact (mem_iInter.mp hz z) (mem_singleton z)

theorem common_period {α : Type*} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    {f : α → α} (hf : Continuous f) {s : Set α} (hs : IsClosed s) (hne : s.Nonempty)
    (hi : MapsTo f s s) (hc : s.Countable)
    (horbit : ∀ z ∈ s, closure (range fun n : ℕ => f^[n] z) = s) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, f^[n] x = x := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  have : Countable s := hc.to_subtype
  have : Nonempty s := hne.to_subtype
  obtain ⟨z, hz⟩ := exists_open_singleton (α := s)
  obtain ⟨U, hU, hUeq⟩ := (isOpen_induced_iff (f := (Subtype.val : s → α))).mp hz
  have hzU : (z : α) ∈ U := by
    change z ∈ Subtype.val ⁻¹' U
    rw [hUeq]
    exact mem_singleton z
  have hzTail : (z : α) ∈ closure (range fun n : ℕ => f^[n] (f (z : α))) := by
    rw [horbit _ (hi z.property)]
    exact z.property
  obtain ⟨_, hw, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hzTail U hU hzU
  let w : s := ⟨f^[n] (f (z : α)), hi.iterate n (hi z.property)⟩
  have hwz : w = z := by
    apply mem_singleton_iff.mp
    rw [← hUeq]
    exact hw
  have hperiod : IsPeriodicPt f n.succ (z : α) :=
    (iterate_succ_apply f n (z : α)).trans (congrArg Subtype.val hwz)
  have hfixed : s ⊆ fixedPoints (f^[n.succ]) := by
    rw [← horbit _ z.property]
    apply closure_minimal _ (isClosed_fixedPoints (hf.iterate n.succ))
    rintro _ ⟨k, rfl⟩
    exact hperiod.apply_iterate k
  exact ⟨n.succ, Nat.succ_pos _, fun _ hx => hfixed hx⟩

theorem lift {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [T2Space α] [T2Space β] {f : α → α} {g : β → β}
    (hf : Continuous f) (hg : Continuous g) {φ : α → β} (hφ : Continuous φ)
    (hsurj : Surjective φ) (hcomm : Semiconj φ f g) {y : β} (hy : UniformlyRecurrent g y) :
    ∃ x, φ x = y ∧ UniformlyRecurrent f x ∧
      (Countable α → ∃ n : ℕ, 0 < n ∧ f^[n] x = x) := by
  let base := closure (range fun n : ℕ => g^[n] y)
  have hyBase : y ∈ base := mem_iterates_closure g y
  have hpre : (φ ⁻¹' base).Nonempty := by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, by simpa only [mem_preimage, hx] using hyBase⟩
  have hpreInv : MapsTo f (φ ⁻¹' base) (φ ⁻¹' base) := by
    intro x hx
    change φ (f x) ∈ base
    rw [hcomm x]
    exact mapsTo_iterates_closure hg y hx
  obtain ⟨m, hm, hmPre⟩ := exists_minimal_invariant
    (isClosed_closure.preimage hφ) hpre hpreInv
  obtain ⟨hmClosed, hmNonempty, hmInv⟩ := hm.prop
  have hOrbit : ∀ z ∈ m, closure (range fun n : ℕ => f^[n] z) = m := by
    intro z hz
    apply hm.eq_of_subset _ (iterates_closure_subset hmClosed hmInv hz)
    exact ⟨isClosed_closure, ⟨z, mem_iterates_closure f z⟩, mapsTo_iterates_closure hf z⟩
  have hImageInv : MapsTo g (φ '' m) (φ '' m) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hmInv hx, hcomm x⟩
  have hBaseImage : base ⊆ φ '' m := by
    obtain ⟨z, hz⟩ := hmNonempty
    change closure (range fun n : ℕ => g^[n] y) ⊆ φ '' m
    rw [← hy (φ z) (hmPre hz)]
    exact iterates_closure_subset (hmClosed.isCompact.image hφ).isClosed hImageInv
      (mem_image_of_mem φ hz)
  obtain ⟨x, hx, hxy⟩ := hBaseImage hyBase
  refine ⟨x, hxy, ?_, ?_⟩
  · intro w hw
    rw [hOrbit x hx] at hw ⊢
    exact hOrbit w hw
  · intro hcount
    obtain ⟨n, hn, hfix⟩ := common_period hf hmClosed hmNonempty hmInv
      ((countable_univ_iff.mpr hcount).mono (subset_univ m)) hOrbit
    exact ⟨n, hn, hfix x hx⟩

theorem continuous_shiftOn {d : ℕ} {A : Type*} [TopologicalSpace A]
    (X : Set ((Fin d → ℤ) → A)) (hX : ∀ v, MapsTo (OMA.S_arxiv_1809_03717.shift v) X X)
    (v : Fin d → ℤ) : Continuous (OMA.S_arxiv_1809_03717.shiftOn X hX v) := by
  have h : Continuous (OMA.S_arxiv_1809_03717.shift v : ((Fin d → ℤ) → A) → _) :=
    continuous_pi fun p => continuous_apply (p + v)
  exact (h.comp continuous_subtype_val).subtype_mk fun x => hX v x.property

end OMA.DirectionalRecurrence

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXClosed _ hX hY φ hφ hsurj hcomm v y hy
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXClosed.isCompact
  obtain ⟨x, hxy, hx, hp⟩ := OMA.DirectionalRecurrence.lift
    (OMA.DirectionalRecurrence.continuous_shiftOn X hX v)
    (OMA.DirectionalRecurrence.continuous_shiftOn Y hY v) hφ hsurj (hcomm v) hy
  exact ⟨x, hxy, hx, fun hcount => hp hcount.to_subtype⟩
