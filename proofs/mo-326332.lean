import OMAStatements.S_mo_326332
import Mathlib

open Set

private theorem disjointFamily {α : Type*} [DecidableEq α] (F : Set (Finset α))
    (hF : F.Infinite) (hf : ∀ a, {s ∈ F | a ∈ s}.Finite) :
    ∃ T ⊆ F, T.Infinite ∧ T.Pairwise (fun s t => Disjoint s t) := by
  let admissible : Set (Set (Finset α)) :=
    {T | T ⊆ F ∧ T.Pairwise (fun s t => Disjoint s t)}
  obtain ⟨T, hT⟩ := zorn_subset admissible (by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun t ht => subset_sUnion_of_mem ht⟩
    · intro s hs
      obtain ⟨t, ht, hs⟩ := mem_sUnion.mp hs
      exact (hc ht).1 hs
    · intro s hs t ht hst
      obtain ⟨a, ha, hs⟩ := mem_sUnion.mp hs
      obtain ⟨b, hb, ht⟩ := mem_sUnion.mp ht
      rcases chain.total ha hb with hab | hba
      · exact (hc hb).2 (hab hs) ht hst
      · exact (hc ha).2 hs (hba ht) hst)
  have hT₀ : T ∈ admissible := hT.prop
  refine ⟨T, hT₀.1, ?_, hT₀.2⟩
  intro hfin
  let U : Set α := ⋃ s ∈ T, (s : Set α)
  have hU : U.Finite := hfin.biUnion fun _ _ => Finset.finite_toSet _
  let forbidden : Set (Finset α) := ⋃ a ∈ U, {s ∈ F | a ∈ s}
  have hfor : forbidden.Finite := hU.biUnion fun a _ => hf a
  obtain ⟨s, hs, hex⟩ := (hF.sdiff (hfin.union hfor)).nonempty
  have hsT : s ∉ T := fun h => hex (Or.inl h)
  have hsd (t : Finset α) (ht : t ∈ T) : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro a ha hat
    exact hex (Or.inr (mem_iUnion₂.mpr ⟨a, mem_iUnion₂.mpr ⟨t, ht, hat⟩, hs, ha⟩))
  have hi : insert s T ∈ admissible := by
    refine ⟨insert_subset hs hT₀.1, ?_⟩
    exact pairwise_insert.mpr ⟨hT₀.2, fun t ht _ => ⟨hsd t ht, (hsd t ht).symm⟩⟩
  exact hsT (hT.le_of_ge hi (subset_insert _ _) (mem_insert _ _))

private theorem sunflower {α : Type*} [DecidableEq α] (k : ℕ) (F : Set (Finset α))
    (hF : F.Infinite) (hk : ∀ s ∈ F, s.card ≤ k) :
    ∃ T ⊆ F, T.Infinite ∧ ∃ r, T.Pairwise (fun s t => s ∩ t = r) := by
  induction k generalizing F with
  | zero =>
    have hsub : F ⊆ {∅} := fun s hs => by simpa using hk s hs
    exact (hF ((finite_singleton _).subset hsub)).elim
  | succ k ih =>
    by_cases h : ∃ a, {s ∈ F | a ∈ s}.Infinite
    · obtain ⟨a, ha⟩ := h
      let G : Set (Finset α) := {s ∈ F | a ∈ s}
      let remove : Finset α → Finset α := fun s => s.erase a
      have hinj : InjOn remove G := by
        intro x hx y hy he
        exact (Finset.insert_erase hx.2).symm.trans
          ((congrArg (insert a) he).trans (Finset.insert_erase hy.2))
      have hsmall (s : Finset α) (hs : s ∈ remove '' G) : s.card ≤ k := by
        obtain ⟨v, hv, rfl⟩ := hs
        have hv' := hk v hv.1
        dsimp [remove]
        rw [Finset.card_erase_of_mem hv.2]
        omega
      obtain ⟨T, hT, ht, r, hr⟩ := ih _ (ha.image hinj) hsmall
      let S := G ∩ remove ⁻¹' T
      have him : remove '' S = T := by
        ext s
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ht.2
        · intro hs
          obtain ⟨t, ht, rfl⟩ := hT hs
          exact ⟨t, ⟨ht, hs⟩, rfl⟩
      refine ⟨S, fun _ hs => hs.1.1, fun hfin => ht (him ▸ hfin.image _), insert a r, ?_⟩
      intro x hx y hy hxy
      have he := hr hx.2 hy.2 (fun he => hxy (hinj hx.1 hy.1 he))
      change x.erase a ∩ y.erase a = r at he
      rw [Finset.erase_inter, Finset.inter_erase] at he
      have hm : a ∈ x ∩ y := Finset.mem_inter.mpr ⟨hx.1.2, hy.1.2⟩
      simpa only [Finset.erase_idem, Finset.insert_erase hm] using congrArg (insert a) he
    · push Not at h
      obtain ⟨T, hT, ht, hd⟩ := disjointFamily F hF h
      exact ⟨T, hT, ht, ∅, fun x hx y hy hxy =>
        Finset.disjoint_iff_inter_eq_empty.mp (hd hx hy hxy)⟩

set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  classical
  intro P _ F k hF hx
  choose below hbelow hcard using hx
  let f : F → Finset P := fun x => below x x.2
  have hf (x : F) : (f x : Set P) = Iic (x : P) := hbelow x x.2
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h' : Iic (x : P) = Iic (y : P) := (hf x).symm.trans
      ((congrArg (fun s : Finset P => (s : Set P)) h).trans (hf y))
    exact Set.Iic_injective h'
  have hi : (Set.range f).Infinite := by
    have : Infinite F := Set.infinite_coe_iff.mpr hF
    exact Set.infinite_range_of_injective hinj
  obtain ⟨T, hT, ht, r, hr⟩ :=
    sunflower k (Set.range f) hi (by rintro _ ⟨x, rfl⟩; exact hcard x x.2)
  let S : Set F := f ⁻¹' T
  have him : f '' S = T := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hm
      obtain ⟨x, rfl⟩ := hT hm
      exact ⟨x, hm, rfl⟩
  have hs : S.Infinite := fun hfin => ht (him ▸ hfin.image _)
  have pairInf {x y : F} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      Iic ((x : P) ⊓ (y : P)) = (r : Set P) := by
    rw [← Iic_inter_Iic, ← hf x, ← hf y, ← Finset.coe_inter,
      hr hx hy (fun h => hne (hinj h))]
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨y, hy, hyne⟩ := (hs.sdiff (finite_singleton x)).nonempty
  refine ⟨Subtype.val '' S, by rintro _ ⟨z, _, rfl⟩; exact z.2,
    hs.image Subtype.val_injective.injOn, (x : P) ⊓ (y : P), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  apply Set.Iic_injective
  exact (pairInf hu hv (fun h => huv (congrArg Subtype.val h))).trans
    (pairInf hx hy (fun h => hyne h.symm)).symm
