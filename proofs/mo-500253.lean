import OMAStatements.S_mo_500253
import Mathlib

-- Problem: mo-500253
-- Upstream: https://mathoverflow.net/questions/500253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set Cardinal Order
universe u


namespace OMA.Aux_mo_500253

open S_mo_500253

private theorem idxCard (C : Cardinal.{u}) : #(Idx C) = C :=
  (Cardinal.mk_toType C.ord).trans (Cardinal.card_ord C)

private theorem initialSegmentCard {C : Cardinal.{u}} (i : Idx C) : #(Iio i) < C := by
  have h : (#(Idx C)).ord = Ordinal.type ((· < ·) : Idx C → Idx C → Prop) := by
    rw [idxCard, Ordinal.type_toType]
  simpa only [idxCard] using Cardinal.mk_Iio_lt i h

private theorem idxNonempty {C : Cardinal.{u}} (h : ℵ₀ ≤ C) : Nonempty (Idx C) :=
  Cardinal.mk_ne_zero_iff.mp (by rw [idxCard]; exact (aleph0_pos.trans_le h).ne')

private theorem leastExists {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (hs : s.Nonempty) : ∃ a, IsLeast s a := by
  let wf : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
  exact ⟨wf.min s hs, wf.min_mem s hs, fun _ hx => le_of_not_gt (wf.not_lt_min s hx)⟩

private theorem rangeBound {α β : Type u} [LinearOrder α] {f : β → α}
    (h : #β < Order.cof α) : BddAbove (range f) :=
  BddAbove.of_not_isCofinal fun hf => (cof_le hf).not_gt (mk_range_le.trans_lt h)

private theorem tailClub {α : Type*} [LinearOrder α] (a : α) : IsClub (Ici a) := by
  refine ⟨?_, fun b => ⟨max a b, le_max_left _ _, le_max_right _ _⟩⟩
  intro s hs hn _ b hb
  obtain ⟨x, hx⟩ := hn
  exact le_trans (hs hx) (hb.1 hx)

private theorem omegaStationary {L : Cardinal.{u}}
    (h : ℵ₀ < Order.cof (Idx (succ L))) [Nonempty (Idx (succ L))]
    [NoMaxOrder (Idx (succ L))] : IsStationary (omegaPoints L) := by
  classical
  let α := Idx (succ L)
  let : OrderBot α := WellFoundedLT.toOrderBot α
  let : ConditionallyCompleteLinearOrderBot α :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot α
  intro s hs
  have hex (b : α) : ∃ x ∈ s, b < x := by
    obtain ⟨c, hc⟩ := exists_gt b
    obtain ⟨x, hx, hcx⟩ := hs.isCofinal c
    exact ⟨x, hx, hc.trans_le hcx⟩
  choose f hfs hlt using hex
  let g : ℕ → α := Nat.rec (f ⊥) fun _ x => f x
  have hgs (n : ℕ) : g n ∈ s := by cases n <;> apply hfs
  have hgg (n : ℕ) : g n < g (n + 1) := hlt (g n)
  have hg : BddAbove (range g) := BddAbove.of_not_isCofinal fun hc =>
    (cof_le hc).not_gt ((le_aleph0_iff_set_countable.mpr (countable_range g)).trans_lt h)
  let x := sSup (range g)
  have hx : IsLUB (range g) x := isLUB_csSup (range_nonempty g) hg
  have hgx (n : ℕ) : g n < x := (hgg n).trans_le (hx.1 (mem_range_self (n + 1)))
  let seq (n : ℕ) : Iio x := ⟨g n, hgx n⟩
  have hseq (y : Iio x) : ∃ n, y < seq n := by
    by_contra hn
    push Not at hn
    have hy : (y : α) ∈ upperBounds (range g) := by
      rintro _ ⟨n, rfl⟩
      exact hn n
    exact y.2.not_ge (hx.2 hy)
  have : Nonempty (Iio x) := ⟨seq 0⟩
  have : NoMaxOrder (Iio x) := ⟨fun y => by
    obtain ⟨n, hn⟩ := hseq y
    exact ⟨seq n, hn⟩⟩
  refine ⟨x, le_antisymm ?_ aleph0_le_cof, hs.isLUB_mem ?_ (range_nonempty g) hx⟩
  · have hc : IsCofinal (range seq) := fun y => by
      obtain ⟨n, hn⟩ := hseq y
      exact ⟨seq n, mem_range_self n, hn.le⟩
    exact (cof_le hc).trans (le_aleph0_iff_set_countable.mpr (countable_range seq))
  · rintro _ ⟨n, rfl⟩
    exact hgs n

private theorem cofinalRow {L : Cardinal.{u}} (e : Matrix L)
    (hω : ℵ₀ < Order.cof (Idx (succ L))) (hL : #(Idx L) < Order.cof (Idx (succ L)))
    [Nonempty (Idx (succ L))] [NoMaxOrder (Idx (succ L))] :
    ∃ r, IsCofinal (good e r) := by
  classical
  have hcol (a : Idx (succ L)) : ∃ r, a ∈ good e r := by
    obtain ⟨b, hab⟩ := exists_gt a
    have hunion : (⋃ r, cell e r a) = omegaPoints L ∩ Ioi a := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Ioi, cell, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hx, hax, _⟩
        exact ⟨hx, hax⟩
      · rintro ⟨hx, hax⟩
        exact ⟨_, hx, hax, rfl⟩
    apply (isStationary_iUnion_iff (f := fun r => cell e r a) hω.ne' (by simpa using hL)).mp
    rw [hunion]
    intro t ht
    obtain ⟨x, hx, hxb, hxt⟩ :=
      omegaStationary (L := L) hω ((tailClub b).inter hω.ne' ht)
    exact ⟨x, ⟨hx, hab.trans_le hxb⟩, hxt⟩
  by_contra hn
  push Not at hn
  have hb (r : Idx L) : ∃ b, ∀ a ∈ good e r, a ≤ b :=
    BddAbove.of_not_isCofinal (hn r)
  choose bound hbound using hb
  obtain ⟨b, hb⟩ := rangeBound (f := bound) hL
  obtain ⟨a, hba⟩ := exists_gt b
  obtain ⟨r, hr⟩ := hcol a
  exact hba.not_ge ((hbound r a hr).trans (hb (mem_range_self r)))

private theorem chooseColumns {K L : Cardinal.{u}} {s : Set (Idx (succ L))}
    (hs : IsCofinal s) [NoMaxOrder (Idx (succ L))]
    (hcof : K ≤ Order.cof (Idx (succ L))) :
    ∃ a : Idx K → Idx (succ L), ∀ i, IsLeast {b | b ∈ s ∧ ∀ j < i, a j < b} (a i) := by
  classical
  let α := Idx K
  let β := Idx (succ L)
  have hex (i : α) (f : ∀ j : α, j < i → β) :
      ∃ b : β, IsLeast {b | b ∈ s ∧ ∀ j : α, ∀ hj : j < i, f j hj < b} b := by
    have hsmall : #(Iio i) < Order.cof β := (initialSegmentCard i).trans_le hcof
    obtain ⟨c, hc⟩ := rangeBound (f := fun j : Iio i => f j j.2) hsmall
    obtain ⟨d, hcd⟩ := exists_gt c
    obtain ⟨b, hbs, hdb⟩ := hs d
    exact leastExists ⟨b, hbs, fun j hj => (hc (mem_range_self ⟨j, hj⟩)).trans_lt
      (hcd.trans_le hdb)⟩
  let step (i : α) (f : ∀ j : α, j < i → β) : β := Classical.choose (hex i f)
  let wf : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
  let a : α → β := wf.fix step
  refine ⟨a, fun i => ?_⟩
  have ha : a i = step i (fun j _ => a j) := wf.fix_eq step i
  rw [ha]
  exact Classical.choose_spec (hex i (fun j _ => a j))

private theorem partition {K L : Cardinal.{u}} (e : Matrix L) (r : Idx L)
    (a : Idx K → Idx (succ L)) (z : Idx K) (ha : StrictMono a)
    (hgood : ∀ i, a i ∈ good e r) :
    (∀ i, IsStationary (part e r a z i)) ∧
      Pairwise (fun i j => Disjoint (part e r a z i) (part e r a z j)) ∧
      (⋃ i, part e r a z i) = omegaPoints L := by
  classical
  refine ⟨fun i => (hgood i : IsStationary (cell e r (a i))).mono subset_union_left, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases hxi with hi | ⟨hiz, _, hresti⟩ <;> rcases hxj with hj | ⟨hjz, _, hrestj⟩
    · obtain ⟨_, hai, ei⟩ := hi
      obtain ⟨_, haj, ej⟩ := hj
      exact hij (ha.injective (congrArg Subtype.val ((e x).injective (ei.trans ej.symm))))
    · exact hrestj i hi
    · exact hresti j hj
    · exact hij (hiz.trans hjz.symm)
  · ext x
    rw [mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi | ⟨_, hx, _⟩⟩
      · exact hi.1
      · exact hx
    · intro hx
      by_cases h : ∃ i, x ∈ cell e r (a i)
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, Or.inl hi⟩
      · exact ⟨z, Or.inr ⟨rfl, hx, fun i hi => h ⟨i, hi⟩⟩⟩

end OMA.Aux_mo_500253

theorem OMA.solution : type_of% @OMA.S_mo_500253.main := by
  classical
  intro K L hK hKL
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have hL : ℵ₀ ≤ L := hK.trans hKL
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have hcof : Order.cof (Idx (succ L)) = succ L :=
    (Ordinal.cof_toType (succ L).ord).trans (isRegular_succ hL).cof_ord
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have hω : ℵ₀ < Order.cof (Idx (succ L)) := by rw [hcof]; exact hL.trans_lt (lt_succ L)
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have : Nonempty (Idx (succ L)) := idxNonempty (hL.trans (le_succ L))
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have : NoMaxOrder (Idx (succ L)) :=
    (noTopOrder_iff_noMaxOrder _).mp (one_lt_cof_iff.mp (one_lt_aleph0.trans hω))
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have hMatrix : Nonempty (Matrix L) := by
    refine ⟨fun x => Classical.choice ((Cardinal.le_def _ _).mp ?_)⟩
    rw [idxCard]
    exact lt_succ_iff.mp (initialSegmentCard x)
  refine ⟨hMatrix, fun e => ?_⟩
  open OMA.S_mo_500253 OMA.Aux_mo_500253 in
  have hrows : {r | IsCofinal (good e r)}.Nonempty := by
    apply cofinalRow e hω
    rw [idxCard, hcof]
    exact lt_succ L
  obtain ⟨r, hr⟩ := OMA.Aux_mo_500253.leastExists hrows
  obtain ⟨a, ha⟩ := OMA.Aux_mo_500253.chooseColumns (K := K) hr.1 (by rw [hcof]; exact hKL.trans (le_succ L))
  have : Nonempty (OMA.S_mo_500253.Idx K) := OMA.Aux_mo_500253.idxNonempty hK
  obtain ⟨z, hz⟩ := OMA.Aux_mo_500253.leastExists (univ_nonempty (α := OMA.S_mo_500253.Idx K))
  refine ⟨r, a, z, hr, ha, hz, ?_⟩
  exact OMA.Aux_mo_500253.partition e r a z (fun _ j hj => (ha j).1.2 _ hj)
    (fun i => (ha i).1.1)
