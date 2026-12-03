import OMAStatements.S_mo_112058
import Mathlib

/-!
Proof of MathOverflow 112058: for a bipartite graph `G` with sides `A`, `B`,
`def'(G) = |B| - |A| + 2 def(G)`.

* `≥`: if `X ⊆ A` attains `def(G)`, deleting `Y = (A \ X) ∪ Γ(X)` leaves an edgeless graph on
  `X ∪ (B \ Γ(X))`, whose odd components are its vertices, giving the value `|B| - |A| + 2 def`.
* `≤`: Hall's theorem with `def(G)` dummy vertices gives a matching (an involution `q` of the
  vertices, adjacent to each moved vertex) with at most `|B| - |A| + 2 def` fixed points `U`.
  Every odd component of `G - X` contains a vertex of `U` or a vertex matched into `X`:
  otherwise `q` would be a fixed-point-free involution of the component, whose size would then
  be even. These witnesses are injective, so `odd(G - X) ≤ |U| + |X|`.
-/

open OMA.S_mo_112058

namespace OMA.P112058

open Classical

/-- In the edgeless graph every vertex is its own (odd) component. -/
lemma bot_oddComponents_ncard {T : Type*} [Finite T] :
    (⊥ : SimpleGraph T).oddComponents.ncard = Nat.card T := by
  have hsupp : ∀ c : (⊥ : SimpleGraph T).ConnectedComponent, ∃ v, c.supp = {v} := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    refine ⟨v, Set.ext fun w => ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_bot, Set.mem_singleton_iff]
  have hodd : (⊥ : SimpleGraph T).oddComponents = Set.univ := by
    ext c
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨v, hv⟩ := hsupp c
    rw [hv, Set.ncard_singleton]
    exact odd_one
  rw [hodd, Set.ncard_univ]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun v => (⊥ : SimpleGraph T).connectedComponentMk v) ⟨?_, ?_⟩)).symm
  · intro a b h
    exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
  · intro c
    exact SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c

variable {V : Type*} [Finite V] (G : SimpleGraph V)

lemma gam_subset {A B : Set V} (hbip : G.IsBipartiteWith A B) {X : Set V} (hX : X ⊆ A) :
    Gam G X ⊆ B := by
  rintro v ⟨x, hx, hxv⟩
  rcases hbip.mem_of_adj hxv with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h (Set.disjoint_left.mp hbip.disjoint (hX hx))

lemma card_sides {A B : Set V} (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) :
    A.ncard + B.ncard = Nat.card V := by
  rw [← Set.ncard_union_eq hbip.disjoint, hcov, Set.ncard_univ]

/-- The value `|B| - |A| + 2 (|X| - |Γ X|)` of `def'` is attained. -/
lemma lower {A B : Set V} (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    {X : Set V} (hX : X ⊆ A) :
    (B.ncard : ℤ) - A.ncard + 2 * ((X.ncard : ℤ) - (Gam G X).ncard) ∈ defVals' G := by
  set Y := (A \ X) ∪ Gam G X with hY
  refine ⟨Y, ?_⟩
  have hGB := gam_subset G hbip hX
  have hbot : G.induce Yᶜ = ⊥ := by
    ext ⟨v, hv⟩ ⟨w, hw⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.bot_adj,
      iff_false]
    intro hvw
    simp only [hY, Set.mem_compl_iff, Set.mem_union, Set.mem_diff, not_or, not_and,
      not_not] at hv hw
    rcases hbip.mem_of_adj hvw with ⟨hvA, _⟩ | ⟨_, hwA⟩
    · exact hw.2 ⟨v, hv.1 hvA, hvw⟩
    · exact hv.2 ⟨w, hw.1 hwA, hvw.symm⟩
  rw [hbot, bot_oddComponents_ncard, Nat.card_coe_set_eq]
  have hdisj : Disjoint (A \ X) (Gam G X) :=
    Set.disjoint_of_subset_left Set.diff_subset (Set.disjoint_of_subset_right hGB hbip.disjoint)
  have h1 : Y.ncard = (A \ X).ncard + (Gam G X).ncard := Set.ncard_union_eq hdisj
  have h2 : (A \ X).ncard + X.ncard = A.ncard := Set.ncard_diff_add_ncard_of_subset hX
  have h3 : Yᶜ.ncard + Y.ncard = Nat.card V := by
    rw [add_comm]; exact Set.ncard_add_ncard_compl Y
  have h4 := card_sides G hbip hcov
  omega

/-- `def'` is at most `|B| - |A| + 2 def`. -/
lemma upper {A B : Set V} (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) (d : ℤ)
    (hd : ∀ z ∈ defVals G A, z ≤ d) (X : Set V) :
    ((G.induce Xᶜ).oddComponents.ncard : ℤ) - X.ncard ≤ B.ncard - A.ncard + 2 * d := by
  haveI : Fintype V := Fintype.ofFinite V
  have hd0 : 0 ≤ d := hd 0 ⟨∅, Set.empty_subset _, by simp [Gam]⟩
  set D := d.toNat with hDdef
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd0
  -- Hall's theorem with `D` dummy vertices.
  let t : A → Finset (V ⊕ Fin D) := fun a =>
    (Finset.univ.filter (fun v => G.Adj a v)).map Function.Embedding.inl ∪
      Finset.univ.map Function.Embedding.inr
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    let N : Finset V := Finset.univ.filter (fun v => ∃ a ∈ s, G.Adj a v)
    have hsub : N.map (Function.Embedding.inl : V ↪ V ⊕ Fin D) ∪
        (Finset.univ : Finset (Fin D)).map Function.Embedding.inr ⊆ s.biUnion t := by
      intro x hx
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨a, ha, hav⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨a, ha, Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩))⟩
      · exact ⟨a0, ha0, Finset.mem_union_right _ hx⟩
    have hcard : (N.map (Function.Embedding.inl : V ↪ V ⊕ Fin D) ∪
        (Finset.univ : Finset (Fin D)).map Function.Embedding.inr).card = N.card + D := by
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
      exact Sum.inr_ne_inl h
    -- `|s| - |N| ≤ d` from the definition of `def`.
    have hX : ((s.map (Function.Embedding.subtype _) : Finset V) : Set V) ⊆ A := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact a.2
    have hz := hd _ ⟨_, hX, rfl⟩
    have hgam : Gam G ((s.map (Function.Embedding.subtype _) : Finset V) : Set V) = (N : Set V) := by
      ext v
      simp only [Gam, Set.mem_setOf_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coe_subtype, N, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, h⟩
      · rintro ⟨a, ha, h⟩; exact ⟨a, ⟨a, ha, rfl⟩, h⟩
    rw [hgam, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_map] at hz
    have := Finset.card_le_card hsub
    rw [hcard] at this
    omega
  obtain ⟨f, hfinj, hft⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfA : ∀ (a : A) (w : V), f a = Sum.inl w → G.Adj a w ∧ w ∈ B ∧ w ∉ A := by
    intro a w h
    have hm := hft a
    rw [h] at hm
    simp only [t, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
      exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hm
    rcases hbip.mem_of_adj hm with ⟨_, hw⟩ | ⟨ha, _⟩
    · exact ⟨hm, hw, fun hwA => Set.disjoint_left.mp hbip.disjoint hwA hw⟩
    · exact absurd ha (Set.disjoint_left.mp hbip.disjoint a.2)
  -- The matching as an involution `q`.
  let q : V → V := fun v =>
    if hv : v ∈ A then Sum.elim (fun w => w) (fun _ => v) (f ⟨v, hv⟩)
    else if h : ∃ a : A, f a = Sum.inl v then ((Classical.choose h : A) : V) else v
  have hq_inl : ∀ (a : A) (w : V), f a = Sum.inl w → q a = w ∧ q w = a := by
    intro a w h
    have hw := hfA a w h
    constructor
    · simp only [q, dif_pos a.2]
      rw [show (⟨(a : V), a.2⟩ : A) = a from rfl, h]
      rfl
    · have hex : ∃ a' : A, f a' = Sum.inl w := ⟨a, h⟩
      simp only [q, dif_neg hw.2.2, dif_pos hex]
      have := Classical.choose_spec hex
      exact congrArg Subtype.val (hfinj (this.trans h.symm))
  have hq_inv : ∀ v, q (q v) = v := by
    intro v
    by_cases hv : v ∈ A
    · rcases hfv : f ⟨v, hv⟩ with w | i
      · rw [(hq_inl ⟨v, hv⟩ w hfv).1]
        exact (hq_inl ⟨v, hv⟩ w hfv).2
      · have : q v = v := by simp only [q, dif_pos hv, hfv]; rfl
        rw [this, this]
    · by_cases hex : ∃ a : A, f a = Sum.inl v
      · obtain ⟨a, ha⟩ := hex
        rw [(hq_inl a v ha).2, (hq_inl a v ha).1]
      · have : q v = v := by simp only [q, dif_neg hv, dif_neg hex]
        rw [this, this]
  have hq_adj : ∀ v, q v ≠ v → G.Adj v (q v) := by
    intro v hne
    by_cases hv : v ∈ A
    · rcases hfv : f ⟨v, hv⟩ with w | i
      · rw [(hq_inl ⟨v, hv⟩ w hfv).1]; exact (hfA ⟨v, hv⟩ w hfv).1
      · exact absurd (by simp only [q, dif_pos hv, hfv]; rfl) hne
    · by_cases hex : ∃ a : A, f a = Sum.inl v
      · obtain ⟨a, ha⟩ := hex
        rw [(hq_inl a v ha).2]
        exact (hfA a v ha).1.symm
      · exact absurd (by simp only [q, dif_neg hv, dif_neg hex]) hne
  have hq_inj : Function.Injective q := fun x y h => by rw [← hq_inv x, h, hq_inv y]
  -- The unmatched vertices and their number.
  set U : Set V := {v | q v = v} with hUdef
  have hUcard : (U.ncard : ℤ) ≤ B.ncard - A.ncard + 2 * D := by
    let UA : Set V := {v | ∃ hv : v ∈ A, ∃ i, f ⟨v, hv⟩ = Sum.inr i}
    let MA : Set V := {v | ∃ hv : v ∈ A, ∃ w, f ⟨v, hv⟩ = Sum.inl w}
    let MB : Set V := {w | ∃ a : A, f a = Sum.inl w}
    have hAsplit : A = MA ∪ UA := by
      ext v
      simp only [MA, UA, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hv
        rcases hfv : f ⟨v, hv⟩ with w | i
        · exact Or.inl ⟨hv, w, hfv⟩
        · exact Or.inr ⟨hv, i, hfv⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hMAUA : Disjoint MA UA := by
      rw [Set.disjoint_left]
      rintro v ⟨hv, w, hw⟩ ⟨hv', i, hi⟩
      rw [hw] at hi
      exact Sum.inl_ne_inr hi
    have hMBsub : MB ⊆ B := by
      rintro w ⟨a, ha⟩; exact (hfA a w ha).2.1
    have hMB : q '' MA = MB := by
      ext w
      simp only [MA, MB, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨v, ⟨hv, w', hw'⟩, rfl⟩
        exact ⟨⟨v, hv⟩, by rw [(hq_inl ⟨v, hv⟩ w' hw').1]; exact hw'⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, ⟨a.2, w, ha⟩, (hq_inl a w ha).1⟩
    have hMBcard : MB.ncard = MA.ncard := by
      rw [← hMB]; exact Set.ncard_image_of_injective _ hq_inj
    have hUeq : U = UA ∪ (B \ MB) := by
      ext v
      simp only [hUdef, UA, MB, Set.mem_setOf_eq, Set.mem_union, Set.mem_diff, not_exists]
      constructor
      · intro hqv
        by_cases hv : v ∈ A
        · rcases hfv : f ⟨v, hv⟩ with w | i
          · have h1 := (hq_inl ⟨v, hv⟩ w hfv).1
            have h2 := (hfA ⟨v, hv⟩ w hfv).2.2
            have hwv : w = v := h1.symm.trans hqv
            exact absurd (by rw [hwv]; exact hv) h2
          · exact Or.inl ⟨hv, i, hfv⟩
        · right
          refine ⟨?_, fun a ha => ?_⟩
          · have := Set.mem_univ v
            rw [← hcov] at this
            exact this.resolve_left hv
          · have h1 := (hq_inl a v ha).2
            rw [hqv] at h1
            exact hv (h1 ▸ a.2)
      · rintro (⟨hv, i, hi⟩ | ⟨hvB, hno⟩)
        · simp only [q, dif_pos hv, hi]; rfl
        · have hvA : v ∉ A := fun hvA => Set.disjoint_left.mp hbip.disjoint hvA hvB
          have hex : ¬ ∃ a : A, f a = Sum.inl v := fun ⟨a, ha⟩ => hno a ha
          simp only [q, dif_neg hvA, dif_neg hex]
    have hUAsub : UA ⊆ A := fun v ⟨hv, _⟩ => hv
    have hUAcard : UA.ncard ≤ D := by
      let g : V → V ⊕ Fin D := fun v => if hv : v ∈ A then f ⟨v, hv⟩ else Sum.inl v
      have hinj : Set.InjOn g UA := by
        rintro x ⟨hx, _⟩ y ⟨hy, _⟩ hxy
        simp only [g, dif_pos hx, dif_pos hy] at hxy
        exact congrArg Subtype.val (hfinj hxy)
      have hmaps : Set.MapsTo g UA (Set.range Sum.inr) := by
        rintro x ⟨hx, i, hi⟩
        exact ⟨i, by simp only [g, dif_pos hx, hi]⟩
      have := Set.ncard_le_ncard_of_injOn g hmaps hinj (Set.toFinite _)
      rw [show (Set.range (Sum.inr : Fin D → V ⊕ Fin D)).ncard = D by
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]] at this
      exact this
    have hdisj2 : Disjoint UA (B \ MB) :=
      Set.disjoint_of_subset_left hUAsub
        (Set.disjoint_of_subset_right Set.diff_subset hbip.disjoint)
    have e1 : U.ncard = UA.ncard + (B \ MB).ncard := by rw [hUeq]; exact Set.ncard_union_eq hdisj2
    have e2 : (B \ MB).ncard + MB.ncard = B.ncard := Set.ncard_diff_add_ncard_of_subset hMBsub
    have e3 : A.ncard = MA.ncard + UA.ncard := by
      rw [hAsplit]; exact Set.ncard_union_eq hMAUA
    omega
  -- Witnesses for odd components.
  set H := G.induce Xᶜ with hH
  have hwit : ∀ c ∈ H.oddComponents, ∃ v : (Xᶜ : Set V), v ∈ c.supp ∧
      ((v : V) ∈ U ∨ q v ∈ X) := by
    intro c hc
    by_contra hcon
    push_neg at hcon
    -- `q` restricts to a fixed-point-free involution of `c.supp`.
    have hstay : ∀ v : (Xᶜ : Set V), v ∈ c.supp → q v ∈ (Xᶜ : Set V) := fun v hv =>
      (hcon v hv).2
    let σ : Function.End c.supp := fun v => ⟨⟨q v.1, hstay v.1 v.2⟩, by
      have hne : q (v.1 : V) ≠ v.1 := (hcon v.1 v.2).1
      have hadj : H.Adj v.1 ⟨q v.1, hstay v.1 v.2⟩ := by
        simp only [hH, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
        exact hq_adj _ hne
      have hv := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hv⟩
    have hσ2 : σ ^ 2 ^ 1 = 1 := by
      funext v
      apply Subtype.ext; apply Subtype.ext
      show q (q v.1) = v.1
      exact hq_inv _
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hσ2
    have hfix : Fintype.card (Function.fixedPoints σ) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨v, hv⟩ => (hcon v.1 v.2).1 ?_⟩
      have := congrArg (fun x : c.supp => ((x.1 : (Xᶜ : Set V)) : V)) hv
      exact this
    rw [hfix] at hmod
    have hodd : Odd c.supp.ncard := hc
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hodd
    have := Nat.odd_iff.mp hodd
    have h0 := hmod
    unfold Nat.ModEq at h0
    omega
  rcases isEmpty_or_nonempty (Xᶜ : Set V) with hE | hNE
  · have hempty : H.oddComponents = ∅ := by
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact SimpleGraph.ConnectedComponent.ind (β := fun _ => False) (fun v => hE.false v) c
    rw [hempty, Set.ncard_empty]
    omega
  choose! wv hwv using hwit
  let w : H.ConnectedComponent → V := fun c => if (wv c : V) ∈ U then wv c else q (wv c)
  have hmaps : Set.MapsTo w H.oddComponents (U ∪ X) := by
    intro c hc
    obtain ⟨_, h⟩ := hwv c hc
    simp only [w]
    split_ifs with hu
    · exact Or.inl hu
    · exact Or.inr (h.resolve_left hu)
  have hinj : Set.InjOn w H.oddComponents := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨hs1, h1⟩ := hwv c1 hc1
    obtain ⟨hs2, h2⟩ := hwv c2 hc2
    have key : wv c1 = wv c2 → c1 = c2 := by
      intro hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hs1 hs2
      rw [← hs1, ← hs2, hv]
    simp only [w] at heq
    split_ifs at heq with hu1 hu2 hu2
    · exact key (Subtype.ext heq)
    · exact absurd (heq ▸ (wv c1).2) (fun h => h (h2.resolve_left hu2))
    · exact absurd (heq.symm ▸ (wv c2).2) (fun h => h (h1.resolve_left hu1))
    · exact key (Subtype.ext (hq_inj heq))
  have hle := Set.ncard_le_ncard_of_injOn w hmaps hinj (Set.toFinite _)
  have hunion := Set.ncard_union_le U X
  omega

end OMA.P112058

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ G A B hbip hcov d d' hd hd'
  obtain ⟨X, hXA, hdX⟩ := hd.1
  obtain ⟨Y, hdY⟩ := hd'.1
  apply le_antisymm
  · rw [hdY]
    exact OMA.P112058.upper G hbip hcov d (fun z hz => hd.2 hz) Y
  · rw [hdX]
    exact hd'.2 (OMA.P112058.lower G hbip hcov hXA)
