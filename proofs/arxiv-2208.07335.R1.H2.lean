import OMAReductions.R_arxiv_2208_07335_R1

/-!
Credit to @dywsy21.

We prove the nonadjacent case of Theorem 2.5 of Rolek, Song and Thomas,
Properties of 8-contraction-critical graphs with no K7 minor, arXiv:2208.07335.

Let u and v have degree eight. Following Section 2 of that paper, we partition
each neighbourhood into two four-cliques. The final argument uses a packing
of disjoint paths. Write A and B for the two cliques at u and let C consist
of v and one of the two cliques at v. Suppose C meets A ∪ B in r ≤ 3 vertices.
Use those r vertices as singleton branches and remove them along with u.
There are 2(6 - r) + 1 terminals left, in three disjoint cliques. A counting
argument using connectivity and minimum degree gives 6 - r disjoint connected
sets meeting two different cliques each. Every pair of the six branches now
meets a common clique, and each branch sees u. This gives a K7 minor.

Consequently both four-cliques at v lie inside the neighbourhood of u.
After deleting v we can copy the colour of u onto v, contradicting criticality.

The proof is organised as follows.
* Gallai and Paths derive the path-packing bound from Tutte's theorem,
  following Schrijver, A short proof of Mader's S-paths theorem (2001).
* Toll and Link establish its hypotheses for the two- and three-class cases.
* Branches constructs the minors and proves the neighbourhood inclusion.
* Seven proves the connectivity needed above by gluing colourings across cuts.
* LocalEight gives the local four-clique decomposition using Kempe chains.
-/

open OMA.S_arxiv_2208_07335
open SimpleGraph

namespace DegreeEight

variable {V : Type} {G : SimpleGraph V}

/-- Deleting fewer than k vertices leaves a connected induced subgraph. -/
def Robust (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected

/-- Each of the k disjoint connected sets contains two related vertices. -/
def Packing (G : SimpleGraph V) (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V,
    (∀ i, (G.induce (P i)).Connected ∧ ∃ x ∈ P i, ∃ y ∈ P i, R x y) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j))

/-- Charge one unit per deleted vertex and one per pair of exposed vertices
in each part indexed by f. -/
noncomputable def cost [Fintype V] (W T : Set V) (f : V → V) : ℕ :=
  W.ncard + ∑ i : V, {x | x ∉ W ∧ x ∈ T ∧ f x = i}.ncard / 2

namespace Gallai

-- Gallai's theorem via the doubled graph in Schrijver, A short proof of
-- Mader's S-paths theorem, Part I. Universal vertices let us use Tutte's theorem.

abbrev Slot (T : Set V) := V ⊕ ↥Tᶜ
abbrev Aug (T : Set V) (d : ℕ) := Slot T ⊕ Fin d

def proj {T : Set V} : Slot T → V
  | .inl x => x
  | .inr x => x.val

def copies (T : Set V) (d : ℕ) (P : Set V) : Set (Aug T d) :=
  Sum.inl '' ((proj (T := T)) ⁻¹' P)

lemma ncard_copies [Finite V] (T : Set V) (d : ℕ) (P : Set V) :
    (copies T d P).ncard + (P ∩ T).ncard = 2 * P.ncard := by
  let S : Set ↥Tᶜ := Subtype.val ⁻¹' P
  have hS : Subtype.val '' S = P \ T := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ And.intro (show y.val ∈ P from hy) (show y.val ∉ T from y.prop),
      fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩
  have hP : (proj (T := T)) ⁻¹' P = Sum.inl '' P ∪ Sum.inr '' S := by
    ext a
    cases a <;> simp [proj, S]
  rw [copies, Set.ncard_image_of_injective _ Sum.inl_injective, hP,
    Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    ← Set.ncard_image_of_injective S Subtype.val_injective, hS]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard P T
  omega

def enlarged (G : SimpleGraph V) (T : Set V) (d : ℕ) : SimpleGraph (Aug T d) where
  Adj x y := x ≠ y ∧ match x, y with
    | .inl a, .inl b => proj a = proj b ∨ G.Adj (proj a) (proj b)
    | _, _ => True
  symm := by
    constructor
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    cases x <;> cases y
    · exact h.imp Eq.symm SimpleGraph.Adj.symm
    all_goals trivial
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_aug [Finite V] (T : Set V) (d : ℕ) :
    Nat.card (Aug T d) + T.ncard = 2 * Nat.card V + d := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_fin]
  have := Set.ncard_add_ncard_compl T
  omega

lemma sum_parts {X ι : Type} [Finite X] [Fintype ι] (P : ι → Set X)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    (∑ i, (P i).ncard) = (⋃ i, P i).ncard := by
  rw [Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) (fun i j => hd i j),
    finsum_eq_sum_of_fintype]

lemma sum_indicators {ι : Type} [Fintype ι] (S : Set ι) [DecidablePred (· ∈ S)] :
    (∑ i : ι, if i ∈ S then 1 else 0) = S.ncard := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  simp

lemma components_sum [Finite V] (G : SimpleGraph V) [Fintype G.ConnectedComponent] (T : Set V) :
    (∑ C : G.ConnectedComponent, (C.supp ∩ T).ncard) = T.ncard := by
  rw [sum_parts (fun C : G.ConnectedComponent => C.supp ∩ T) (fun i j h =>
    Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left
      (pairwise_disjoint_supp_connectedComponent G h)), ← Set.iUnion_inter,
    iUnion_connectedComponentSupp, Set.univ_inter]

lemma part_cost [Fintype V] {ι : Type} [Fintype ι] {T : Set V} {m : ℕ}
    (h : ∀ (W : Set V) (f : V → V),
      (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x = f y) → m ≤ cost W T f)
    (P : ι → Set V) (hne : ∀ i, (P i).Nonempty)
    (heq : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, x = y ∨ G.Adj x y → i = j) :
    m ≤ (⋃ i, P i)ᶜ.ncard + ∑ i, (P i ∩ T).ncard / 2 := by
  classical
  let W := (⋃ i, P i)ᶜ
  choose r hr using hne
  have hinj : Function.Injective r := fun i j he => heq i j _ (hr i) _ (hr j) (.inl he)
  have sel : ∀ x, x ∉ W → ∃ i, x ∈ P i := fun x hx => Set.mem_iUnion.mp (not_not.mp hx)
  let f := fun x => if hx : x ∉ W then r (sel x hx).choose else x
  have hf (i : ι) (x : V) (hx : x ∈ P i) : f x = r i := by
    have hn : x ∉ W := fun hn => hn (Set.mem_iUnion.mpr ⟨i, hx⟩)
    rw [show f x = r (sel x hn).choose by simp [f, hn]]
    exact congrArg r (heq _ i _ (sel x hn).choose_spec _ hx (.inl rfl))
  have H := h W f (by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := sel x hx
    obtain ⟨j, hj⟩ := sel y hy
    rw [hf i x hi, hf j y hj, heq i j x hi y hj (.inr hxy)])
  unfold cost at H
  refine H.trans (le_of_eq (congrArg (W.ncard + ·) ?_))
  symm
  refine Fintype.sum_of_injective r hinj _ _ ?_ ?_
  · intro y hy
    have hem : {x | x ∉ W ∧ x ∈ T ∧ f x = y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx, _, hfy⟩
      obtain ⟨i, hi⟩ := sel x hx
      exact hy ⟨i, (hf i _ hi).symm.trans hfy⟩
    rw [hem, Set.ncard_empty, Nat.zero_div]
  · intro i
    have he : P i ∩ T = {x | x ∉ W ∧ x ∈ T ∧ f x = r i} := by
      ext x
      constructor
      · rintro ⟨hx, ht⟩
        exact ⟨fun hn => hn (Set.mem_iUnion.mpr ⟨i, hx⟩), ht, hf i x hx⟩
      · rintro ⟨hx, ht, hfx⟩
        obtain ⟨j, hj⟩ := sel x hx
        have : j = i := hinj ((hf j x hj).symm.trans hfx)
        exact ⟨this ▸ hj, ht⟩
    rw [he]

lemma terminals_bound [Fintype V] {T : Set V} {m : ℕ}
    (h : ∀ (W : Set V) (f : V → V),
      (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x = f y) → m ≤ cost W T f) :
    2 * m ≤ T.ncard := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 := h ∅ id (by intro x; exact isEmptyElim x)
    simp [cost] at h0
    omega
  · obtain ⟨v⟩ := hV
    have h0 := h ∅ (fun _ => v) (by intros; rfl)
    have ht : (∑ i : V, {x | x ∉ (∅ : Set V) ∧ x ∈ T ∧ v = i}.ncard / 2) = T.ncard / 2 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    unfold cost at h0
    rw [Set.ncard_empty, ht] at h0
    omega

-- A surviving odd component pays at least one extra unit against the
-- doubled capacity of its projection, even when only one twin was deleted.
lemma deletion_bound [Fintype V] {T : Set V} {m : ℕ}
    (h : ∀ (W : Set V) (f : V → V),
      (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x = f y) → m ≤ cost W T f)
    {X : Type} [Finite X] (L : SimpleGraph X)
    (P : L.ConnectedComponent → Set V) (hne : ∀ C, (P C).Nonempty)
    (heq : ∀ C D, ∀ x ∈ P C, ∀ y ∈ P D, x = y ∨ G.Adj x y → C = D)
    (cap : ∀ C, C.supp.ncard + (P C ∩ T).ncard ≤ 2 * (P C).ncard) :
    Nat.card X + L.oddComponents.ncard + 2 * m ≤ 2 * Nat.card V := by
  classical
  let := Fintype.ofFinite L.ConnectedComponent
  have hcost := part_cost h P hne heq
  have hd : ∀ C D, C ≠ D → Disjoint (P C) (P D) := by
    intro C D hne'
    exact Set.disjoint_left.mpr fun x hx hy => hne' (heq C D x hx x hy (.inl rfl))
  have local_bound (C : L.ConnectedComponent) :
      (C.supp ∩ Set.univ).ncard + (if C ∈ L.oddComponents then 1 else 0) +
        2 * ((P C ∩ T).ncard / 2) ≤ 2 * (P C).ncard := by
    rw [Set.inter_univ]
    have hc := cap C
    split_ifs with ho
    · have : C.supp.ncard % 2 = 1 := Nat.odd_iff.mp ho
      omega
    · omega
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, components_sum, Set.ncard_univ,
    sum_indicators, ← Finset.mul_sum, ← Finset.mul_sum, sum_parts P hd] at hb
  have := Set.ncard_add_ncard_compl (⋃ i, P i)
  omega

lemma universal_bound {X : Type} [Finite X] (L : SimpleGraph X) (x : X)
    (hx : ∀ y : X, y ≠ x → L.Adj y x) (n : ℕ)
    (he : Even (Nat.card X + n)) : L.oddComponents.ncard ≤ n := by
  have hsub : L.oddComponents ⊆ {L.connectedComponentMk x} := by
    intro C _
    obtain ⟨y, hy⟩ := C.nonempty_supp
    show C = L.connectedComponentMk x
    rw [← show L.connectedComponentMk y = C from hy]
    by_cases h : y = x
    · rw [h]
    exact ConnectedComponent.connectedComponentMk_eq_of_adj (hx y h)
  have hu := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at hu
  by_contra hgt
  have ho : L.oddComponents.ncard = 1 := by omega
  have hodd : Odd (Nat.card X) := (odd_ncard_oddComponents L).mp (by rw [ho]; decide)
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at he
  omega

lemma has_matching [Fintype V] {T : Set V} {m d : ℕ}
    (hd : d + 2 * m = T.ncard)
    (h : ∀ (W : Set V) (f : V → V),
      (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x = f y) → m ≤ cost W T f) :
    ∃ M : (enlarged G T d).Subgraph, M.IsPerfectMatching := by
  classical
  apply tutte.mpr
  intro U
  let K := enlarged G T d
  let S := (⊤ : K.Subgraph).deleteVerts U
  let L := S.coe
  change ¬ U.ncard < L.oddComponents.ncard
  apply not_lt.mpr
  have hcard : Nat.card S.verts + U.ncard + 2 * m = 2 * Nat.card V := by
    have hv : S.verts = Uᶜ := by ext x; simp [S]
    rw [hv, Nat.card_coe_set_eq, Set.ncard_compl_add_ncard]
    have := card_aug T d
    omega
  have hadj (a b : S.verts) (hab : K.Adj a b) : L.Adj a b :=
    ⟨a.prop, b.prop, hab⟩
  by_cases hall : ∀ x : S.verts, ∃ a : Slot T, x.val = Sum.inl a
  · let P := fun C : L.ConnectedComponent =>
      {x : V | ∃ z ∈ C.supp, ∃ a : Slot T, z.val = Sum.inl a ∧ proj a = x}
    have hne (C : L.ConnectedComponent) : (P C).Nonempty := by
      obtain ⟨z, hz⟩ := C.nonempty_supp
      obtain ⟨a, ha⟩ := hall z
      exact ⟨proj a, z, hz, a, ha, rfl⟩
    have heq : ∀ C D, ∀ x ∈ P C, ∀ y ∈ P D, x = y ∨ G.Adj x y → C = D := by
      rintro C D _ ⟨z, hz, a, ha, rfl⟩ _ ⟨w, hw, b, hb, rfl⟩ e
      by_cases hzw : z.val = w.val
      · have hzw' := Subtype.ext hzw
        exact ConnectedComponent.eq_of_common_vertex (hzw' ▸ hz) hw
      have hzw' := hadj z w (by
        refine ⟨hzw, ?_⟩
        rw [ha, hb]
        exact e)
      exact ConnectedComponent.eq_of_common_vertex (C.mem_supp_of_adj_mem_supp hz hzw') hw
    have cap (C : L.ConnectedComponent) :
        C.supp.ncard + (P C ∩ T).ncard ≤ 2 * (P C).ncard := by
      have sub : Subtype.val '' C.supp ⊆ copies T d (P C) := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨a, ha⟩ := hall z
        exact ⟨a, ⟨z, hz, a, ha, rfl⟩, ha.symm⟩
      have hu := Set.ncard_le_ncard sub
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hu
      exact (Nat.add_le_add_right hu _).trans (ncard_copies T d (P C)).le
    have := deletion_bound h L P hne heq cap
    omega
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    apply universal_bound L x
    · intro y hy
      apply hadj
      refine ⟨fun e => hy (Subtype.ext e), ?_⟩
      cases e : x.val with
      | inl a => exact (hx a e).elim
      | inr a => cases y.val <;> trivial
    · rw [Nat.even_iff]
      omega

section Projection

variable {T : Set V} {d : ℕ}

-- Keep just the genuine edges of the matching after identifying twins.
def projected (M : (enlarged G T d).Subgraph) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a b : Slot T, proj a = x ∧ proj b = y ∧ M.Adj (.inl a) (.inl b)
  symm := by
    constructor
    rintro x y ⟨hne, a, b, ha, hb, h⟩
    exact ⟨hne.symm, b, a, hb, ha, h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma projected_le (M : (enlarged G T d).Subgraph) : projected M ≤ G := by
  rintro _ _ ⟨hne, a, b, rfl, rfl, hab⟩
  have : proj a = proj b ∨ G.Adj (proj a) (proj b) := hab.adj_sub.2
  exact this.resolve_left hne

lemma darts_lower {X : Type} [Finite X] (L : SimpleGraph X) (hL : L.Connected) :
    2 * Nat.card X ≤ Nat.card L.Dart + 2 := by
  classical
  let := Fintype.ofFinite X
  have hd : Nat.card L.Dart = 2 * Nat.card L.edgeSet := by
    rw [Nat.card_eq_fintype_card, dart_card_eq_twice_card_edges, edgeFinset_card,
      Nat.card_eq_fintype_card]
  have := hL.card_vert_le_card_edgeSet_add_one
  omega

-- Each directed edge of a component requires a different copy of its source.
-- Consequently the component has room for at most two terminals.
lemma at_most_two [Finite V] (M : (enlarged G T d).Subgraph) (hM : M.IsPerfectMatching)
    (C : (projected M).ConnectedComponent) : (C.supp ∩ T).ncard ≤ 2 := by
  classical
  let L := C.toSimpleGraph
  have hs : ∀ p : L.Dart, ∃ a b : Slot T, proj a = p.toProd.1.val ∧
      proj b = p.toProd.2.val ∧ M.Adj (.inl a) (.inl b) := by
    intro p
    exact (show (projected M).Adj p.toProd.1.val p.toProd.2.val from p.adj).2
  choose a b ha hb hm using hs
  let f : L.Dart → copies T d C.supp := fun p =>
    ⟨Sum.inl (a p), a p, show proj (a p) ∈ C.supp from (ha p).symm ▸ p.toProd.1.prop, rfl⟩
  have hf : Function.Injective f := by
    intro p q h
    have ea : a p = a q := Sum.inl.inj (congrArg Subtype.val h)
    have eb : b p = b q := Sum.inl.inj (hM.1.eq_of_adj_left (hm p) (ea.symm ▸ hm q))
    apply Dart.ext
    apply Prod.ext <;> apply Subtype.ext
    · rw [← ha p, ← ha q, ea]
    · rw [← hb p, ← hb q, eb]
  have hu := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq] at hu
  have hl := darts_lower L C.connected_toSimpleGraph
  change 2 * Nat.card C.supp ≤ Nat.card L.Dart + 2 at hl
  rw [Nat.card_coe_set_eq] at hl
  have := ncard_copies T d C.supp
  omega

lemma odd_leaks {X : Type} [Finite X] {L : SimpleGraph X} {M : L.Subgraph}
    (hM : M.IsPerfectMatching) (S : Set X) (ho : Odd S.ncard) :
    ∃ x ∈ S, ∃ y ∉ S, M.Adj x y := by
  classical
  by_contra! hall
  have hm : (M.induce S).IsMatching := by
    intro x hx
    obtain ⟨y, hy, hu⟩ := hM.1 (hM.2 x)
    exact ⟨y, ⟨hx, by_contra fun h => hall x hx y h hy, hy⟩, fun z hz => hu z hz.2.2⟩
  apply Nat.not_even_iff_odd.mpr ho
  let := Fintype.ofFinite X
  rw [Set.ncard_eq_toFinset_card']
  exact hm.even_card

lemma one_hits_free [Finite V] (M : (enlarged G T d).Subgraph) (hM : M.IsPerfectMatching)
    (C : (projected M).ConnectedComponent) (hc : (C.supp ∩ T).ncard = 1) :
    ∃ i : Fin d, ∃ x ∈ copies T d C.supp, M.Adj x (.inr i) := by
  have ho : Odd (copies T d C.supp).ncard := by
    rw [Nat.odd_iff]
    have := ncard_copies T d C.supp
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := odd_leaks hM _ ho
  cases y with
  | inr i => exact ⟨i, x, hx, hxy⟩
  | inl b =>
    obtain ⟨a, ha, rfl⟩ := hx
    exfalso
    apply hy
    refine ⟨b, show proj b ∈ C.supp from ?_, rfl⟩
    by_cases hab : proj a = proj b
    · rw [← hab]
      exact ha
    exact C.mem_supp_of_adj_mem_supp ha ⟨hab, a, b, rfl, rfl, hxy⟩

lemma singles_bound [Finite V] (M : (enlarged G T d).Subgraph) (hM : M.IsPerfectMatching) :
    {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 1}.ncard ≤ d := by
  classical
  let S := {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 1}
  choose i x hx hm using fun C : S => one_hits_free M hM C.val C.prop
  have hi : Function.Injective i := by
    intro C D he
    have ex : x C = x D := hM.1.eq_of_adj_right (hm C) (he.symm ▸ hm D)
    obtain ⟨a, ha, hax⟩ := hx C
    obtain ⟨b, hb, hbx⟩ := hx D
    have hab : a = b := Sum.inl.inj (hax.trans (ex.trans hbx.symm))
    subst b
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex
      (show proj a ∈ C.val.supp from ha) (show proj a ∈ D.val.supp from hb))
  have hu := Nat.card_le_card_of_injective i hi
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hu
  exact hu

lemma enough_pairs [Finite V] (M : (enlarged G T d).Subgraph) (hM : M.IsPerfectMatching)
    (m : ℕ) (hd : d + 2 * m = T.ncard) :
    m ≤ {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 2}.ncard := by
  classical
  let := Fintype.ofFinite (projected M).ConnectedComponent
  let single := {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 1}
  let pairs := {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 2}
  have hcount (C : (projected M).ConnectedComponent) :
      (C.supp ∩ T).ncard = (if C ∈ single then 1 else 0) + 2 * (if C ∈ pairs then 1 else 0) := by
    have := at_most_two M hM C
    simp only [single, pairs, Set.mem_ofPred_eq]
    split_ifs <;> omega
  have he := components_sum (projected M) T
  simp_rw [hcount] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicators, sum_indicators] at he
  have hu : single.ncard ≤ d := singles_bound M hM
  change m ≤ pairs.ncard
  omega

lemma extract [Fintype V] (M : (enlarged G T d).Subgraph) (hM : M.IsPerfectMatching)
    (m : ℕ) (hd : d + 2 * m = T.ncard) :
    Packing G (fun x y => x ∈ T ∧ y ∈ T ∧ x ≠ y) m := by
  classical
  let pairs := {C : (projected M).ConnectedComponent | (C.supp ∩ T).ncard = 2}
  let := Fintype.ofFinite pairs
  have hc : Fintype.card (Fin m) ≤ Fintype.card pairs := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact enough_pairs M hM m hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => (e i).val.supp, ?_, ?_⟩
  · intro i
    let C := (e i).val
    have htwo : (C.supp ∩ T).ncard = 2 := (e i).prop
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (s := C.supp ∩ T)).mp (by omega)
    refine ⟨?_, x, hx.1, y, hy.1, hx.2, hy.2, hxy⟩
    exact C.connected_toSimpleGraph.mono (fun _ _ h => projected_le M h)
  · intro i j hij
    exact pairwise_disjoint_supp_connectedComponent (projected M)
      (fun h => hij (e.injective (Subtype.ext h)))

end Projection

theorem packing [Fintype V] (G : SimpleGraph V) (T : Set V) (m : ℕ)
    (h : ∀ (W : Set V) (f : V → V),
      (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x = f y) → m ≤ cost W T f) :
    Packing G (fun x y => x ∈ T ∧ y ∈ T ∧ x ≠ y) m := by
  let d := T.ncard - 2 * m
  have hd : d + 2 * m = T.ncard := Nat.sub_add_cancel (terminals_bound h)
  obtain ⟨M, hM⟩ := has_matching hd h
  exact extract M hM m hd

end Gallai

namespace Paths

variable {S T : Set V} {x y : V}

/-- Propagation of a property along the edges of a connected set. -/
lemma prop (hc : (G.induce S).Connected) (P : V → Prop)
    (hx : x ∈ S) (hp : P x)
    (step : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P a → P b) (hy : y ∈ S) : P y := by
  have aux : ∀ z : S, (G.induce S).Reachable ⟨x, hx⟩ z → P z.val := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact hp
    | tail _ e ih => exact step _ (Subtype.property _) _ (Subtype.property _) e ih
  exact aux ⟨y, hy⟩ (hc.preconnected _ _)

lemma across (hc : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S)
    (hxt : x ∈ T) (hyt : y ∉ T) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ a ∈ T ∧ b ∉ T := by
  by_contra hn
  apply hyt
  exact prop hc (· ∈ T) hx hxt (fun a ha b hb e h => by
    by_contra hbt
    exact hn ⟨a, ha, b, hb, e, h, hbt⟩) hy

lemma mono_conn {H : SimpleGraph V} (h : (G.induce S).Connected)
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b) : (H.induce S).Connected := by
  exact h.mono (fun a b hab => he _ a.property _ b.property hab)

lemma singleton_conn (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨x, rfl⟩⟩ }
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Set.mem_singleton_iff] at ha hb
  subst a b
  exact .refl _

/-- The component of a vertex inside a permitted set. -/
def part (G : SimpleGraph V) (S : Set V) (x : V) : Set V :=
  {y | ∃ A ⊆ S, (G.induce A).Connected ∧ x ∈ A ∧ y ∈ A}

lemma part_sub : part G S x ⊆ S := by
  rintro z ⟨A, h, _, _, hz⟩
  exact h hz

lemma mem_part (G : SimpleGraph V) (hx : x ∈ S) : x ∈ part G S x :=
  ⟨{x}, Set.singleton_subset_iff.mpr hx, singleton_conn _ _, rfl, rfl⟩

lemma part_conn (G : SimpleGraph V) (hx : x ∈ S) : (G.induce (part G S x)).Connected := by
  apply G.induce_connected_of_patches x (mem_part _ hx)
  rintro y ⟨A, hA, h, hax, hay⟩
  exact ⟨A, fun z hz => ⟨A, hA, h, hax, hz⟩, hax, hay, h.preconnected _ _⟩

lemma part_step {z : V} (hy : y ∈ part G S x) (hz : z ∈ S) (e : G.Adj y z) :
    z ∈ part G S x := by
  obtain ⟨A, hA, h, hx, hy⟩ := hy
  exact ⟨A ∪ {z}, Set.union_subset hA (Set.singleton_subset_iff.mpr hz),
    connected_induce_union h.preconnected (singleton_conn G z).preconnected hy rfl e,
    Or.inl hx, Or.inr rfl⟩

lemma whole (hc : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S) :
    y ∈ part G S x := ⟨S, Set.Subset.rfl, hc, hx, hy⟩

/-- Removing one component outside a connected core leaves a connected remainder. -/
lemma remove_part (hc : (G.induce S).Connected) (ht : (G.induce T).Connected)
    (hts : T ⊆ S) (_hx : x ∈ S \ T) :
    (G.induce (S \ part G (S \ T) x)).Connected := by
  let C := part G (S \ T) x
  have hC : C ⊆ S \ T := part_sub
  obtain ⟨⟨t, htm⟩⟩ := ht.nonempty
  have hr : T ⊆ S \ C := fun v hv => ⟨hts hv, fun h => (hC h).2 hv⟩
  have h : S \ C = part G (S \ C) t := by
    apply Set.Subset.antisymm _ part_sub
    intro y hy
    have hm : ∀ w ∈ T, w ∈ part G (S \ C) t :=
      fun w hw => ⟨T, hr, ht, htm, hw⟩
    apply (prop hc (fun z => z ∉ C → z ∈ part G (S \ C) t) (hts htm)
      (fun _ => hm _ htm) ?_ hy.1) hy.2
    intro a ha b hb e ih hbC
    by_cases haC : a ∈ C
    · apply hm
      by_contra hn
      exact hbC (part_step haC ⟨hb, hn⟩ e)
    · exact part_step (ih haC) ⟨hb, hbC⟩ e
  change (G.induce (S \ C)).Connected
  rw [h]
  exact part_conn _ (hr htm)

lemma port (hc : (G.induce S).Connected) (hts : T ⊆ S) (hx : x ∈ S \ T)
    (ht : T.Nonempty) :
    ∃ a ∈ part G (S \ T) x, ∃ b ∈ T, G.Adj a b := by
  obtain ⟨t, ht⟩ := ht
  have htn : t ∉ part G (S \ T) x := fun h => (part_sub h).2 ht
  obtain ⟨a, _, b, hb, h, ha, hn⟩ := across hc hx.1 (hts ht) (mem_part G hx) htn
  exact ⟨a, ha, b, by by_contra hbt; exact hn (part_step ha ⟨hb, hbt⟩ h), h⟩

variable {ι : Type} {L : V → ι} {m : ℕ}

/-- Distinct classes of terminals. -/
def diff (S : Set V) (L : V → ι) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ L x ≠ L y

def good (G : SimpleGraph V) (R : V → V → Prop) (P : Set V) : Prop :=
  (G.induce P).Connected ∧ ∃ a ∈ P, ∃ b ∈ P, R a b

lemma diff_symm (h : diff T L x y) : diff T L y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma pack_mono {H : SimpleGraph V} {R R' : V → V → Prop}
    (p : Packing G R m) (hg : G ≤ H) (hr : ∀ a b, R a b → R' a b) :
    Packing H R' m := by
  obtain ⟨P, hP, hd⟩ := p
  refine ⟨P, fun i => ?_, hd⟩
  obtain ⟨h, a, ha, b, hb, h'⟩ := hP i
  exact ⟨mono_conn h (fun _ _ _ _ e => hg e), a, ha, b, hb, hr a b h'⟩

lemma minimal_delete {a b : V} (h : Minimal (good G (diff T L)) S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : diff T L a b) :
    (G.induce (S \ {a})).Connected := by
  have hb' : b ∈ S \ {a} := ⟨hb, fun h' => hab.2.2 (congrArg L (Eq.symm h'))⟩
  let B := part G (S \ {a}) b
  obtain ⟨x, hx, y, hy, e⟩ := port h.1.1 (Set.singleton_subset_iff.mpr ha)
    hb' (Set.singleton_nonempty _)
  have hB : B ⊆ S \ {a} := part_sub
  have hbs : B ∪ {a} ⊆ S := Set.union_subset
    (hB.trans Set.sdiff_subset) (Set.singleton_subset_iff.mpr ha)
  have hc : (G.induce (B ∪ {a})).Connected := connected_induce_union
    (part_conn G hb').preconnected (singleton_conn G a).preconnected hx hy e
  have hsub := h.2 ⟨hc, a, Or.inr rfl, b, Or.inl (mem_part G hb'), hab⟩ hbs
  have hEq : S \ {a} = B :=
    Set.Subset.antisymm (fun _ hz => (hsub hz.1).resolve_right hz.2) hB
  rw [hEq]
  exact part_conn G hb'

lemma minimal_ends {a b z : V} (h : Minimal (good G (diff T L)) S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : diff T L a b) (hz : z ∈ S) (hzt : z ∈ T) :
    z = a ∨ z = b := by
  by_contra! hn
  have hnab : a ≠ b := fun he => hab.2.2 (congrArg L he)
  by_cases hla : L z = L a
  · have hzb : diff T L z b := ⟨hzt, hab.2.1, hla ▸ hab.2.2⟩
    have hsub := h.2 ⟨minimal_delete h ha hb hab, z, ⟨hz, hn.1⟩, b,
      ⟨hb, hnab.symm⟩, hzb⟩ Set.sdiff_subset
    exact (hsub ha).2 rfl
  · have hza : diff T L z a := ⟨hzt, hab.1, hla⟩
    have hsub := h.2 ⟨minimal_delete h hb ha (diff_symm hab), z, ⟨hz, hn.2⟩, a,
      ⟨ha, hnab⟩, hza⟩ Set.sdiff_subset
    exact (hsub hb).2 rfl

lemma min_packing [Finite V] {R : V → V → Prop} (p : Packing G R m) :
    ∃ P : Fin m → Set V, (∀ i, Minimal (good G R) (P i)) ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
  classical
  obtain ⟨P, hp, hd⟩ := p
  have ex : ∀ i, ∃ S ⊆ P i, Minimal (good G R) S := by
    intro i
    let Ω := {A : Set V | A ⊆ P i ∧ good G R A}
    obtain ⟨A, ⟨hA, ha⟩, hm⟩ := Ω.toFinite.exists_minimal ⟨P i, Set.Subset.rfl, hp i⟩
    exact ⟨A, hA, ha, fun B hb hba => hm ⟨hba.trans hA, hb⟩ hba⟩
  choose Q hq hm using ex
  exact ⟨Q, hm, fun i j hij => (hd i j hij).mono (hq i) (hq j)⟩

variable {K : SimpleGraph V} {P Q : Fin m → Set V} {R : V → V → Prop}

/-- Two vertices in the same member of a family. -/
def shared (P : Fin m → Set V) (x y : V) : Prop := ∃ i, x ∈ P i ∧ y ∈ P i

def separate (P : Fin m → Set V) : Prop :=
  ∀ i j, i ≠ j → Disjoint (P i) (P j)

def free (P : Fin m → Set V) (i : Fin m) (A : Set V) : Prop :=
  ∀ j, j ≠ i → Disjoint A (P j)

lemma index_eq (hp : separate P) {i j : Fin m} (hx : x ∈ P i) (hy : x ∈ P j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (hp _ _ h) hx hy

lemma free_of_subset {j : Fin m} (hp : separate P) (hs : S ⊆ P j) : free P j S :=
  fun _ h => (hp _ _ h.symm).mono_left hs

lemma replace {j : Fin m} {A : Set V} (hq : separate Q)
    (ha : free Q j A) (hg : good G R A) (hp : ∀ i, i ≠ j → good G R (Q i)) :
    ∃ Q' : Fin m → Set V, (∀ i, good G R (Q' i)) ∧ separate Q' ∧
       Q' j = A ∧ ∀ i, i ≠ j → Q' i = Q i := by
  let B := Function.update Q j A
  have hj : B j = A := Function.update_self _ _ _
  have he : ∀ i, i ≠ j → B i = Q i := fun _ hi => Function.update_of_ne hi _ _
  refine ⟨B, ?_, ?_, hj, he⟩
  · intro i
    by_cases hi : i = j
    · rw [hi, hj]; exact hg
    · rw [he i hi]; exact hp i hi
  · intro i k hik
    by_cases hi : i = j
    · subst i
      rw [hj, he k hik.symm]
      exact ha k hik.symm
    by_cases hk : k = j
    · subst k
      rw [hj, he i hi]
      exact (ha i hi).symm
    rw [he i hi, he k hk]
    exact hq _ _ hik

lemma repack {j : Fin m} {A : Set V} (hq : separate Q)
    (ha : free Q j A) (hg : good G R A) (hp : ∀ i, i ≠ j → good G R (Q i)) :
    Packing G R m := by
  obtain ⟨B, hB, hd, _⟩ := replace hq ha hg hp
  exact ⟨B, hB, hd⟩

def fixed (G : SimpleGraph V) (P : Fin m → Set V) (R : V → V → Prop)
    (K : SimpleGraph V) : Prop :=
  K ≤ G ∧ (∀ x y, G.Adj x y → shared P x y → K.Adj x y) ∧ Packing K R m

lemma min_graph [Finite V] (P : Fin m → Set V) (h : Packing G R m) :
    ∃ K, Minimal (fixed G P R) K := by
  classical
  exact {K | fixed G P R K}.toFinite.exists_minimal
    ⟨G, le_rfl, fun _ _ e _ => e, h⟩

def trim (K : SimpleGraph V) (P Q : Fin m → Set V) : SimpleGraph V where
  Adj a b := K.Adj a b ∧ (shared P a b ∨ shared Q a b)
  symm := by
    constructor
    rintro a b ⟨e, (⟨i, ha, hb⟩ | ⟨i, ha, hb⟩)⟩
    · exact ⟨e.symm, Or.inl ⟨i, hb, ha⟩⟩
    · exact ⟨e.symm, Or.inr ⟨i, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- In a minimal graph supporting a second packing and preserving all internal
edges of the first one, every other edge is needed by every second packing. -/
lemma essential (hk : Minimal (fixed G P R) K) (hq : separate Q)
    (hg : ∀ i, good K R (Q i)) {a b : V} (e : K.Adj a b) (h : ¬ shared P a b) :
    shared Q a b := by
  have hle : trim K P Q ≤ K := fun _ _ h => h.1
  have ht : fixed G P R (trim K P Q) := by
    refine ⟨hle.trans hk.1.1, fun x y e hs => ⟨hk.1.2.1 x y e hs, Or.inl hs⟩,
      Q, fun i => ⟨?_, (hg i).2⟩, hq⟩
    exact mono_conn (hg i).1 fun _ hx _ hy e => ⟨e, Or.inr ⟨i, hx, hy⟩⟩
  exact ((hk.2 ht hle) e).2.resolve_left h

lemma needed (hk : Minimal (fixed G P R) K) (hq : separate Q)
    (hg : ∀ i, good K R (Q i)) {a b : V} {j : Fin m}
    (e : K.Adj a b) (h : ¬ shared P a b) (ha : a ∈ Q j)
    (hs : free Q j S) (hsg : good K R S) : a ∈ S ∧ b ∈ S := by
  obtain ⟨B, hB, hd, hj, he⟩ := replace hq hs hsg (fun i _ => hg i)
  obtain ⟨i, hai, hbi⟩ := essential hk hd hB e h
  by_cases hij : i = j
  · rw [hij, hj] at hai hbi
    exact ⟨hai, hbi⟩
  · rw [he i hij] at hai
    exact False.elim (hij (index_eq hq hai ha))

/-- A connected initial section of one branch up to first contact with a family. -/
lemma first_contact (hc : (G.induce S).Connected) (hx : x ∈ S)
    (hh : ∃ i, (S ∩ Q i).Nonempty) :
    ∃ (j : Fin m) (w : V) (D : Set V), D ⊆ S ∧ (G.induce D).Connected ∧ x ∈ D ∧
      w ∈ D ∧ w ∈ Q j ∧ ∀ i, ∀ y ∈ D, y ∈ Q i → y = w := by
  let U := ⋃ i, Q i
  by_cases h : x ∈ U
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact ⟨j, x, {x}, Set.singleton_subset_iff.mpr hx, singleton_conn _ _, rfl, rfl, hj,
      fun _ _ hy _ => hy⟩
  obtain ⟨i, z, hz, hz'⟩ := hh
  have hzu : z ∈ U := Set.mem_iUnion.mpr ⟨i, hz'⟩
  have hxs : x ∈ S \ (S ∩ U) := ⟨hx, fun hh => h hh.2⟩
  let C := part G (S \ (S ∩ U)) x
  obtain ⟨a, ha, w, hw, e⟩ := port hc Set.inter_subset_left hxs ⟨z, hz, hzu⟩
  obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hw.2
  refine ⟨j, w, C ∪ {w}, Set.union_subset (part_sub.trans Set.sdiff_subset)
    (Set.singleton_subset_iff.mpr hw.1), connected_induce_union
      (part_conn G hxs).preconnected (singleton_conn _ _).preconnected ha rfl e,
    Or.inl (mem_part _ hxs), Or.inr rfl, hwj, ?_⟩
  rintro k y (hy | hy) hyk
  · exact False.elim ((part_sub hy).2 ⟨(part_sub hy).1, Set.mem_iUnion.mpr ⟨k, hyk⟩⟩)
  · exact hy

/-- The rerouting step in Schrijver's proof. From the unused terminal v in P i
we reach w in Q j. If v can replace z, then z is connected to w inside
the intersection of the two branches. Otherwise we could discard a crossing
edge incident with the component containing z. -/
lemma forced (hk : Minimal (fixed G P R) K) (hp : separate P) (hq : separate Q)
    (hg : ∀ j, good K R (Q j)) {i j : Fin m} {v w y z : V} {D : Set V}
    (hD : D ⊆ P i) (hc : (K.induce D).Connected) (hv : v ∈ D) (hw : w ∈ D)
    (hwq : w ∈ Q j) (hfirst : ∀ k, ∀ x ∈ D, x ∈ Q k → x = w)
    (hy : y ∈ Q j) (hz : z ∈ Q j) (hyz : R y z) (hvy : R v y) :
    z ∈ part K (Q j ∩ P i) w := by
  let U := part K (Q j ∩ P i) w
  have hu : U ⊆ Q j ∩ P i := part_sub
  have hw' : w ∈ Q j ∩ P i := ⟨hwq, hD hw⟩
  have hwu : w ∈ U := mem_part K hw'
  by_contra hn
  have hzc : z ∈ Q j \ U := ⟨hz, hn⟩
  let C := part K (Q j \ U) z
  have hC : C ⊆ Q j \ U := part_sub
  have huq : U ⊆ Q j := hu.trans Set.inter_subset_left
  obtain ⟨a, ha, b, hb, e⟩ := port (hg j).1 huq hzc ⟨w, hwu⟩
  have hnab : ¬ shared P a b := by
    rintro ⟨l, hal, hbl⟩
    obtain rfl := index_eq hp hbl (hu hb).2
    exact (hC ha).2 (part_step hb ⟨(hC ha).1, hal⟩ e.symm)
  have need : ∀ {A : Set V}, free Q j A → good K R A → a ∈ A ∧ b ∈ A :=
    fun hf hg' => needed hk hq hg e hnab (hC ha).1 hf hg'
  have hnw : w ∉ C := fun h => (hC h).2 hwu
  by_cases hyc : y ∈ C
  · have hbad := need (free_of_subset hq (hC.trans Set.sdiff_subset))
      ⟨part_conn K hzc, y, hyc, z, mem_part K hzc, hyz⟩
    exact (hC hbad.2).2 hb
  · have hf : free Q j (D ∪ (Q j \ C)) := by
      intro k hkj
      rw [Set.disjoint_union_left]
      refine ⟨Set.disjoint_left.mpr ?_, (hq _ _ hkj.symm).mono_left Set.sdiff_subset⟩
      intro t ht htk
      exact hkj (index_eq hq htk ((hfirst _ _ ht htk).symm ▸ hwq))
    have hrem := remove_part (hg j).1 (part_conn K hw') huq hzc
    have hgood : good K R (D ∪ (Q j \ C)) :=
      ⟨induce_union_connected hc.preconnected hrem.preconnected ⟨w, hw, hwq, hnw⟩,
        v, Or.inl hv, y, Or.inr ⟨hy, hyc⟩, hvy⟩
    rcases (need hf hgood).1 with haD | han
    · exact hnw ((hfirst _ _ haD (hC ha).1) ▸ ha)
    · exact han.2 ha

/-- An end of P not used among the chosen ends of Q. -/
lemma unused [Finite V] (hp : separate P) (hq : separate Q)
    {a b c d : Fin m → V} (ha : ∀ i, a i ∈ P i) (hb : ∀ i, b i ∈ P i)
    (hab : ∀ i, a i ≠ b i) (hc : ∀ i, c i ∈ Q i) (hd : ∀ i, d i ∈ Q i)
    (hcd : ∀ i, c i ≠ d i) {u : V} (hu : ∀ i, u ≠ a i ∧ u ≠ b i)
    (he : ∃ j, u = c j ∨ u = d j) :
    ∃ i v, (v = a i ∨ v = b i) ∧ ∀ j, v ≠ c j ∧ v ≠ d j := by
  classical
  let ends := fun (l r : Fin m → V) (i : Fin m × Bool) => if i.2 then l i.1 else r i.1
  have inj : ∀ (A : Fin m → Set V) (l r : Fin m → V), separate A →
      (∀ i, l i ∈ A i) → (∀ i, r i ∈ A i) → (∀ i, l i ≠ r i) →
      Function.Injective (ends l r) := by
    intro A l r hA hl hr hne
    have hmem : ∀ i, ends l r i ∈ A i.1 := by
      rintro ⟨i, b⟩
      cases b
      · exact hr i
      · exact hl i
    rintro ⟨i, p⟩ ⟨j, q⟩ hij
    have heq : i = j := index_eq hA (hmem (i, p)) (hij.symm ▸ hmem (j, q) :
      ends l r (i, p) ∈ A j)
    subst j
    cases p <;> cases q
    · rfl
    · exact False.elim ((hne i) hij.symm)
    · exact False.elim ((hne i) hij)
    · rfl
  have hleft := Set.ncard_range_of_injective (inj P a b hp ha hb hab)
  have hright := Set.ncard_range_of_injective (inj Q c d hq hc hd hcd)
  have hue : u ∈ Set.range (ends c d) := by
    obtain ⟨j, h | h⟩ := he
    · exact ⟨(j, true), h.symm⟩
    · exact ⟨(j, false), h.symm⟩
  have hun : u ∉ Set.range (ends a b) := by
    rintro ⟨⟨i, p⟩, heq⟩
    cases p
    · exact (hu i).2 heq.symm
    · exact (hu i).1 heq.symm
  have hns : ¬ Set.range (ends a b) ⊆ Set.range (ends c d) := by
    intro hs
    have hlt := Set.ncard_lt_ncard (show Set.range (ends a b) ⊂ Set.range (ends c d)
      from ⟨hs, fun hr => hun (hr hue)⟩)
    rw [hleft, hright] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨v, ⟨⟨i, p⟩, h⟩, hn⟩ := Set.not_subset.mp hns
  exact ⟨i, v, by cases p; exact Or.inr h.symm; exact Or.inl h.symm, fun j =>
    ⟨fun h => hn ⟨(j, true), h.symm⟩, fun h => hn ⟨(j, false), h.symm⟩⟩⟩

lemma both {v z : V} (hmin : Minimal (good G (diff T L)) S)
    (hv : v ∈ S) (hvt : v ∈ T) (hz : z ∈ S) (hzt : z ∈ T) (h : v ≠ z) :
    diff T L v z := by
  obtain ⟨a, ha, b, hb, hab⟩ := hmin.1.2
  rcases minimal_ends hmin ha hb hab hv hvt with rfl | rfl <;>
    rcases minimal_ends hmin ha hb hab hz hzt with rfl | rfl
  · exact False.elim (h rfl)
  · exact hab
  · exact diff_symm hab
  · exact False.elim (h rfl)

variable {κ : Type} {E : V → κ} {u : V}

/-- When the extra terminal u is the only new end, the intersection just
found must contain u. A branch of P away from u can only have two old
ends with different labels. The branch through u has both its old ends
labelled like u, and any connected piece joining them must contain u. -/
lemma new_end
    (hk : Minimal (fixed G P (diff (insert u T) E)) K)
    (hp : separate P) (hq : separate Q)
    (hm : ∀ i, Minimal (good G (diff T L)) (P i))
    (hmono : ∀ i, u ∈ P i → ∀ x ∈ P i, x ∈ T → E x = E u)
    (hinj : ∀ i, u ∉ P i → Set.InjOn E (P i ∩ T))
    (hg : ∀ j, good K (diff (insert u T) E) (Q j))
    {i j : Fin m} {v w y z : V} {D : Set V}
    (hD : D ⊆ P i) (hc : (K.induce D).Connected) (hv : v ∈ D) (hvt : v ∈ T)
    (hw : w ∈ D) (hwq : w ∈ Q j) (hfirst : ∀ k, ∀ x ∈ D, x ∈ Q k → x = w)
    (hy : y ∈ Q j) (hz : z ∈ Q j) (hyz : diff (insert u T) E y z)
    (hvy : E v ≠ E y) (hvy' : v ≠ y) (hvz' : v ≠ z)
    (huq : ∃ k, u ∈ Q k) (he : u ∈ Q j → u = y ∨ u = z) :
    z = u := by
  by_contra hn
  have hzt : z ∈ T := hyz.2.1.resolve_left hn
  have hvp := hD hv
  have hzU := forced hk hp hq hg hD hc hv hw hwq hfirst hy hz hyz
    ⟨Or.inr hvt, hyz.1, hvy⟩
  have hzp := (part_sub hzU).2
  have hvz := both (hm i) hvp hvt hzp hzt hvz'
  by_cases hui : u ∈ P i
  · have hne : u ≠ y := fun h => hvy ((hmono i hui v hvp hvt).trans (congrArg E h))
    have hnu : u ∉ Q j := fun h => hn ((he h).resolve_left hne).symm
    let U := part K (Q j ∩ P i) w
    have hwu : w ∈ Q j ∩ P i := ⟨hwq, hD hw⟩
    have huv : (K.induce (D ∪ U)).Connected :=
      induce_union_connected hc.preconnected (part_conn K hwu).preconnected
        ⟨w, hw, mem_part K hwu⟩
    have hsub : D ∪ U ⊆ P i := Set.union_subset hD (part_sub.trans Set.inter_subset_right)
    have hwhole := (hm i).2 ⟨mono_conn huv (fun _ _ _ _ e => hk.1.1 e),
      v, Or.inl hv, z, Or.inr hzU, hvz⟩ hsub
    rcases hwhole hui with hu | hu
    · obtain ⟨k, huk⟩ := huq
      exact hnu ((hfirst k u hu huk).symm ▸ hwq)
    · exact hnu (part_sub hu).1
  · have hne : E v ≠ E z := fun h => hvz' (hinj i hui ⟨hvp, hvt⟩ ⟨hzp, hzt⟩ h)
    have hyU := forced hk hp hq hg hD hc hv hw hwq hfirst hz hy (diff_symm hyz)
      ⟨Or.inr hvt, hyz.2.1, hne⟩
    have hyp := (part_sub hyU).2
    have hyt : y ∈ T := hyz.1.resolve_left (fun h => hui (h ▸ hyp))
    rcases minimal_ends (hm i) hvp hzp hvz hyp hyt with h | h
    · exact hvy' h.symm
    · exact hyz.2.2 (congrArg E h)

/-- Combine the packing after splitting one class with the packing after
adding an internal vertex of its exceptional branch to that class. -/
lemma uncross [Finite V]
    (hp : separate P) (hm : ∀ i, Minimal (good G (diff T L)) (P i))
    (hu : u ∉ T)
    (hmono : ∀ i, u ∈ P i → ∀ x ∈ P i, x ∈ T → E x = E u)
    (hinj : ∀ i, u ∉ P i → Set.InjOn E (P i ∩ T))
    (pq : Packing G (diff (insert u T) E) m) :
    Packing G (diff T E) m := by
  classical
  obtain ⟨K, hk⟩ := min_graph P pq
  obtain ⟨Q, hmq, hq⟩ := min_packing hk.1.2.2
  have hg := fun j => (hmq j).1
  choose a ha b hb hab using fun i => (hm i).1.2
  choose c hc d hd hcd using fun j => (hg j).2
  have hclean : ∀ j, u ∉ Q j → good G (diff T E) (Q j) := by
    intro j h
    exact ⟨mono_conn (hg j).1 (fun _ _ _ _ e => hk.1.1 e), c j, hc j, d j, hd j,
      (hcd j).1.resolve_left (fun he => h (he ▸ hc j)),
      (hcd j).2.1.resolve_left (fun he => h (he ▸ hd j)), (hcd j).2.2⟩
  by_cases huq : ∃ j, u ∈ Q j
  case neg => exact ⟨Q, fun j => hclean j (fun h => huq ⟨j, h⟩), hq⟩
  obtain ⟨j₀, huj⟩ := huq
  have huend := minimal_ends (hmq j₀) (hc j₀) (hd j₀) (hcd j₀) huj (Or.inl rfl)
  obtain ⟨i, v, hv, hun⟩ := unused hp hq ha hb
    (fun i h => (hab i).2.2 (congrArg L h)) hc hd
    (fun j h => (hcd j).2.2 (congrArg E h)) (u := u)
    (fun i => ⟨fun h => hu (h.symm ▸ (hab i).1), fun h => hu (h.symm ▸ (hab i).2.1)⟩)
    ⟨j₀, huend⟩
  have hvp : v ∈ P i ∧ v ∈ T := by
    rcases hv with rfl | rfl
    · exact ⟨ha i, (hab i).1⟩
    · exact ⟨hb i, (hab i).2.1⟩
  have hpk : (K.induce (P i)).Connected :=
    mono_conn (hm i).1.1 fun x hx y hy e => hk.1.2.1 x y e ⟨i, hx, hy⟩
  by_cases hhit : ∃ j, (P i ∩ Q j).Nonempty
  case neg =>
    have hni : u ∉ P i := fun h => hhit ⟨j₀, u, h, huj⟩
    have hfree : free Q j₀ (P i) :=
      fun j _ => Set.disjoint_left.mpr fun z hz hq' => hhit ⟨j, z, hz, hq'⟩
    exact repack hq hfree ⟨(hm i).1.1, a i, ha i, b i, hb i, (hab i).1, (hab i).2.1,
      fun he => (hab i).2.2 (congrArg L (hinj i hni ⟨ha i, (hab i).1⟩
        ⟨hb i, (hab i).2.1⟩ he))⟩ (fun j h => hclean j fun h' => h (index_eq hq h' huj))
  obtain ⟨j, w, D, hD, hdc, hvD, hw, hwq, hfirst⟩ :=
    first_contact hpk hvp.1 hhit
  have ex : ∃ y ∈ Q j, ∃ z ∈ Q j, diff (insert u T) E y z ∧ E v ≠ E y ∧ v ≠ y ∧ v ≠ z := by
    by_cases he : E v = E (c j)
    · exact ⟨d j, hd j, c j, hc j, diff_symm (hcd j), he ▸ (hcd j).2.2,
        (hun j).2, (hun j).1⟩
    · exact ⟨c j, hc j, d j, hd j, hcd j, he, hun j⟩
  obtain ⟨y, hy, z, hz, hyz, hvy, hvy', hvz'⟩ := ex
  have he : z = u := new_end hk hp hq hm hmono hinj hg hD hdc hvD hvp.2 hw hwq hfirst
    hy hz hyz hvy hvy' hvz' ⟨j₀, huj⟩ (fun h => minimal_ends (hmq j) hy hz hyz h (Or.inl rfl))
  subst z
  have hyT : y ∈ T := hyz.1.resolve_left fun h => hyz.2.2 (congrArg E h)
  have hfree : free Q j (D ∪ Q j) := by
    intro k hkj
    rw [Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr ?_, hq _ _ hkj.symm⟩
    intro t ht htk
    exact hkj (index_eq hq htk ((hfirst _ _ ht htk).symm ▸ hwq))
  have hconn := induce_union_connected hdc.preconnected (hg j).1.preconnected ⟨w, hw, hwq⟩
  exact repack hq hfree ⟨mono_conn hconn (fun _ _ _ _ e => hk.1.1 e), v, Or.inl hvD, y,
    Or.inr hy, hvp.2, hyT, hvy⟩ (fun k h => hclean k fun h' => h (index_eq hq h' hz))

section Split

variable [DecidableEq V]

def mark (L : V → ι) (s x : V) : Option ι :=
  if x = s then none else some (L x)

def addPoint (L : V → ι) (s u x : V) : ι :=
  if x = u then L s else L x

lemma unmark (s : V) (L : V → ι) (x : V) : (mark L s x).getD (L s) = L x := by
  by_cases h : x = s <;> simp [mark, h]

/-- Use the two refinements of the terminal data. The preliminary graph
has no edges between terminals in the same class. -/
lemma combine [Finite V] (s : V)
    (hred : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → L x ≠ L y)
    (p : Packing G (diff T (mark L s)) m)
    (q : ∀ u ∉ T, Packing G (diff (insert u T) (addPoint L s u)) m) :
    Packing G (diff T L) m := by
  classical
  obtain ⟨P, hm, hp⟩ := min_packing p
  by_cases h : ∀ i, good G (diff T L) (P i)
  · exact ⟨P, h, hp⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, ha, b, hb, hab⟩ := (hm i).1.2
  have heq : L a = L b := by
    by_contra hn
    exact hi ⟨(hm i).1.1, a, ha, b, hb, hab.1, hab.2.1, hn⟩
  have hs : a = s ∨ b = s := by
    by_contra! hn
    exact hab.2.2 (by simp [mark, hn, heq])
  have hsp : s ∈ P i := hs.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  have hsa : L a = L s := hs.elim (congrArg L) fun h => heq.trans (congrArg L h)
  have hall : ∀ x ∈ P i, x ∈ T → L x = L s := by
    intro x hx hxt
    rcases minimal_ends (hm i) ha hb hab hx hxt with rfl | rfl
    · exact hsa
    · exact heq.symm.trans hsa
  have hne : b ∉ ({a} : Set V) := fun h => hab.2.2 (congrArg (mark L s) (Eq.symm h))
  obtain ⟨w, _, u, hu, e, hw, _⟩ := across (hm i).1.1 ha hb (Set.mem_singleton a) hne
  have hwu : G.Adj a u := (Set.mem_singleton_iff.mp hw) ▸ e
  have hut : u ∉ T := fun ht => hred a hab.1 u ht hwu (hsa.trans (hall _ hu ht).symm)
  let F := addPoint L s u
  have hF : ∀ x ∈ T, F x = L x := fun x hx =>
    if_neg (show x ≠ u from fun h => hut (h ▸ hx))
  have hmono : ∀ j, u ∈ P j → ∀ x ∈ P j, x ∈ T → F x = F u := by
    intro j hj x hx hxt
    obtain rfl := index_eq hp hj hu
    rw [hF x hxt, hall x hx hxt]
    simp [F, addPoint]
  have hinj : ∀ j, u ∉ P j → Set.InjOn F (P j ∩ T) := by
    intro j hj x hx y hy hxy
    have ns : s ∉ P j := fun h => hj ((index_eq hp hsp h) ▸ hu)
    have hxs : x ≠ s := fun h => ns (h ▸ hx.1)
    have hys : y ≠ s := fun h => ns (h ▸ hy.1)
    rw [hF _ hx.2, hF _ hy.2] at hxy
    by_contra h
    exact (both (hm j) hx.1 hx.2 hy.1 hy.2 h).2.2 (by simp [mark, hxs, hys, hxy])
  have hpack := uncross hp hm hut hmono hinj (q u hut)
  apply pack_mono hpack le_rfl
  rintro x y ⟨hx, hy, hn⟩
  exact ⟨hx, hy, by rwa [hF _ hx, hF _ hy] at hn⟩

end Split

/-- A sufficient min-max bound. W is deleted, f indexes the remaining
parts, B includes the exposed vertices and terminals, and d extends
the terminal labels across the edges between different parts. -/
def price [Fintype V] (G : SimpleGraph V) (T : Set V) (L : V → ι) (m : ℕ) : Prop :=
  ∀ (W B : Set V) (f : V → V) (d : V → ι), T ⊆ B → (∀ x ∈ T, d x = L x) →
    (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x ≠ f y → x ∈ B ∧ y ∈ B ∧ d x = d y) →
    m ≤ cost W B f

def prune (G : SimpleGraph V) (T : Set V) (L : V → ι) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ T → y ∈ T → L x ≠ L y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hy hx => (h.2 hx hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma price_prune [Fintype V] (h : price G T L m) : price (prune G T L) T L m := by
  intro W B f d hT hd he
  apply h W B f d hT hd
  intro x hx y hy e hxy
  by_cases hl : x ∈ T → y ∈ T → L x ≠ L y
  · exact he x hx y hy ⟨e, hl⟩ hxy
  push Not at hl
  exact ⟨hT hl.1, hT hl.2.1, (hd _ hl.1).trans (hl.2.2.trans (hd _ hl.2.1).symm)⟩

lemma price_split [Fintype V] [DecidableEq V] (h : price G T L m) (s : V) :
    price G T (mark L s) m := by
  intro W B f d hT hd he
  apply h W B f (fun x => (d x).getD (L s)) hT
  · intro x hx
    rw [hd x hx, unmark]
  · intro x hx y hy e hxy
    obtain ⟨ha, hb, heq⟩ := he x hx y hy e hxy
    exact ⟨ha, hb, congrArg (fun o => Option.getD o (L s)) heq⟩

lemma price_add [Fintype V] [DecidableEq V] (h : price G T L m) (s : V) (hu : u ∉ T) :
    price G (insert u T) (addPoint L s u) m := by
  intro W B f d hT hd he
  apply h W B f d (Set.Subset.trans (Set.subset_insert _ _) hT) _ he
  intro x hx
  exact (hd x (Or.inr hx)).trans (if_neg (show x ≠ u from fun e => hu (e ▸ hx)))

lemma price_const [Fintype V] (h : price G T L m) (s : V)
    (hall : ∀ x ∈ T, L x = L s) : m = 0 := by
  have h0 := h ∅ Set.univ id (fun _ => L s) (Set.subset_univ _)
    (fun x hx => (hall x hx).symm) (fun _ _ _ _ _ _ => ⟨trivial, trivial, rfl⟩)
  have hc : cost (∅ : Set V) Set.univ id = 0 := by
    unfold cost
    rw [Set.ncard_empty, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    have hi : {x : V | x ∉ (∅ : Set V) ∧ x ∈ Set.univ ∧ id x = i} = {i} := by
      ext x
      simp
    rw [hi, Set.ncard_singleton]
    decide
  exact Nat.eq_zero_of_le_zero (h0.trans_eq hc)

/-- Number of ordered pairs not yet separated by the terminal labelling. -/
noncomputable def left (T : Set V) (L : V → ι) :=
  {p : V × V | ¬ diff T L p.1 p.2}.ncard

lemma decreases [Finite V] {D : Set V}
    (h : ∀ a b, diff T L a b → diff D E a b) (hxy : diff D E x y) (hn : ¬ diff T L x y) :
    left D E < left T L :=
  Set.ncard_lt_ncard ⟨fun p hp he => hp (h _ _ he), fun hs => hs (a := (x, y)) hn hxy⟩

lemma mark_lt [Finite V] [DecidableEq V] {s t : V}
    (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) (he : L s = L t) :
    left T (mark L s) < left T L := by
  refine decreases (x := s) (y := t) ?_ ⟨hs, ht, ?_⟩ (fun h => h.2.2 he)
  · rintro a b ⟨ha, hb, h⟩
    refine ⟨ha, hb, fun eq => h ?_⟩
    rw [← unmark s L a, ← unmark s L b, eq]
  · simp [mark, hne.symm]

lemma add_lt [Finite V] [DecidableEq V] {s t : V}
    (hu : u ∉ T) (ht : t ∈ T) (he : L t ≠ L s) :
    left (insert u T) (addPoint L s u) < left T L := by
  have hl : ∀ x ∈ T, addPoint L s u x = L x :=
    fun x hx => if_neg (show x ≠ u from fun h => hu (h ▸ hx))
  refine decreases (x := t) (y := u) ?_ ⟨Or.inr ht, Or.inl rfl, ?_⟩ (fun h => hu h.2.1)
  · rintro a b ⟨ha, hb, h⟩
    exact ⟨Or.inr ha, Or.inr hb, by rwa [hl a ha, hl b hb]⟩
  · rw [hl t ht]
    simpa [addPoint] using he

/-- Sufficient direction of Mader's disjoint paths theorem. The induction
follows A. Schrijver, A short proof of Mader's S-paths theorem (2001),
Part II. We retain connected sets instead of specifying walks. -/
theorem packing [Fintype V] (h : price G T L m) : Packing G (diff T L) m := by
  classical
  generalize hn : left T L = n
  induction n using Nat.strong_induction_on generalizing G ι T L with
  | h n ih =>
    by_cases hi : Set.InjOn L T
    · have h0 := Gallai.packing G T m (fun W f he =>
        h W T f L Set.Subset.rfl (fun _ _ => rfl)
          (fun x hx y hy e hn => False.elim (hn (he x hx y hy e))))
      exact pack_mono h0 le_rfl fun _ _ he =>
        ⟨he.1, he.2.1, fun hl => he.2.2 (hi he.1 he.2.1 hl)⟩
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨s, hs, t, ht, he, hne⟩ := hi
    by_cases hall : ∀ x ∈ T, L x = L s
    · rw [price_const h s hall]
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    push Not at hall
    obtain ⟨r, hr, hr'⟩ := hall
    have hpr := price_prune h
    have hsplit := ih _ ((mark_lt hs ht hne he).trans_eq hn) (price_split hpr s) rfl
    have hnew : ∀ u ∉ T, Packing (prune G T L) (diff (insert u T) (addPoint L s u)) m :=
      fun u hu => ih _ ((add_lt hu hr hr').trans_eq hn) (price_add hpr s hu) rfl
    exact pack_mono (combine (G := prune G T L) (T := T) (L := L) s
      (fun _ hx _ hy e => e.2 hx hy) hsplit hnew)
      (fun _ _ e => e.1) (fun _ _ h => h)

end Paths

namespace Toll

-- A counting bound for the three colours of terminal. The same argument
-- allows extra boundary vertices, including vertices of the terminal colours.

def slice {ι : Type} (A : Set V) (f : V → ι) (i : ι) : Set V :=
  {x | x ∈ A ∧ f x = i}

lemma sum_slices [Finite V] {ι : Type} [Fintype ι] (A : Set V) (f : V → ι) :
    (∑ i, (slice A f i).ncard) = A.ncard := by
  have hu : (⋃ i, slice A f i) = A := by
    ext x
    exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec.1,
      fun hx => Set.mem_iUnion.mpr ⟨f x, hx, rfl⟩⟩
  rw [Gallai.sum_parts (slice A f) (fun _ _ hij => Set.disjoint_left.mpr
    fun _ hx hy => hij (hx.2.symm.trans hy.2)), hu]

structure Boundary {ι : Type} (G : SimpleGraph V) (A W : Set V) (d : V → ι) (f : V → V) (k : ℕ) : Prop where
  free : ∀ x ∈ A, x ∉ W
  conn : ∀ D : Set V, D.ncard < k → (G.induce (W ∪ D)ᶜ).Connected
  other : ∀ c, k ≤ (A \ slice A d c).ncard
  cross : ∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x ≠ f y → x ∈ A ∧ y ∈ A ∧ d x = d y

variable {ι : Type} {A W : Set V} {d : V → ι} {f : V → V} {k : ℕ}

-- If no single remaining part mixes c with another colour, crossing
-- edges cannot carry a path from c to any other colour either.
lemma separate [Finite V] (h : Boundary G A W d f k) (c : ι)
    (D : Set V) (hd : D.ncard < k)
    (hs : ∀ x ∈ A, x ∉ D → d x = c → ∀ y ∈ A, y ∉ D → f x = f y → d y = c) :
    slice A d c ⊆ D := by
  rintro x ⟨hx, hxc⟩
  by_contra hxd
  obtain ⟨y, ⟨hy, hyc⟩, hyd⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (hd.trans_le (h.other c))
  let P := fun z => ∃ u ∈ A, u ∉ D ∧ d u = c ∧ f u = f z
  have step : ∀ a ∈ (W ∪ D)ᶜ, ∀ b ∈ (W ∪ D)ᶜ, G.Adj a b → P a → P b := by
    rintro a ha b hb e ⟨u, hu, hud, huc, hua⟩
    by_cases hab : f a = f b
    · exact ⟨u, hu, hud, huc, hua.trans hab⟩
    obtain ⟨haA, hbA, he⟩ := h.cross a (fun h' => ha (.inl h')) b (fun h' => hb (.inl h')) e hab
    exact ⟨b, hbA, fun h' => hb (.inr h'), he.symm.trans
      (hs u hu hud huc a haA (fun h' => ha (.inr h')) hua), rfl⟩
  have hxs : x ∈ (W ∪ D)ᶜ := fun h' => h'.elim (h.free x hx) hxd
  have hys : y ∈ (W ∪ D)ᶜ := fun h' => h'.elim (h.free y hy) hyd
  obtain ⟨u, hu, hud, huc, huy⟩ :=
    Paths.prop (h.conn D hd) P hxs ⟨x, hx, hxd, hxc, rfl⟩ step hys
  exact hyc ⟨hy, hs u hu hud huc y hy hyd huy⟩

-- In each part, delete the smaller side of the cut by colour c.
lemma small_colour [Fintype V] (h : Boundary G A W d f k) (c : ι)
    (hc : (∑ i, (slice A f i).ncard / 2) < k) : (slice A d c).ncard < k := by
  let Z := slice A d c
  let P := slice A f
  let D := fun i => if (P i ∩ Z).ncard ≤ (P i \ Z).ncard then P i ∩ Z else P i \ Z
  have hp (i : V) : D i ⊆ P i := by
    unfold D
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.sdiff_subset
  have hd : (⋃ i, D i).ncard < k := by
    rw [← Gallai.sum_parts D (fun i j hij => Set.disjoint_left.mpr fun x hx hy =>
      hij ((hp i hx).2.symm.trans (hp j hy).2))]
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) hc
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (P i) Z
    change (D i).ncard ≤ (P i).ncard / 2
    unfold D
    split_ifs <;> omega
  refine lt_of_le_of_lt (Set.ncard_le_ncard (separate h c _ hd ?_)) hd
  intro x hx hxd hxc y hy hyd hxy
  by_cases hi : (P (f x) ∩ Z).ncard ≤ (P (f x) \ Z).ncard
  · apply False.elim
    apply hxd
    apply Set.mem_iUnion.mpr
    exact ⟨f x, by rw [show D (f x) = P (f x) ∩ Z from if_pos hi]; exact ⟨⟨hx, rfl⟩, hx, hxc⟩⟩
  · by_contra hyc
    apply hyd
    apply Set.mem_iUnion.mpr
    exact ⟨f x, by
      rw [show D (f x) = P (f x) \ Z from if_neg hi]
      exact ⟨⟨hy, hxy.symm⟩, fun hz => hyc hz.2⟩⟩

lemma no_interior [Finite V] (h : Boundary G A W d f k) (ha : k ≤ A.ncard)
    {i : V} (hi : (slice A f i).ncard < k) (x : V) (hx : x ∉ W) (hxi : f x = i) :
    x ∈ slice A f i := by
  by_contra hxp
  obtain ⟨y, hy, hyp⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hi.trans_le ha)
  have hxs : x ∈ (W ∪ slice A f i)ᶜ := fun e => e.elim hx hxp
  have hys : y ∈ (W ∪ slice A f i)ᶜ := fun e => e.elim (h.free y hy) hyp
  refine hyp ⟨hy, Paths.prop (h.conn _ hi) (fun z => f z = i) hxs hxi ?_ hys⟩
  intro a ha' b hb e hai
  by_cases he : f a = f b
  · exact he.symm.trans hai
  have haA := (h.cross a (fun e' => ha' (.inl e')) b (fun e' => hb (.inl e')) e he).1
  exact (ha' (.inr ⟨haA, hai⟩)).elim

-- A colour with fewer than k vertices can occur only in parts of size at least 4.
lemma fibre_size [Finite V] (h : Boundary G A W d f k) (hk : 4 ≤ k) (ha : k ≤ A.ncard)
    (hmin : ∀ v, W.ncard + k + 1 ≤ (G.neighborSet v).ncard) (c : ι)
    (hc : (slice A d c).ncard < k) (x : V) (hx : x ∈ slice A d c) :
    4 ≤ (slice A f (f x)).ncard := by
  by_contra hsmall
  let P := slice A f (f x)
  let Z := slice A d c
  have hp : P.ncard < k := by change ¬4 ≤ P.ncard at hsmall; omega
  have hxp : x ∈ P := ⟨hx.1, rfl⟩
  have sub : G.neighborSet x ⊆ W ∪ ((P \ {x}) ∪ (Z \ {x})) := by
    intro y hy
    have hxy : G.Adj x y := hy
    by_cases hw : y ∈ W
    · exact Or.inl hw
    by_cases heq : f x = f y
    · exact Or.inr (Or.inl ⟨no_interior h ha hp y hw heq.symm, hxy.ne.symm⟩)
    obtain ⟨_, hyA, he⟩ := h.cross x (h.free x hx.1) y hw hxy heq
    exact Or.inr (Or.inr ⟨⟨hyA, he.symm.trans hx.2⟩, hxy.ne.symm⟩)
  have hu := (hmin x).trans ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))
  have hv := Set.ncard_union_le (P \ {x}) (Z \ {x})
  have hp' := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxp)
  have hz' := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr (show x ∈ Z from hx))
  rw [Set.ncard_singleton] at hp' hz'
  change ¬4 ≤ P.ncard at hsmall
  change Z.ncard < k at hc
  omega

lemma charge {d : V → Fin 3} [Fintype V] (h : Boundary G A W d f k)
    (hk : k ≤ 6) (ha : 2 * k + 1 ≤ A.ncard)
    (hmin : ∀ v, W.ncard + k + 1 ≤ (G.neighborSet v).ncard) :
    k ≤ ∑ i, (slice A f i).ncard / 2 := by
  by_contra! hcost
  have hs := small_colour h
  have h4 : 4 ≤ k := by
    have h0 := hs 0 hcost
    have h1 := hs 1 hcost
    have h2 := hs 2 hcost
    have ht := sum_slices A d
    rw [Fin.sum_univ_three] at ht
    omega
  have hf (i : V) : 2 * (slice A f i).ncard ≤ 5 * ((slice A f i).ncard / 2) := by
    rcases (slice A f i).eq_empty_or_nonempty with he | ⟨x, hx, hxi⟩
    · rw [he, Set.ncard_empty]
    · have hlarge := fibre_size h h4 (by omega) hmin (d x) (hs _ hcost) x ⟨hx, rfl⟩
      rw [hxi] at hlarge
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_slices] at hsum
  omega

lemma via_boundary [Fintype V] {t : ℕ} (hr : Robust G t)
    (T : Set V) (d : V → ι)
    (hclass : ∀ i, {x | x ∈ T ∧ d x = i}.ncard + t ≤ T.ncard)
    (W B : Set V) (f : V → V) (hTB : T ⊆ B)
    (he : ∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x ≠ f y → x ∈ B ∧ y ∈ B ∧ d x = d y)
    (aux : ∀ k : ℕ, W.ncard + k = t → Boundary G (B \ W) W d f k →
      k ≤ ∑ i, (slice (B \ W) f i).ncard / 2) :
    t ≤ cost W B f := by
  let k := t - W.ncard
  let A := B \ W
  by_cases hw : t ≤ W.ncard
  · exact hw.trans (Nat.le_add_right _ _)
  have ht' : W.ncard + k = t := by omega
  have h : Boundary G A W d f k := by
    refine ⟨fun _ hx => hx.2, ?_, ?_, ?_⟩
    · intro D hd
      apply hr
      have := Set.ncard_union_le W D
      omega
    · intro c
      have sub : T ⊆ W ∪ ({x | x ∈ T ∧ d x = c} ∪ (A \ slice A d c)) := by
        intro x hx
        by_cases hW : x ∈ W
        · exact Or.inl hW
        by_cases hc : d x = c
        · exact Or.inr (Or.inl ⟨hx, hc⟩)
        exact Or.inr (Or.inr ⟨⟨hTB hx, hW⟩, fun h' => hc h'.2⟩)
      have hu := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
      have hv := Set.ncard_union_le {x | x ∈ T ∧ d x = c} (A \ slice A d c)
      have := hclass c
      omega
    · intro x hx y hy hxy hne
      obtain ⟨xb, yb, e⟩ := he x hx y hy hxy hne
      exact ⟨⟨xb, hx⟩, ⟨yb, hy⟩, e⟩
  have hc := aux k ht' h
  have hi (i : V) : slice (B \ W) f i = {x | x ∉ W ∧ x ∈ B ∧ f x = i} := by
    ext x
    simp [slice, and_assoc, and_left_comm]
  unfold cost
  rw [← ht']
  exact Nat.add_le_add_left (by simpa only [hi] using hc) _

theorem bound [Fintype V] (G : SimpleGraph V) (t : ℕ) (ht : t ≤ 6)
    (hr : Robust G t) (hmin : ∀ v, t + 1 ≤ (G.neighborSet v).ncard)
    (T : Set V) (d : V → Fin 3) (htot : 2 * t + 1 = T.ncard)
    (hclass : ∀ i, {x | x ∈ T ∧ d x = i}.ncard ≤ t + 1)
    (W B : Set V) (f : V → V) (hTB : T ⊆ B)
    (he : ∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x ≠ f y → x ∈ B ∧ y ∈ B ∧ d x = d y) :
    t ≤ cost W B f := by
  apply via_boundary hr T d (fun i => by have := hclass i; omega) W B f hTB he
  intro k hk h
  apply charge h (by omega) _ (by rw [hk]; exact hmin)
  have hu := Set.ncard_le_ncard_sdiff_add_ncard B W
  have hv := Set.ncard_le_ncard hTB
  omega

-- The same cut gives the two-disjoint-paths case without a degree assumption.
theorem two [Fintype V] (G : SimpleGraph V) (hr : Robust G 2)
    (T : Set V) (d : V → Bool) (htot : T.ncard = 4)
    (hclass : ∀ i, {x | x ∈ T ∧ d x = i}.ncard = 2)
    (W B : Set V) (f : V → V) (hTB : T ⊆ B)
    (he : ∀ x ∉ W, ∀ y ∉ W, G.Adj x y → f x ≠ f y → x ∈ B ∧ y ∈ B ∧ d x = d y) :
    2 ≤ cost W B f := by
  apply via_boundary hr T d (fun i => by rw [hclass i, htot]) W B f hTB he
  intro k hk h
  by_contra! hc
  have hs := small_colour h false hc
  have sub : {x | x ∈ T ∧ d x = false} ⊆ W ∪ slice (B \ W) d false := by
    rintro x ⟨hx, hd⟩
    by_cases hw : x ∈ W
    · exact Or.inl hw
    · exact Or.inr ⟨⟨hTB hx, hw⟩, hd⟩
  have hu := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  rw [hclass] at hu
  omega

end Toll

namespace Link

open Paths

variable {S A B C : Set V} {t : ℕ}

/-- Induced subgraph connectivity commutes with viewing a subset of
a subtype in the ambient graph. -/
lemma up {D : Set V} {Q : Set D} (hc : ((G.induce D).induce Q).Connected) :
    (G.induce (Subtype.val '' Q)).Connected := by
  let φ : (G.induce D).induce Q →g G.induce (Subtype.val '' Q) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} h => h⟩
  apply hc.map φ
  rintro ⟨x, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

lemma robust_induce (hr : Robust G 7) (hs : S.ncard + t ≤ 7) :
    Robust (G.induce Sᶜ) t := by
  intro W hw
  let R := (S ∪ (Subtype.val '' W))ᶜ
  have hc : (G.induce R).Connected := by
    apply hr
    have h := Set.ncard_union_le S (Subtype.val '' W)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
    omega
  have h1 : ∀ x : R, x.val ∈ Sᶜ := fun x hx => x.property (.inl hx)
  have h2 : ∀ x : R, (⟨x.val, h1 x⟩ : ↥Sᶜ) ∈ Wᶜ :=
    fun x hx => x.property (.inr ⟨⟨x.val, h1 x⟩, hx, rfl⟩)
  let φ : G.induce R →g (G.induce Sᶜ).induce Wᶜ :=
    ⟨fun x => ⟨⟨x.val, h1 x⟩, h2 x⟩, fun {_ _} h => h⟩
  apply hc.map φ
  rintro ⟨x, hx⟩
  have hxr : x.val ∈ R := by
    rintro (hm | ⟨y, hy, he⟩)
    · exact x.property hm
    · exact hx ((Subtype.ext he : y = x) ▸ hy)
  exact ⟨⟨_, hxr⟩, rfl⟩

lemma min_induce [Finite V] (hmin : ∀ v, 8 ≤ (G.neighborSet v).ncard)
    (hs : S.ncard + t ≤ 7) (v : ↥Sᶜ) : t + 1 ≤ ((G.induce Sᶜ).neighborSet v).ncard := by
  have h : G.neighborSet v.val ⊆ S ∪ Subtype.val '' (G.induce Sᶜ).neighborSet v := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inl hxs
    · exact Or.inr ⟨⟨x, hxs⟩, hx, rfl⟩
  have hd := (hmin v.val).trans ((Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hd
  omega

lemma pre_card {U : Set V} (h : Disjoint S U) :
    ((Subtype.val : ↥Sᶜ → V) ⁻¹' U).ncard = U.ncard := by
  apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
  intro x hx
  exact ⟨⟨x, Set.disjoint_right.mp h hx⟩, rfl⟩

/-- Lift the disjoint connected sets back after deleting S. -/
lemma outside {R : V → V → Prop}
    (h : Packing (G.induce Sᶜ) (fun a b => R a.val b.val) t) :
    ∃ P : Fin t → Set V, separate P ∧
      ∀ i, (G.induce (P i)).Connected ∧ Disjoint S (P i) ∧
        ∃ x ∈ P i, ∃ y ∈ P i, R x y := by
  obtain ⟨Q, hq, hd⟩ := h
  refine ⟨fun i => Subtype.val '' Q i, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact Set.disjoint_left.mp (hd i j hij) ha ((Subtype.ext he : b = a) ▸ hb)
  · intro i
    obtain ⟨hc, x, hx, y, hy, hxy⟩ := hq i
    refine ⟨up hc, ?_, x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
    exact Set.disjoint_right.mpr (by rintro _ ⟨z, _, rfl⟩; exact z.property)

lemma price_on_three [Fintype V] (ht : t ≤ 6)
    (hr : Robust G t) (hmin : ∀ v, t + 1 ≤ (G.neighborSet v).ncard)
    (T : Set V) (L : V → Fin 3) (htot : 2 * t + 1 = T.ncard)
    (hclass : ∀ i, {x | x ∈ T ∧ L x = i}.ncard ≤ t + 1) :
    price G T L t := by
  intro W B f d hTB hd he
  apply Toll.bound G t ht hr hmin T d htot _ W B f hTB he
  intro i
  refine (Set.ncard_le_ncard ?_).trans (hclass i)
  exact fun x hx => ⟨hx.1, (hd x hx.1).symm.trans hx.2⟩

lemma price_on_two [Fintype V] (hr : Robust G 2) (T : Set V) (L : V → Bool)
    (htot : T.ncard = 4) (hclass : ∀ i, {x | x ∈ T ∧ L x = i}.ncard = 2) :
    price G T L 2 := by
  intro W B f d hTB hd he
  apply Toll.two G hr T d htot _ W B f hTB he
  intro i
  have h : {x | x ∈ T ∧ d x = i} = {x | x ∈ T ∧ L x = i} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right (fun hx => by rw [hd x hx])
  exact (congrArg Set.ncard h).trans (hclass i)

lemma two_paths [Fintype V] (hr : Robust G 7) (S A B : Set V)
    (hs : S.ncard ≤ 5) (ha : A.ncard = 2) (hb : B.ncard = 2)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hab : Disjoint A B) :
    ∃ P Q : Set V, (G.induce P).Connected ∧ (G.induce Q).Connected ∧
      Disjoint P Q ∧ Disjoint S P ∧ Disjoint S Q ∧ (P ∩ A).Nonempty ∧
      (P ∩ B).Nonempty ∧ (Q ∩ A).Nonempty ∧ (Q ∩ B).Nonempty := by
  classical
  let T := A ∪ B
  let L : V → Bool := fun x => decide (x ∈ A)
  let π : ↥Sᶜ → V := Subtype.val
  have hl : ∀ x ∈ B, L x = false :=
    fun x hx => decide_eq_false (Set.disjoint_right.mp hab hx)
  have ht : Disjoint S T := Set.disjoint_union_right.mpr ⟨hsa, hsb⟩
  have htot : (π ⁻¹' T).ncard = 4 := by
    rw [pre_card ht, Set.ncard_union_eq hab, ha, hb]
  have hclass : ∀ i : Bool, {x | x ∈ π ⁻¹' T ∧ L (π x) = i}.ncard = 2 := by
    intro i
    cases i
    · have he : {x | x ∈ π ⁻¹' T ∧ L (π x) = false} = π ⁻¹' B := by
        ext x
        constructor
        · rintro ⟨h, hn⟩
          exact Or.resolve_left (show π x ∈ A ∨ π x ∈ B from h)
            (of_decide_eq_false hn)
        · intro h
          exact ⟨Or.inr h, hl _ h⟩
      rw [he, pre_card hsb, hb]
    · have he : {x | x ∈ π ⁻¹' T ∧ L (π x) = true} = π ⁻¹' A := by
        ext x
        exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨Or.inl h, decide_eq_true h⟩⟩
      rw [he, pre_card hsa, ha]
  have hr' := robust_induce (S := S) (t := 2) hr (by omega)
  have pk := packing (price_on_two hr' (π ⁻¹' T) (L ∘ π) htot hclass)
  obtain ⟨P, hP, hp⟩ := outside (S := S) (R := diff T L) pk
  have hits : ∀ i, (P i ∩ A).Nonempty ∧ (P i ∩ B).Nonempty := by
    intro i
    obtain ⟨x, hx, y, hy, hxt, hyt, hn⟩ := (hp i).2.2
    rcases hxt with hxa | hxb <;> rcases hyt with hya | hyb
    · exact False.elim (hn ((decide_eq_true hxa).trans (decide_eq_true hya).symm))
    · exact ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩
    · exact ⟨⟨y, hy, hya⟩, ⟨x, hx, hxb⟩⟩
    · exact False.elim (hn ((hl _ hxb).trans (hl _ hyb).symm))
  exact ⟨P 0, P 1, (hp 0).1, (hp 1).1, hP 0 1 (by decide), (hp 0).2.1,
    (hp 1).2.1, (hits 0).1, (hits 0).2, hits 1⟩

/-- A set meeting at least two of the three specified cliques. -/
def spans (A B C P : Set V) : Prop :=
  ((P ∩ A).Nonempty ∧ (P ∩ B).Nonempty) ∨
  ((P ∩ A).Nonempty ∧ (P ∩ C).Nonempty) ∨
  ((P ∩ B).Nonempty ∧ (P ∩ C).Nonempty)

lemma spans_mono {A' B' C' P : Set V} (ha : A ⊆ A') (hb : B ⊆ B') (hc : C ⊆ C')
    (h : spans A B C P) : spans A' B' C' P := by
  have up' : ∀ {X Y : Set V}, X ⊆ Y → (P ∩ X).Nonempty → (P ∩ Y).Nonempty :=
    fun sub hh => hh.mono (fun _ h => ⟨h.1, sub h.2⟩)
  exact h.imp (And.imp (up' ha) (up' hb)) (Or.imp (And.imp (up' ha) (up' hc))
    (And.imp (up' hb) (up' hc)))

lemma spans_diff {L : V → Fin 3} {P : Set V}
    (hla : ∀ x ∈ A, L x = 0) (hlb : ∀ x ∈ B, L x = 1) (hlc : ∀ x ∈ C, L x = 2)
    (h : ∃ x ∈ P, ∃ y ∈ P, diff (A ∪ B ∪ C) L x y) : spans A B C P := by
  obtain ⟨x, hx, y, hy, hxt, hyt, hn⟩ := h
  rcases hxt with (hxa | hxb) | hxc <;> rcases hyt with (hya | hyb) | hyc
  · exact False.elim (hn ((hla _ hxa).trans (hla _ hya).symm))
  · exact Or.inl ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩
  · exact Or.inr (Or.inl ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyc⟩⟩)
  · exact Or.inl ⟨⟨y, hy, hya⟩, ⟨x, hx, hxb⟩⟩
  · exact False.elim (hn ((hlb _ hxb).trans (hlb _ hyb).symm))
  · exact Or.inr (Or.inr ⟨⟨x, hx, hxb⟩, ⟨y, hy, hyc⟩⟩)
  · exact Or.inr (Or.inl ⟨⟨y, hy, hya⟩, ⟨x, hx, hxc⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨y, hy, hyb⟩, ⟨x, hx, hxc⟩⟩)
  · exact False.elim (hn ((hlc _ hxc).trans (hlc _ hyc).symm))

theorem three [Fintype V] (hr : Robust G 7) (hmin : ∀ v, 8 ≤ (G.neighborSet v).ncard)
    (ht : t ≤ 6) (hs : S.ncard + t ≤ 7)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hsc : Disjoint S C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (htot : A.ncard + B.ncard + C.ncard = 2*t+1)
    (ha : A.ncard ≤ t+1) (hb : B.ncard ≤ t+1) (hc : C.ncard ≤ t+1) :
    ∃ P : Fin t → Set V, separate P ∧
      ∀ i, (G.induce (P i)).Connected ∧ Disjoint S (P i) ∧ spans A B C (P i) := by
  classical
  let T := A ∪ B ∪ C
  let L := fun x : V => if x ∈ A then (0 : Fin 3) else if x ∈ B then 1 else 2
  let π : ↥Sᶜ → V := Subtype.val
  have hla : ∀ x ∈ A, L x = 0 := fun _ hx => if_pos hx
  have hlb : ∀ x ∈ B, L x = 1 := by
    intro x hx
    simp [L, Set.disjoint_right.mp hab hx, hx]
  have hlc : ∀ x ∈ C, L x = 2 := by
    intro x hx
    simp [L, Set.disjoint_right.mp hac hx, Set.disjoint_right.mp hbc hx]
  have hd : Disjoint S T :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hsa, hsb⟩, hsc⟩
  have htt : 2*t+1 = (π ⁻¹' T).ncard := by
    rw [pre_card hd, Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hac, hbc⟩),
      Set.ncard_union_eq hab, htot]
  have hbase : ∀ i : Fin 3, {x | x ∈ T ∧ L x = i}.ncard ≤ t+1 := by
    intro i
    fin_cases i
    · refine (Set.ncard_le_ncard ?_).trans ha
      rintro x ⟨((hx | hx) | hx), h⟩
      · exact hx
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) ((hlb x hx).symm.trans h))
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) ((hlc x hx).symm.trans h))
    · refine (Set.ncard_le_ncard ?_).trans hb
      rintro x ⟨((hx | hx) | hx), h⟩
      · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) ((hla x hx).symm.trans h))
      · exact hx
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) ((hlc x hx).symm.trans h))
    · refine (Set.ncard_le_ncard ?_).trans hc
      rintro x ⟨((hx | hx) | hx), h⟩
      · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) ((hla x hx).symm.trans h))
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ((hlb x hx).symm.trans h))
      · exact hx
  have hclass : ∀ i, {x | x ∈ π ⁻¹' T ∧ L (π x) = i}.ncard ≤ t+1 := by
    intro i
    let U := {x | x ∈ T ∧ L x = i}
    change (π ⁻¹' U).ncard ≤ t+1
    rw [pre_card (hd.mono_right (show U ⊆ T from fun _ h => h.1))]
    exact hbase i
  have pk := packing (price_on_three ht (robust_induce hr hs) (min_induce hmin hs)
    (π ⁻¹' T) (L ∘ π) htt hclass)
  obtain ⟨P, hP, hp⟩ := outside (S := S) (R := diff T L) pk
  exact ⟨P, hP, fun i => ⟨(hp i).1, (hp i).2.1, spans_diff hla hlb hlc (hp i).2.2⟩⟩

end Link

namespace Branches

open Paths Link

variable {A B C P Q : Set V} {u v : V}

def edge (G : SimpleGraph V) (P Q : Set V) : Prop :=
  ∃ a ∈ P, ∃ b ∈ Q, G.Adj a b

lemma edge.swap (h : edge G P Q) : edge G Q P := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  exact ⟨b, hb, a, ha, e.symm⟩

/-- Add a seventh branch to six pairwise adjacent branches. -/
lemma seven {I : Type} [Fintype I] (hi : Fintype.card I = 6)
    (U : Set V) (p : I → Set V) (hu : (G.induce U).Connected)
    (hp : ∀ i, (G.induce (p i)).Connected ∧ Disjoint U (p i) ∧ edge G U (p i))
    (he : ∀ i j, i ≠ j → Disjoint (p i) (p j) ∧ edge G (p i) (p j)) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  let f : Option I → Set V
    | none => U
    | some i => p i
  have hf : ∀ i, (G.induce (f i)).Connected := by
    rintro (_ | i)
    · exact hu
    · exact (hp i).1
  have hdis : ∀ i j, i ≠ j → Disjoint (f i) (f j) ∧ edge G (f i) (f j) := by
    rintro (_ | i) (_ | j) h
    · exact False.elim (h rfl)
    · exact (hp j).2
    · exact ⟨(hp i).2.1.symm, (hp i).2.2.swap⟩
    · exact he i j (fun hij => h (congrArg some hij))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Option I) = 7 by
    rw [Fintype.card_option, hi])).symm
  refine ⟨f ∘ e, ?_, fun i => hf (e i), fun i j h => (hdis _ _ (e.injective.ne h)).1,
    fun i j h => (hdis _ _ (e.injective.ne h.ne)).2⟩
  intro i
  obtain ⟨⟨a, ha⟩⟩ := (hf (e i)).nonempty
  exact ⟨a, ha⟩

lemma no_six [Fintype V] (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (hr : Robust G 7) (hmin : ∀ w, 8 ≤ (G.neighborSet w).ncard)
    (S : Set V) (hs : S.ncard = 6) (hc : G.IsClique S) : False := by
  classical
  have hi : Fintype.card S = 6 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs]
  apply hno
  apply seven hi Sᶜ (fun s => {s.val}) (hr S (by omega))
  · intro s
    have hlt : S.ncard < (G.neighborSet s.val).ncard := by
      have := hmin s.val
      omega
    obtain ⟨x, hx, hxs⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    exact ⟨singleton_conn G _, Set.disjoint_singleton_right.mpr (fun h => h s.property),
      x, hxs, s.val, rfl, (show G.Adj s.val x from hx).symm⟩
  · intro i j h
    have hn : i.val ≠ j.val := fun he => h (Subtype.ext he)
    exact ⟨Set.disjoint_singleton.mpr hn, i.val, rfl, j.val, rfl, hc i.property j.property hn⟩

lemma common (hd : Disjoint P Q) (h : G.IsClique A)
    (ha : (P ∩ A).Nonempty) (hb : (Q ∩ A).Nonempty) : edge G P Q := by
  obtain ⟨a, hap, haa⟩ := ha
  obtain ⟨b, hbq, hba⟩ := hb
  exact ⟨a, hap, b, hbq, h haa hba (fun e => Set.disjoint_left.mp hd hap (e.symm ▸ hbq))⟩

lemma span_edge (hd : Disjoint P Q) (ha : G.IsClique A) (hb : G.IsClique B) (hc : G.IsClique C)
    (hp : spans A B C P) (hq : spans A B C Q) : edge G P Q := by
  rcases hp with ⟨pa, pb⟩ | ⟨pa, pc⟩ | ⟨pb, pc⟩ <;>
    rcases hq with ⟨qa, qb⟩ | ⟨qa, qc⟩ | ⟨qb, qc⟩
  · exact common hd ha pa qa
  · exact common hd ha pa qa
  · exact common hd hb pb qb
  · exact common hd ha pa qa
  · exact common hd ha pa qa
  · exact common hd hc pc qc
  · exact common hd hb pb qb
  · exact common hd hc pc qc
  · exact common hd hb pb qb

lemma span_centre (hs : A ∪ B = G.neighborSet u) (hp : spans A B C P) :
    edge G {u} P := by
  have hm : (P ∩ A).Nonempty ∨ (P ∩ B).Nonempty :=
    hp.elim (fun h => Or.inl h.1) (fun h => h.imp And.left And.left)
  rcases hm with ⟨x, hx, ha⟩ | ⟨x, hx, hb⟩
  · exact ⟨u, rfl, x, hx, show x ∈ G.neighborSet u from hs ▸ (Or.inl ha : x ∈ A ∪ B)⟩
  · exact ⟨u, rfl, x, hx, show x ∈ G.neighborSet u from hs ▸ (Or.inr hb : x ∈ A ∪ B)⟩

/-- A family meeting two of three cliques forms the branches of a clique
minor. Each branch meets the neighbourhood of u as well. -/
lemma six_spanning {I : Type} [Fintype I] (hi : Fintype.card I = 6)
    (ha : G.IsClique A) (hb : G.IsClique B) (hc : G.IsClique C)
    (hs : A ∪ B = G.neighborSet u) (p : I → Set V)
    (hp : ∀ i, (G.induce (p i)).Connected ∧ u ∉ p i ∧ spans A B C (p i))
    (hd : ∀ i j, i ≠ j → Disjoint (p i) (p j)) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G :=
  seven hi {u} p (singleton_conn _ _) (fun i => ⟨(hp i).1,
    Set.disjoint_singleton_left.mpr (hp i).2.1, span_centre hs (hp i).2.2⟩)
    fun i j h => ⟨hd i j h, span_edge (hd i j h) ha hb hc (hp i).2.2 (hp j).2.2⟩

lemma glue [Fintype V] {R : Set V} {t : ℕ}
    (ha : G.IsClique A) (hb : G.IsClique B) (hc : G.IsClique C)
    (hs : A ∪ B = G.neighborSet u) (hR : R ⊆ (A ∪ B) ∩ C) (hsize : R.ncard + t = 6)
    (p : Fin t → Set V) (hd : separate p)
    (hp : ∀ i, (G.induce (p i)).Connected ∧ Disjoint (insert u R) (p i) ∧
      spans (A \ R) (B \ R) (C \ R) (p i)) : IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  classical
  let I := R ⊕ Fin t
  let q : I → Set V
    | .inl x => {x.val}
    | .inr i => p i
  have hi : Fintype.card I = 6 := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hsize]
  apply six_spanning hi ha hb hc hs q
  · rintro (x | i)
    · have hm := hR x.property
      have hu : u ≠ x.val := (show G.Adj u x.val from (show x.val ∈ G.neighborSet u from hs ▸ hm.1)).ne
      refine ⟨singleton_conn _ _, hu, Or.inr ?_⟩
      rcases hm.1 with hx | hx
      · exact Or.inl ⟨⟨_, rfl, hx⟩, ⟨_, rfl, hm.2⟩⟩
      · exact Or.inr ⟨⟨_, rfl, hx⟩, ⟨_, rfl, hm.2⟩⟩
    · exact ⟨(hp i).1, Set.disjoint_left.mp (hp i).2.1 (Set.mem_insert u R),
        spans_mono Set.sdiff_subset Set.sdiff_subset Set.sdiff_subset (hp i).2.2⟩
  · rintro (x | i) (y | j) hn
    · exact Set.disjoint_singleton.mpr (fun e => hn (congrArg Sum.inl (Subtype.ext e)))
    · exact Set.disjoint_singleton_left.mpr
        (Set.disjoint_left.mp (hp j).2.1 (Or.inr x.property))
    · exact Set.disjoint_singleton_right.mpr
        (Set.disjoint_left.mp (hp i).2.1 (Or.inr y.property))
    · exact hd i j (fun e => hn (congrArg Sum.inr e))

/-- If C is a five-clique missing the centre of the two four-cliques,
then C has at least four vertices in their union. Otherwise use the
r common vertices as singleton branches, and pack 6 - r more branches
between the remaining parts of the three cliques. -/
theorem overlap [Fintype V] (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (hr : Robust G 7) (hmin : ∀ w, 8 ≤ (G.neighborSet w).ncard)
    (ha : G.IsClique A) (hb : G.IsClique B) (hc : G.IsClique C)
    (hab : Disjoint A B) (hs : A ∪ B = G.neighborSet u) (hu : u ∉ C)
    (hA : A.ncard = 4) (hB : B.ncard = 4) (hC : C.ncard = 5) :
    4 ≤ ((A ∪ B) ∩ C).ncard := by
  classical
  by_contra! hlt
  let R := (A ∪ B) ∩ C
  let t := 6 - R.ncard
  have hr3 : R.ncard ≤ 3 := by unfold R; omega
  have ht : R.ncard + t = 6 := by omega
  have hun : u ∉ A ∪ B := by
    rw [hs]
    exact fun h => (show G.Adj u u from h).ne rfl
  have hs' : (insert u R).ncard + t ≤ 7 := by
    have := Set.ncard_insert_le u R
    omega
  have hdis : ∀ X : Set V, u ∉ X → Disjoint (insert u R) (X \ R) := by
    intro X hx
    refine Set.disjoint_left.mpr ?_
    rintro x (rfl | h) h'
    · exact hx h'.1
    · exact h'.2 h
  have hsa := hdis A fun hx => hun (Or.inl hx)
  have hsb := hdis B fun hx => hun (Or.inr hx)
  have hsc := hdis C hu
  have hab' : Disjoint (A \ R) (B \ R) := hab.mono Set.sdiff_subset Set.sdiff_subset
  have hac : Disjoint (A \ R) (C \ R) := Set.disjoint_left.mpr
    fun _ h h' => h.2 ⟨Or.inl h.1, h'.1⟩
  have hbc : Disjoint (B \ R) (C \ R) := Set.disjoint_left.mpr
    fun _ h h' => h.2 ⟨Or.inr h.1, h'.1⟩
  have hsum : (A \ R).ncard + (B \ R).ncard + R.ncard = 8 := by
    rw [← Set.ncard_union_eq hab', ← Set.union_sdiff_distrib,
      Set.ncard_sdiff_add_ncard_of_subset (show R ⊆ A ∪ B from Set.inter_subset_left),
      Set.ncard_union_eq hab, hA, hB]
  have hcs : (C \ R).ncard + R.ncard = 5 :=
    (Set.ncard_sdiff_add_ncard_of_subset (show R ⊆ C from Set.inter_subset_right)).trans hC
  have hleA : (A \ R).ncard ≤ A.ncard := Set.ncard_le_ncard Set.sdiff_subset
  have hleB : (B \ R).ncard ≤ B.ncard := Set.ncard_le_ncard Set.sdiff_subset
  obtain ⟨p, hd, hp⟩ := three hr hmin (by omega : t ≤ 6) hs' hsa hsb hsc
    hab' hac hbc (by omega) (by omega) (by omega) (by omega)
  exact hno (glue ha hb hc hs (Set.Subset.rfl : R ⊆ (A ∪ B) ∩ C) ht p hd hp)

/-- The five-clique consisting of v and a clique W in its neighbourhood
can meet N(u) only in W, and by the overlap bound it must meet all of W. -/
lemma half_subset [Fintype V] (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (hr : Robust G 7) (hmin : ∀ w, 8 ≤ (G.neighborSet w).ncard)
    (ha : G.IsClique A) (hb : G.IsClique B) (hab : Disjoint A B)
    (hs : A ∪ B = G.neighborSet u) (hA : A.ncard = 4) (hB : B.ncard = 4)
    (huv : u ≠ v) (hne : ¬ G.Adj u v)
    (hcv : C ⊆ G.neighborSet v) (hc : G.IsClique C) (hC : C.ncard = 4) :
    C ⊆ G.neighborSet u := by
  have hvn : v ∉ C := fun h => (show G.Adj v v from hcv h).ne rfl
  have hnv : u ∉ insert v C := fun h =>
    h.elim huv (fun hx => hne (show G.Adj v u from hcv hx).symm)
  have hcc : G.IsClique (insert v C) :=
    isClique_insert.mpr ⟨hc, fun _ hx _ => hcv hx⟩
  have hcnt : (insert v C).ncard = 5 := by rw [Set.ncard_insert_of_notMem hvn, hC]
  have hfour := overlap hno hr hmin ha hb hcc hab hs hnv hA hB hcnt
  rw [hs] at hfour
  have hsub : G.neighborSet u ∩ insert v C ⊆ C := by
    rintro x ⟨hx, rfl | hz⟩
    · exact False.elim (hne hx)
    · exact hz
  have he := Set.eq_of_subset_of_ncard_le hsub (hC.le.trans hfour)
  exact he.ge.trans Set.inter_subset_left

/-- In a contraction-critical graph a vertex cannot be coloured by copying
a distinct vertex. Deleting the former gives the colouring to pull back. -/
lemma no_copy [Fintype V] (hc : IsCritical8 G) (huv : u ≠ v)
    (hsub : G.neighborSet v ⊆ G.neighborSet u) : False := by
  classical
  let S := {x : V | x ≠ v}
  have hm : IsMinor (G.induce S) G := by
    refine ⟨fun i => {i.val}, fun i => ⟨i.val, rfl⟩, fun i => singleton_conn G _,
      fun i j hn => Set.disjoint_singleton.mpr (fun e => hn (Subtype.ext e)),
      fun i j e => ⟨i.val, rfl, j.val, rfl, e⟩⟩
  have hproper : ¬ Nonempty ((G.induce S) ≃g G) := by
    rintro ⟨e⟩
    have hlt : Fintype.card S < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (fun h => h rfl)
    exact hlt.ne (Fintype.card_congr e.toEquiv)
  let f : V → S := fun x => if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  have adj : ∀ {x y}, G.Adj x y → (G.induce S).Adj (f x) (f y) := by
    intro x y h
    by_cases hx : x = v
    · subst x
      have hy := h.ne.symm
      simp only [f, dite_true, hy, dite_false]
      exact hsub h
    by_cases hy : y = v
    · subst y
      simp only [f, hx, dite_false, dite_true]
      exact (show G.Adj u x from hsub h.symm).symm
    simp only [f, hx, hy, dite_false]
    exact h
  exact hc.1 (Colorable.of_hom (show G →g G.induce S from ⟨f, @adj⟩)
    (hc.2 S _ hm hproper))

end Branches

namespace Seven

/-!
We prove the required case of Mader's connectivity theorem. We adapt the
list and component argument from Lafferty, Liu, Rolek and Yu,
arXiv:2509.07144, Section 3. For the six-vertex cut with independence
number two, the double color class cannot merge with another class.
Consequently the two remaining singletons need just one common spare.
-/

abbrev Hue := Fin 7

def ProperOn (G : SimpleGraph V) (L : Set V) (c : V → Hue) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → c x ≠ c y

def Stable (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y

-- Closure under adjacent vertices, used also for induced components.
def ClosedIn (G : SimpleGraph V) (A : Set V) (P : V → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → P x → P y

def Together (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ P : V → Prop, ClosedIn G A P → ∀ x ∈ A, ∀ y ∈ A, P x → P y

lemma propagate {x y : V} (P : V → Prop)
    (h : ∀ u v, G.Adj u v → P u → P v) (hr : G.Reachable x y) : P x → P y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun hx => ih (h _ _ e hx)

lemma together_induce {A : Set V} (h : (G.induce A).Connected) : Together G A := by
  intro P hp x hx y hy
  exact propagate (fun z : A => P z.val) (fun u v => hp _ u.property _ v.property)
    (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩)

lemma get_component (G : SimpleGraph V) {A : Set V} {x : V} (hx : x ∈ A) :
    ∃ C ⊆ A, x ∈ C ∧ Together G C ∧ ClosedIn G A (· ∈ C) := by
  let C : Set V := {y | y ∈ A ∧ ∀ P : V → Prop, ClosedIn G A P → P x → P y}
  have hxC : x ∈ C := ⟨hx, fun _ _ h => h⟩
  have hc : ClosedIn G A (· ∈ C) := by
    intro u hu v hv huv huC
    exact ⟨hv, fun P hp h => hp u hu v hv huv (huC.2 P hp h)⟩
  refine ⟨C, fun _ h => h.1, hxC, ?_, hc⟩
  have spread : ∀ P : V → Prop, ClosedIn G C P → P x → ∀ y ∈ C, P y := by
    intro P hp h y hy
    apply (hy.2 (fun z => z ∈ C ∧ P z) ?_ ⟨hxC, h⟩).2
    intro u hu v hv huv huc
    have hvC := hc u hu v hv huv huc.1
    exact ⟨hvC, hp u huc.1 v hvC huv huc.2⟩
  intro P hp u hu v hv hpu
  apply spread P hp _ v hv
  by_contra hn
  exact spread (fun z => ¬ P z)
    (fun a ha b hb hab hna hpb => hna (hp b hb a ha hab.symm hpb)) hn u hu hpu

lemma Together.grow {A : Set V} {x y : V} (h : Together G A)
    (hx : x ∈ A) (he : G.Adj x y) : Together G (insert y A) := by
  intro P hp
  have hf : ClosedIn G A P := fun a ha b hb => hp a (.inr ha) b (.inr hb)
  have hy : y ∈ insert y A := .inl rfl
  intro a ha b hb hpa
  have hpx : P x := by
    rcases ha with rfl | ha
    · exact hp _ hy _ (.inr hx) he.symm hpa
    · exact h P hf _ ha _ hx hpa
  rcases hb with rfl | hb
  · exact hp _ (.inr hx) _ hy he hpx
  · exact h P hf _ hx _ hb hpx

lemma Together.constant {A : Set V} {d : V → Hue} (h : Together G A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → d x = d y) :
    ∀ x ∈ A, ∀ y ∈ A, d x = d y := by
  intro x hx y hy
  exact h (fun z => d x = d z)
    (fun u hu v hv huv e => e.trans (hc u hu v hv huv)) x hx y hy rfl

lemma Together.edge {A : Set V} (h : Together G A)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    ∃ u ∈ A, ∃ v ∈ A, G.Adj u v := by
  by_contra hn
  exact hne (h (fun z => x = z)
    (fun u hu v hv huv _ => False.elim (hn ⟨u, hu, v, hv, huv⟩)) x hx y hy rfl)

-- Contract all connected regions of one label in the indicated side.
lemma contract [Fintype V] (hc : IsCritical8 G) (L : Set V) {I : Type} (f : V → I)
    (hne : ∃ x ∈ L, ∃ y ∈ L, G.Adj x y ∧ f x = f y) :
    ∃ d : V → Hue, ∀ x y, G.Adj x y → (d x = d y ↔ x ∈ L ∧ y ∈ L ∧ f x = f y) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ L ∧ y ∈ L ∧ f x = f y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
  let K : SimpleGraph H.ConnectedComponent :=
    { Adj := fun a b => a ≠ b ∧ ∃ x ∈ a.supp, ∃ y ∈ b.supp, G.Adj x y
      symm := ⟨fun _ _ ⟨h, x, hx, y, hy, he⟩ => ⟨h.symm, y, hy, x, hx, he.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hm : IsMinor K G := by
    refine ⟨fun a => a.supp, fun a => a.nonempty_supp, ?_, ?_, fun _ _ h => h.2⟩
    · intro a
      exact Connected.mono (G := H.induce a.supp) (fun _ _ h => h.1) a.connected_toSimpleGraph
    · intro a b h
      exact Set.disjoint_left.mpr (fun z ha hb => h (ConnectedComponent.eq_of_common_vertex ha hb))
  have hp : ¬ Nonempty (K ≃g G) := by
    rintro ⟨e⟩
    let _ := Fintype.ofFinite H.ConnectedComponent
    have hsur : Function.Surjective H.connectedComponentMk := fun a => a.nonempty_supp
    have hinj : ¬ Function.Injective H.connectedComponentMk := by
      obtain ⟨x, hx, y, hy, he, hf⟩ := hne
      exact fun hi => he.ne (hi (ConnectedComponent.sound (Adj.reachable
        (show H.Adj x y from ⟨he, hx, hy, hf⟩))))
    exact (Fintype.card_lt_of_surjective_not_injective _ hsur hinj).ne
      (Fintype.card_congr e.toEquiv)
  obtain ⟨d⟩ := hc.2 _ K hm hp
  refine ⟨fun x => d (H.connectedComponentMk x), ?_⟩
  intro x y hxy
  constructor
  · intro he
    have hr : H.Reachable x y := by
      apply ConnectedComponent.exact
      by_contra hn
      exact d.valid (show K.Adj (H.connectedComponentMk x) (H.connectedComponentMk y) from
        ⟨hn, x, rfl, y, rfl, hxy⟩) he
    have hx : x ∈ L := by
      obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left hxy.ne
      exact (show H.Adj x z from hz).2.1
    exact ⟨hx, propagate (G := H) (fun z => z ∈ L ∧ f x = f z)
      (fun _ _ h ht => ⟨h.2.2.1, ht.2.trans h.2.2.2⟩) hr ⟨hx, rfl⟩⟩
  · rintro ⟨hx, hy, hf⟩
    exact congrArg d (ConnectedComponent.sound (Adj.reachable
      (show H.Adj x y from ⟨hxy, hx, hy, hf⟩)))

structure Split (G : SimpleGraph V) (S L R : Set V) : Prop where
  cover : ∀ x, x ∈ L ∨ x ∈ R
  common : ∀ x, x ∈ S ↔ x ∈ L ∧ x ∈ R
  edges : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)
  left : ∃ x, x ∉ R
  right : ∃ x, x ∉ L

variable {S L R U W : Set V}

lemma Split.swap (s : Split G S L R) : Split G S R L :=
  ⟨fun x => (s.cover x).symm, fun x => (s.common x).trans and_comm,
    fun x y h => (s.edges x y h).symm, s.right, s.left⟩

lemma Split.sub (s : Split G S L R) : S ⊆ L := fun x h => ((s.common x).mp h).1

lemma split_of_not_connected [Fintype V] (hn : S.ncard < Fintype.card V)
    (h : ¬ (G.induce Sᶜ).Connected) : ∃ L R, Split G S L R := by
  classical
  have hnon : (Sᶜ).Nonempty := by
    rw [← Set.ncard_pos, Set.ncard_compl, Nat.card_eq_fintype_card]
    omega
  have hnc : ¬ (G.induce Sᶜ).Preconnected :=
    fun hc => h { preconnected := hc, nonempty := hnon.to_subtype }
  unfold SimpleGraph.Preconnected at hnc
  push Not at hnc
  obtain ⟨u, v, huv⟩ := hnc
  let P : V → Prop := fun x => ∃ hx : x ∈ Sᶜ,
    (G.induce Sᶜ).Reachable u ⟨x, hx⟩
  let A : Set V := {x | x ∈ S ∨ P x}
  let B : Set V := {x | x ∈ S ∨ ¬ P x}
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (em (P x)).imp Or.inr Or.inr
  · intro x
    change x ∈ S ↔ (x ∈ S ∨ P x) ∧ (x ∈ S ∨ ¬ P x)
    tauto
  · intro x y hxy
    by_cases hx : x ∈ S
    · exact (em (P y)).imp (fun hy => ⟨.inl hx, .inr hy⟩) (fun hy => ⟨.inl hx, .inr hy⟩)
    by_cases hy : y ∈ S
    · exact (em (P x)).imp (fun h => ⟨.inr h, .inl hy⟩) (fun h => ⟨.inr h, .inl hy⟩)
    have hadj : (G.induce Sᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    by_cases hpx : P x
    · exact Or.inl ⟨.inr hpx, .inr ⟨hy, hpx.choose_spec.trans hadj.reachable⟩⟩
    · exact Or.inr ⟨.inr hpx, .inr (fun hpy =>
        hpx ⟨hx, hpy.choose_spec.trans hadj.symm.reachable⟩)⟩
  · exact ⟨u, fun h => h.elim u.property (fun h' => h' ⟨u.property, .rfl⟩)⟩
  · exact ⟨v, fun h => h.elim v.property (fun h' => huv h'.choose_spec)⟩

-- Extending a relabelling of the colors used on the cut.
lemma align [Fintype V] (T : Set V) (c d : V → Hue)
    (h : ∀ x ∈ T, ∀ y ∈ T, c x = c y ↔ d x = d y) :
    ∃ e : Equiv.Perm Hue, ∀ x ∈ T, e (d x) = c x := by
  classical
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a T ha _ ih =>
    obtain ⟨e, he⟩ := ih (fun x hx y hy => h x (.inr hx) y (.inr hy))
    refine ⟨e.trans (Equiv.swap (e (d a)) (c a)), ?_⟩
    intro x hx
    change Equiv.swap (e (d a)) (c a) (e (d x)) = c x
    rcases hx with rfl | hx
    · exact Equiv.swap_apply_left _ _
    by_cases hxa : c x = c a
    · rw [(h _ (.inr hx) _ (.inl rfl)).mp hxa, Equiv.swap_apply_left, hxa]
    · rw [Equiv.swap_apply_of_ne_of_ne _ _, he x hx]
      · exact fun h' => hxa ((h _ (.inr hx) _ (.inl rfl)).mpr (e.injective h'))
      · rwa [he x hx]

lemma Split.glue (s : Split G S L R) {c d : V → Hue}
    (hl : ProperOn G L c) (hr : ProperOn G R d)
    (he : ∀ x ∈ S, c x = d x) : G.Colorable 7 := by
  classical
  let f : V → Hue := fun x => if x ∈ L then c x else d x
  have ef : ∀ x ∈ R, f x = d x := by
    intro x hx
    by_cases h : x ∈ L
    · exact (if_pos h).trans (he x ((s.common x).mpr ⟨h, hx⟩))
    · exact if_neg h
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  rcases s.edges x y hxy with h | h
  · simpa only [f, if_pos h.1, if_pos h.2] using
      (show c x ≠ c y from hl x h.1 y h.2 hxy)
  · rw [ef x h.1, ef y h.2]
    exact hr x h.1 y h.2 hxy

structure Largest (G : SimpleGraph V) (S U : Set V) : Prop where
  sub : U ⊆ S
  st : Stable G U
  bound : ∀ T ⊆ S, Stable G T → T.ncard ≤ U.ncard

lemma largest_exists [Fintype V] (G : SimpleGraph V) (S : Set V) : ∃ U, Largest G S U := by
  classical
  let T : Set (Set V) := {U | U ⊆ S ∧ Stable G U}
  have hne : T.Nonempty := ⟨∅, Set.empty_subset _, by simp [Stable]⟩
  obtain ⟨U, hU, hmax⟩ := Set.Finite.exists_maximalFor Set.ncard T (Set.toFinite _) hne
  exact ⟨U, hU.1, hU.2, fun A ha hs => le_of_not_gt (fun h =>
    h.not_ge (hmax ⟨ha, hs⟩ h.le))⟩

structure Fit (G : SimpleGraph V) (L U W : Set V) (c : V → Hue) (r : Hue) : Prop where
  proper : ProperOn G L c
  fixed : ∀ x ∈ U, c x = r
  other : ∀ x ∈ W, c x ≠ r

structure Best (G : SimpleGraph V) (L U W : Set V) (c : V → Hue) (r : Hue) : Prop
    extends Fit G L U W c r where
  maximum : ∀ d t, Fit G L U W d t → (d '' W).ncard ≤ (c '' W).ncard

lemma best_exists [Fintype V] (hc : IsCritical8 G)
    (hmin : ∀ w : V, 8 ≤ (G.neighborSet w).ncard)
    (hS : S.ncard < 7) (hcut : Robust G S.ncard)
    (s : Split G S L R) (hU : Largest G S U) :
    ∃ c r, Best G L U (S \ U) c r := by
  classical
  obtain ⟨w, hw⟩ := s.right
  let A : Set V := Lᶜ ∪ U
  have hne : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y ∧ () = () := by
    obtain ⟨z, hz, hzS⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (lt_trans hS (lt_of_lt_of_le (by decide : 7 < 8) (hmin w)))
    have hzL : z ∉ L := fun h => hzS ((s.common _).mpr
      ⟨h, ((s.edges w z hz).resolve_left (fun hw' => hw hw'.1)).2⟩)
    exact ⟨w, .inl hw, z, .inl hzL, hz, rfl⟩
  obtain ⟨d, hd⟩ := contract hc A (fun _ => ()) hne
  have hp : ProperOn G L d := by
    intro x hx y hy hxy he
    obtain ⟨ha, hb, _⟩ := (hd x y hxy).mp he
    exact hU.st x (ha.resolve_left (fun h => h hx)) y (hb.resolve_left (fun h => h hy)) hxy
  have hf : ∀ u ∈ U, d u = d w := by
    intro u hu
    let B := S \ {u}
    have hB : B.ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h (hU.sub hu)).2 rfl⟩
    have hT := together_induce (hcut B hB)
    have hclosed : ClosedIn G Bᶜ (fun z => z ∉ L ∧ d z ≠ d u) := by
      intro x hx y hy hxy h
      have hym : y ∉ L ∨ y = u := by
        by_cases hyL : y ∈ L
        · exact Or.inr (by
            by_contra hne'
            exact hy ⟨(s.common _).mpr
              ⟨hyL, ((s.edges _ _ hxy).resolve_left (fun h' => h.1 h'.1)).2⟩, hne'⟩)
        · exact Or.inl hyL
      have hdxy := (hd x y hxy).mpr
        ⟨.inl h.1, hym.elim Or.inl (fun (e : y = u) => Or.inr (e.symm ▸ hu)), rfl⟩
      have hne' : d y ≠ d u := fun e => h.2 (hdxy.trans e)
      exact ⟨hym.resolve_right (fun e => hne' (congrArg d e)), hne'⟩
    by_contra h
    exact (hT _ hclosed w (fun h' => hw (s.sub h'.1)) u (fun h' => h'.2 rfl)
      ⟨hw, Ne.symm h⟩).2 rfl
  have ho : ∀ y ∈ S \ U, d y ≠ d w := by
    intro y hy e
    have hi : Stable G (insert y U) := by
      have hcol : ∀ x ∈ insert y U, d x = d w := by
        intro x hx
        rcases hx with rfl | hx
        · exact e
        · exact hf _ hx
      have hsub : insert y U ⊆ L := Set.insert_subset (s.sub hy.1) (hU.sub.trans s.sub)
      exact fun x hx z hz he => hp x (hsub hx) z (hsub hz) he
        ((hcol _ hx).trans (hcol _ hz).symm)
    have h := hU.bound _ (Set.insert_subset hy.1 hU.sub) hi
    rw [Set.ncard_insert_of_notMem hy.2] at h
    omega
  let F : Set ((V → Hue) × Hue) := {p | Fit G L U (S \ U) p.1 p.2}
  have hF : F.Nonempty := ⟨(d, d w), hp, hf, ho⟩
  obtain ⟨⟨c,r⟩, hfit, hmax⟩ := Set.Finite.exists_maximalFor
    (fun p : (V → Hue) × Hue => (p.1 '' (S \ U)).ncard) F (Set.toFinite _) hF
  exact ⟨c, r, hfit, fun d' t ht => le_of_not_gt (fun h =>
    h.not_ge (hmax (j := (d',t)) ht h.le))⟩

variable {c d : V → Hue} {r t : Hue}

lemma Fit.agree [Fintype V] (hc : IsCritical8 G) (s : Split G S L R)
    (hc' : Fit G L U (S \ U) c r) (hd : Fit G R U (S \ U) d t)
    (hi : Set.InjOn c (S \ U)) (hj : Set.InjOn d (S \ U)) : False := by
  have he : ∀ x ∈ S, ∀ y ∈ S, c x = c y ↔ d x = d y := by
    intro x hx y hy
    by_cases hu : x ∈ U
    · rw [hc'.fixed x hu, hd.fixed x hu]
      by_cases hv : y ∈ U
      · simp only [hc'.fixed y hv, hd.fixed y hv, eq_self]
      · exact iff_of_false (hc'.other y ⟨hy, hv⟩).symm (hd.other y ⟨hy, hv⟩).symm
    by_cases hv : y ∈ U
    · rw [hc'.fixed y hv, hd.fixed y hv]
      exact iff_of_false (hc'.other x ⟨hx, hu⟩) (hd.other x ⟨hx, hu⟩)
    exact ⟨fun h => congrArg d (hi ⟨hx, hu⟩ ⟨hy, hv⟩ h),
      fun h => congrArg c (hj ⟨hx, hu⟩ ⟨hy, hv⟩ h)⟩
  obtain ⟨e, h⟩ := align S c d he
  exact hc.1 (s.glue hc'.proper (d := e ∘ d)
    (fun x hx y hy he => e.injective.ne (hd.proper _ hx _ hy he))
    (fun x hx => (h x hx).symm))

def Multiple (W : Set V) (c : V → Hue) (i : Hue) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ c x = i ∧ c y = i

lemma multiple_exists [Fintype V] (h : (c '' W).ncard < W.ncard) :
    ∃ i, Multiple W c i := by
  have hn : ¬ Set.InjOn c W := fun hi => h.ne hi.ncard_image
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, he, hxy⟩ := hn
  exact ⟨c x, x, hx, y, hy, hxy, rfl, he.symm⟩

lemma two_multiple [Fintype V] {i j : Hue} (h : i ≠ j)
    (hi : Multiple W c i) (hj : Multiple W c j) : 3 < W.ncard := by
  obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := hi
  obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := hj
  exact (Set.three_lt_ncard_iff).mpr ⟨x, y, u, v, hx, hy, hu, hv, hxy,
    fun e => h (ex.symm.trans ((congrArg c e).trans eu)),
    fun e => h (ex.symm.trans ((congrArg c e).trans ev)),
    fun e => h (ey.symm.trans ((congrArg c e).trans eu)),
    fun e => h (ey.symm.trans ((congrArg c e).trans ev)), huv⟩

def colors (B : Set Hue) (f : Hue → Hue) : Set Hue := B ∪ f '' B

-- The list associated to i is the pair i, f i. A repeated class has
-- a private spare except when it can merge with a single other class.
structure Palette (G : SimpleGraph V) (U W : Set V) (c : V → Hue)
    (r : Hue) (f : Hue → Hue) : Prop where
  fresh : ∀ i ∈ c '' W, f i ∉ c '' W
  avoid : ∀ i ∈ c '' W, f i ≠ r
  size : (colors (c '' W) f).ncard + U.ncard ≤ 7
  separate : ∀ i j, i ≠ j → Multiple W c i → Multiple W c j → f i ≠ f j
  two : ∀ i ∈ c '' W, ∀ j ∈ c '' W, ∀ k ∈ c '' W,
    i ≠ j → f i = f j → f i = f k → k = i ∨ k = j
  merge : ∀ q : Hue → Hue, ProperOn G W (q ∘ c) →
    ∀ i ∈ c '' W, ∀ j ∈ c '' W, q i = q j → f i = f j

lemma class_bound [Fintype V] (hU : Largest G S U) (hW : W ⊆ S)
    (hp : ProperOn G W c) (i : Hue) :
    {x ∈ W | c x = i}.ncard ≤ U.ncard := by
  exact hU.bound _ (fun _ h => hW h.1)
    (fun _ hx _ hy he => hp _ hx.1 _ hy.1 he (hx.2.trans hy.2.symm))

lemma spare_pair {B : Set Hue} (hb : B.ncard ≤ 3) (r : Hue) :
    ∃ y z : Hue, y ≠ z ∧ y ≠ r ∧ z ≠ r ∧ y ∉ B ∧ z ∉ B := by
  have h1 := Set.ncard_insert_le r B
  have h2 := Set.ncard_compl_add_ncard (insert r B)
  have h7 : Nat.card Hue = 7 := by simp [Hue]
  obtain ⟨y, z, hy, hz, h⟩ := (Set.one_lt_ncard_iff (s := (insert r B)ᶜ)).mp (by omega)
  exact ⟨y, z, h, fun e => hy (.inl e), fun e => hz (.inl e),
    fun e => hy (.inr e), fun e => hz (.inr e)⟩

set_option maxHeartbeats 600000 in
lemma make_palette [Fintype V] (hU : Largest G S U)
    (hw : W ⊆ S) (hs : W.ncard + U.ncard ≤ 6)
    (hp : ProperOn G W c) (h : (c '' W).ncard < W.ncard) (r : Hue) :
    ∃ f, Palette G U W c r f := by
  classical
  let B := c '' W
  obtain ⟨a, x, hx, y, hy, hxy, ex, ey⟩ := multiple_exists h
  have hu : 1 < U.ncard := lt_of_lt_of_le
    ((Set.one_lt_ncard_iff (s := {v ∈ W | c v = a})).mpr ⟨x, y, ⟨hx, ex⟩, ⟨hy, ey⟩, hxy⟩)
    (class_bound hU hw hp a)
  have hw4 : W.ncard ≤ 4 := by omega
  have hb : B.ncard ≤ 3 := by dsimp [B]; omega
  obtain ⟨z, z', hzz, hz, hz', hn, hn'⟩ := spare_pair hb r
  let f : Hue → Hue := fun i => if W.ncard = 4 ∧ i = a then z' else z
  have ff : ∀ i, f i = z ∨ f i = z' := by
    intro i
    unfold f
    split <;> simp
  have sep : ∀ i j, i ≠ j → f i = f j → W.ncard = 4 → i ≠ a := by
    intro i j hij he h4 rfl
    simp [f, h4, Ne.symm hij, Ne.symm hzz] at he
  have hsub : {x, y} ⊆ W := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have hrem := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [Set.ncard_pair hxy] at hrem
  have ha : a ∈ B := ⟨x, hx, ex⟩
  have hrest := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr ha)
  rw [Set.ncard_singleton] at hrest
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases ff i with he | he
    · rwa [he]
    · rwa [he]
  · intro i hi
    rcases ff i with he | he
    · rwa [he]
    · rwa [he]
  · have h' : colors B f ⊆ insert z (insert z' B) := by
      rintro _ (hi | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inr hi)
      · exact (ff i).imp_right Or.inl
    have h1 := Set.ncard_le_ncard h'
    have h2 := Set.ncard_insert_le z (insert z' B)
    have h3 := Set.ncard_insert_le z' B
    change (colors B f).ncard + U.ncard ≤ 7
    change B.ncard < W.ncard at h
    omega
  · intro i j hij hi hj hij'
    have h4 : W.ncard = 4 := by have := two_multiple hij hi hj; omega
    have lift : ∀ k, k ≠ a → Multiple W c k → Multiple (W \ {x,y}) c k := by
      intro k hk hm
      have hmem : ∀ u ∈ W, c u = k → u ∈ W \ {x,y} := by
        intro u hu eu
        refine ⟨hu, ?_⟩
        rintro (rfl | h')
        · exact hk (eu.symm.trans ex)
        · exact hk (eu.symm.trans ((congrArg c (Set.mem_singleton_iff.mp h')).trans ey))
      obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := hm
      exact ⟨u, hmem u hu eu, v, hmem v hv ev, huv, eu, ev⟩
    have := two_multiple hij (lift _ (sep i j hij hij' h4) hi)
      (lift _ (sep j i hij.symm hij'.symm h4) hj)
    omega
  · intro i hi j hj k hk hij eij eik
    by_contra hn
    have hki : k ≠ i := fun e => hn (.inl e)
    have hkj : k ≠ j := fun e => hn (.inr e)
    have ht : 2 < B.ncard :=
      (Set.two_lt_ncard_iff).mpr ⟨i, j, k, hi, hj, hk, hij, hki.symm, hkj.symm⟩
    have h4 : W.ncard = 4 := by change B.ncard < W.ncard at h; omega
    have ht' : 2 < (B \ {a}).ncard := (Set.two_lt_ncard_iff).mpr
      ⟨i, j, k, ⟨hi, sep i j hij eij h4⟩, ⟨hj, sep j i hij.symm eij.symm h4⟩,
        ⟨hk, sep k i hki eik.symm h4⟩, hij, hki.symm, hkj.symm⟩
    omega
  · intro q hq i hi j hj e
    by_cases h4 : W.ncard = 4
    · have ha' : ∀ k ∈ B, q k = q a → k = a := by
        rintro k ⟨u, hu', eu⟩ he
        by_contra hk
        have hxu : x ≠ u := fun h' => hk (eu.symm.trans ((congrArg c h'.symm).trans ex))
        have hyu : y ≠ u := fun h' => hk (eu.symm.trans ((congrArg c h'.symm).trans ey))
        have hh := class_bound hU hw hq (q a)
        have hh' : 2 < {v ∈ W | (q ∘ c) v = q a}.ncard :=
          (Set.two_lt_ncard_iff).mpr
            ⟨x, y, u, ⟨hx, congrArg q ex⟩, ⟨hy, congrArg q ey⟩,
              ⟨hu', (congrArg q eu).trans he⟩, hxy, hxu, hyu⟩
        omega
      have hiff : i = a ↔ j = a :=
        ⟨fun h' => ha' j hj (e.symm.trans (congrArg q h')),
          fun h' => ha' i hi (e.trans (congrArg q h'))⟩
      simp only [f, hiff]
    · simp [f, h4]

variable {f : Hue → Hue} {C : Hue → Set V}

def PairZone (L : Set V) (c : V → Hue) (i j : Hue) : Set V :=
  {x ∈ L | c x = i ∨ c x = j}

lemma Best.kempe [Fintype V] (best : Best G L U W c r)
    (hWL : W ⊆ L) {i j : Hue} (hi : i ∈ c '' W)
    (hj : j ∉ c '' W) (hr : j ≠ r) :
    ∃ A ⊆ PairZone L c i j, Together G A ∧ ∀ x ∈ W, c x = i → x ∈ A := by
  classical
  obtain ⟨x, hx, ex⟩ := hi
  have hir : i ≠ r := fun h => best.other x hx (ex.trans h)
  obtain ⟨A, ha, hxa, ht, hcl⟩ := get_component G
    (show x ∈ PairZone L c i j from ⟨hWL hx, .inl ex⟩)
  refine ⟨A, ha, ht, ?_⟩
  intro y hy ey
  by_contra hya
  let d : V → Hue := fun u => if u ∈ A then Equiv.swap i j (c u) else c u
  have hm : ∀ u ∈ L, ∀ v ∈ L, G.Adj u v → u ∈ A → v ∉ A → d u ≠ d v := by
    intro u hu v hv huv h1 h2
    have hvi : c v ≠ i := fun e => h2 (hcl u (ha h1) v ⟨hv, .inl e⟩ huv h1)
    have hvj : c v ≠ j := fun e => h2 (hcl u (ha h1) v ⟨hv, .inr e⟩ huv h1)
    have hfix : Equiv.swap i j (c v) = c v := Equiv.swap_apply_of_ne_of_ne hvi hvj
    simp only [d, if_pos h1, if_neg h2]
    exact fun h => best.proper _ hu _ hv huv ((Equiv.swap i j).injective (h.trans hfix.symm))
  have hp : ProperOn G L d := by
    intro u hu v hv huv
    by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A
    · simp only [d, if_pos h1, if_pos h2]
      exact (Equiv.swap i j).injective.ne (best.proper _ hu _ hv huv)
    · exact hm _ hu _ hv huv h1 h2
    · exact (hm _ hv _ hu huv.symm h2 h1).symm
    · simp only [d, if_neg h1, if_neg h2]
      exact best.proper _ hu _ hv huv
  have hfi : Fit G L U W d r := by
    have he : Equiv.swap i j r = r := Equiv.swap_apply_of_ne_of_ne hir.symm hr.symm
    refine ⟨hp, ?_, ?_⟩
    · intro u hu
      simp [d, best.fixed _ hu, he]
    · intro u hu
      by_cases h : u ∈ A
      · simp only [d, if_pos h]
        exact fun e => best.other _ hu ((Equiv.swap i j).injective (e.trans he.symm))
      · simpa only [d, if_neg h] using best.other _ hu
  have hlt : c '' W ⊂ d '' W := by
    constructor
    · rintro _ ⟨u, hu, rfl⟩
      by_cases h : c u = i
      · exact ⟨y, hy, by simp only [d, if_neg hya, ey, h]⟩
      · have hn : c u ≠ j := fun e => hj ⟨u, hu, e⟩
        exact ⟨u, hu, by simp [d, Equiv.swap_apply_of_ne_of_ne h hn]⟩
    · exact fun h => hj (h ⟨x, hx, by simp [d, hxa, ex]⟩)
  exact (Set.ncard_lt_ncard hlt).not_ge (best.maximum d r hfi)

-- A family of disjoint connected regions, one for each color used on W.
structure Regions (G : SimpleGraph V) (L W : Set V) (c : V → Hue)
    (f : Hue → Hue) (C : Hue → Set V) : Prop where
  sub : ∀ i ∈ c '' W, C i ⊆ PairZone L c i (f i)
  conn : ∀ i ∈ c '' W, Together G (C i)
  roots : ∀ x ∈ W, x ∈ C (c x)
  uniq : ∀ i ∈ c '' W, ∀ j ∈ c '' W, ∀ x ∈ C i, x ∈ C j → i = j

structure Filled (G : SimpleGraph V) (L W : Set V) (c : V → Hue)
    (f : Hue → Hue) (C : Hue → Set V) : Prop extends Regions G L W c f C where
  full : ∀ i ∈ c '' W, ∀ x ∈ C i, ∀ y ∈ PairZone L c i (f i), G.Adj x y →
    ∃ j ∈ c '' W, y ∈ C j

lemma start_regions [Fintype V] (best : Best G L U W c r)
    (hWL : W ⊆ L) (pal : Palette G U W c r f) :
    ∃ C, Regions G L W c f C := by
  classical
  have init : ∀ i, ∃ A, i ∈ c '' W →
      A ⊆ PairZone L c i (f i) ∧ Together G A ∧
      (∀ x ∈ W, c x = i → x ∈ A) ∧ (∀ x ∈ A, c x = f i → Multiple W c i) := by
    intro i
    by_cases h : i ∈ c '' W
    · by_cases hm : Multiple W c i
      · obtain ⟨A, ha, ht, hr⟩ := best.kempe hWL h (pal.fresh i h) (pal.avoid i h)
        exact ⟨A, fun _ => ⟨ha, ht, hr, fun _ _ _ => hm⟩⟩
      · obtain ⟨x, hx, ex⟩ := h
        refine ⟨{x}, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · exact Set.singleton_subset_iff.mpr ⟨hWL hx, .inl ex⟩
        · intro P _ y hy z hz
          rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hz]
          exact id
        · intro y hy ey
          exact Set.mem_singleton_iff.mpr (by
            by_contra hn
            exact hm ⟨y, hy, x, hx, hn, ey, ex⟩)
        · intro y hy ey
          rw [Set.mem_singleton_iff.mp hy] at ey
          exact False.elim (pal.fresh i ⟨x, hx, ex⟩ ⟨x, hx, ey⟩)
    · exact ⟨∅, fun he => False.elim (h he)⟩
  choose C hC using init
  refine ⟨C, fun i hi => (hC i hi).1, fun i hi => (hC i hi).2.1,
    fun x hx => (hC (c x) ⟨x, hx, rfl⟩).2.2.1 _ hx rfl, ?_⟩
  intro i hi j hj x hx hy
  rcases ((hC i hi).1 hx).2 with hxi | hxi <;>
    rcases ((hC j hj).1 hy).2 with hxj | hxj
  · exact hxi.symm.trans hxj
  · exact False.elim (pal.fresh j hj ((hxi.symm.trans hxj) ▸ hi))
  · exact False.elim (pal.fresh i hi ((hxj.symm.trans hxi) ▸ hj))
  · by_contra hne
    exact pal.separate i j hne ((hC i hi).2.2.2 _ hx hxi)
      ((hC j hj).2.2.2 _ hy hxj) (hxi.symm.trans hxj)

lemma fill_regions [Fintype V] (best : Best G L U W c r)
    (hWL : W ⊆ L) (pal : Palette G U W c r f) :
    ∃ C, Filled G L W c f C := by
  classical
  let T : Set (Hue → Set V) := {C | Regions G L W c f C}
  have hT : T.Nonempty := start_regions best hWL pal
  obtain ⟨C, hc, hmax⟩ := Set.Finite.exists_maximalFor id T (Set.toFinite _) hT
  change Regions G L W c f C at hc
  refine ⟨C, hc, ?_⟩
  intro i hi x hx y hy hxy
  by_contra hn
  let D : Hue → Set V := fun j => if j = i then insert y (C j) else C j
  have hle : C ≤ D := by
    intro j z hz
    simp only [D]
    split
    · exact .inr hz
    · exact hz
  have hm : ∀ j, ∀ z ∈ D j, z ∈ C j ∨ (z = y ∧ j = i) := by
    intro j z hz
    by_cases e : j = i
    · simp only [D, if_pos e] at hz
      exact hz.elim (fun h => .inr ⟨h, e⟩) Or.inl
    · exact .inl (by simpa only [D, if_neg e] using hz)
  have hd : Regions G L W c f D := by
    refine ⟨?_, ?_, fun z hz => hle _ (hc.roots _ hz), ?_⟩
    · intro j hj z hz
      rcases hm j z hz with h | ⟨rfl, rfl⟩
      · exact hc.sub j hj h
      · exact hy
    · intro j hj
      by_cases e : j = i
      · subst j
        simpa only [D, if_pos rfl] using (hc.conn i hi).grow hx hxy
      · simpa only [D, if_neg e] using hc.conn j hj
    · intro j hj k hk z hzj hzk
      rcases hm j z hzj with h | ⟨e, e'⟩ <;> rcases hm k z hzk with g | ⟨a, a'⟩
      · exact hc.uniq j hj k hk z h g
      · exact False.elim (hn ⟨j, hj, a ▸ h⟩)
      · exact False.elim (hn ⟨k, hk, e ▸ g⟩)
      · exact e'.trans a'.symm
  have hdc : D ≤ C := hmax (j := D) hd hle
  exact hn ⟨i, hi, hdc i (show y ∈ D i from by simp [D])⟩

-- Labels remember which region contains a vertex. The induced subgraph
-- on vertices without labels will be contracted component by component.
def Labels (B : Set Hue) (C : Hue → Set V) (o : V → Option Hue) : Prop :=
  ∀ x i, o x = some i ↔ i ∈ B ∧ x ∈ C i

variable {B P : Set Hue} {o : V → Option Hue} {q a : Hue → Hue}

lemma Regions.labels (h : Regions G L W c f C) : ∃ o, Labels (c '' W) C o := by
  classical
  have pick : ∀ x, ∃ u : Option Hue, ∀ i, u = some i ↔ i ∈ c '' W ∧ x ∈ C i := by
    intro x
    by_cases he : ∃ i ∈ c '' W, x ∈ C i
    · obtain ⟨j, hj, hx⟩ := he
      refine ⟨some j, fun i => ?_⟩
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ And.intro hj hx, fun h' => h.uniq j hj i h'.1 x hx h'.2⟩
    · exact ⟨none, fun i => iff_of_false (by simp) (fun hi => he ⟨i, hi⟩)⟩
  choose o ho using pick
  exact ⟨o, ho⟩

lemma Regions.root_label (h : Regions G L W c f C) (ho : Labels (c '' W) C o)
    (x : V) (hx : x ∈ W) : o x = some (c x) :=
  (ho x _).mpr ⟨⟨x, hx, rfl⟩, h.roots x hx⟩

lemma Regions.free_label (h : Regions G L W c f C) (ho : Labels (c '' W) C o)
    (fit : Fit G L U W c r) (pal : Palette G U W c r f)
    (x : V) (hx : x ∈ U) : o x = none := by
  cases e : o x with
  | none => rfl
  | some i =>
    obtain ⟨hi, hxi⟩ := (ho x i).mp e
    rcases (h.sub i hi hxi).2 with he | he
    · obtain ⟨y, hy, ey⟩ := hi
      exact False.elim (fit.other y hy (ey.trans (he.symm.trans (fit.fixed x hx))))
    · exact False.elim (pal.avoid i hi (he.symm.trans (fit.fixed x hx)))

structure QuotientPaint (G : SimpleGraph V) (L R : Set V) (o : V → Option Hue)
    (d : V → Hue) (q : Hue → Hue) : Prop where
  right : ProperOn G R d
  rule : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (d x = d y ↔ o x = o y)
  value : ∀ x i, o x = some i → d x = q i

lemma quotient_paint [Fintype V] (hc : IsCritical8 G) (s : Split G S L R)
    (hw : W = S \ U) (fit : Fit G L U W c r) (h : Regions G L W c f C)
    (ho : Labels (c '' W) C o) (pal : Palette G U W c r f)
    (ht : (c '' W).ncard < W.ncard) :
    ∃ d q, QuotientPaint G L R o d q := by
  classical
  have he : ∃ x ∈ L, ∃ y ∈ L, G.Adj x y ∧ o x = o y := by
    obtain ⟨i, x, hx, y, hy, hxy, ex, ey⟩ := multiple_exists ht
    have hi : i ∈ c '' W := ⟨x, hx, ex⟩
    obtain ⟨u, hu, v, hv, e⟩ :=
      (h.conn i hi).edge (ex ▸ h.roots x hx) (ey ▸ h.roots y hy) hxy
    exact ⟨u, (h.sub _ hi hu).1, v, (h.sub _ hi hv).1, e,
      ((ho u i).mpr ⟨hi, hu⟩).trans ((ho v i).mpr ⟨hi, hv⟩).symm⟩
  obtain ⟨d, hd⟩ := contract hc L o he
  have pick : ∀ i, ∃ j, ∀ x, o x = some i → d x = j := by
    intro i
    by_cases hi : i ∈ c '' W
    · obtain ⟨y, hy, ey⟩ := Set.mem_image _ _ _ |>.mp hi
      refine ⟨d y, ?_⟩
      intro x hx
      apply (h.conn i hi).constant _ x ((ho x i).mp hx).2 y (ey ▸ h.roots y hy)
      intro u hu v hv huv
      exact (hd _ _ huv).mpr ⟨(h.sub _ hi hu).1, (h.sub _ hi hv).1,
        ((ho u i).mpr ⟨hi, hu⟩).trans ((ho v i).mpr ⟨hi, hv⟩).symm⟩
    · exact ⟨0, fun x hx => False.elim (hi ((ho x i).mp hx).1)⟩
  choose q hq using pick
  refine ⟨d, q, ?_, ?_, fun x i => hq i x⟩
  · have same : ∀ x ∈ S, ∀ y ∈ S, o x = o y → c x = c y := by
      intro x hx y hy e
      by_cases hxu : x ∈ U <;> by_cases hyu : y ∈ U
      · exact (fit.fixed x hxu).trans (fit.fixed y hyu).symm
      · rw [h.free_label ho fit pal _ hxu, h.root_label ho _ (hw.symm ▸ And.intro hy hyu)] at e
        contradiction
      · rw [h.free_label ho fit pal _ hyu, h.root_label ho _ (hw.symm ▸ And.intro hx hxu)] at e
        contradiction
      · rw [h.root_label ho _ (hw.symm ▸ And.intro hx hxu),
          h.root_label ho _ (hw.symm ▸ And.intro hy hyu)] at e
        exact Option.some.inj e
    intro x hx y hy hxy hxy'
    obtain ⟨hxL, hyL, e⟩ := (hd _ _ hxy).mp hxy'
    exact fit.proper _ hxL _ hyL hxy
      (same x ((s.common _).mpr ⟨hxL, hx⟩) y ((s.common _).mpr ⟨hyL, hy⟩) e)
  · intro x hx y hy hxy
    exact ⟨fun e => ((hd x y hxy).mp e).2.2,
      fun e => (hd x y hxy).mpr ⟨hx, hy, e⟩⟩

-- Assign to each region its own color unless a merger occurs. In that
-- case the two regions receive their shared spare.
structure Codes (B : Set Hue) (f q a : Hue → Hue) : Prop where
  list : ∀ i ∈ B, a i = i ∨ a i = f i
  eq : ∀ i ∈ B, ∀ j ∈ B, q i = q j ↔ a i = a j
  privateColor : ∀ i ∈ B, ∀ j ∈ B, a j = i ∨ a j = f i → a i = a j

lemma Palette.codes (p : Palette G U W c r f)
    (hp : ProperOn G W (q ∘ c)) : ∃ a, Codes (c '' W) f q a := by
  classical
  let B := c '' W
  let M : Hue → Prop := fun i => ∃ j ∈ B, i ≠ j ∧ q i = q j
  let a : Hue → Hue := fun i => if M i then f i else i
  have he : ∀ i ∈ B, ∀ j ∈ B, q i = q j → a i = a j := by
    intro i hi j hj e
    by_cases h : i = j
    · rw [h]
    have h1 : M i := ⟨j, hj, h, e⟩
    have h2 : M j := ⟨i, hi, Ne.symm h, e.symm⟩
    simp only [a, if_pos h1, if_pos h2, p.merge _ hp i hi j hj e]
  have hlist : ∀ i ∈ B, a i = i ∨ a i = f i := by
    intro i _
    unfold a
    split <;> simp
  have priv : ∀ i ∈ B, ∀ j ∈ B, a j = i ∨ a j = f i → q i = q j := by
    intro i hi j hj h
    by_cases hm : M j
    · have e : f j = f i := by
        rw [show a j = f j from if_pos hm] at h
        exact h.resolve_left (fun he' => p.fresh j hj (he'.symm ▸ hi))
      obtain ⟨k, hk, hjk, eq⟩ := hm
      rcases p.two j hj k hk i hi hjk (p.merge _ hp j hj k hk eq) e with rfl | rfl
      · rfl
      · exact eq.symm
    · rw [show a j = j from if_neg hm] at h
      exact congrArg q (h.resolve_right (fun e => p.fresh i hi (e ▸ hj))).symm
  exact ⟨a, hlist, fun i hi j hj =>
    ⟨he i hi j hj, fun e => priv i hi j hj (e ▸ hlist i hi)⟩,
    fun i hi j hj h => he i hi j hj (priv i hi j hj h)⟩

lemma reserve [Fintype V] (U : Set V) (P Q : Set Hue)
    (hsize : P.ncard + U.ncard ≤ 7) (hsub : Q ⊆ P) (d : V → Hue) :
    ∃ e : Equiv.Perm Hue, (∀ i ∈ Q, e i = i) ∧
      ∀ x ∈ U, e (d x) ∈ Q ∨ e (d x) ∉ P := by
  classical
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => exact ⟨Equiv.refl _, fun _ _ => rfl, by simp⟩
  | @insert x U hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx] at hsize
    obtain ⟨e, he, he'⟩ := ih (by omega)
    by_cases hx' : e (d x) ∈ Q ∨ e (d x) ∉ P
    · refine ⟨e, he, ?_⟩
      intro y hy
      rcases hy with rfl | hy
      · exact hx'
      · exact he' y hy
    push Not at hx'
    let T := (e ∘ d) '' U
    have ht : T.ncard ≤ U.ncard := Set.ncard_image_le
    have hu := Set.ncard_union_le P T
    have h7 : (Set.univ : Set Hue).ncard = 7 := by simp [Set.ncard_univ, Hue]
    obtain ⟨z, _, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show (P ∪ T).ncard < (Set.univ : Set Hue).ncard by omega)
    refine ⟨e.trans (Equiv.swap (e (d x)) z), ?_, ?_⟩
    · intro i hi
      change Equiv.swap _ _ (e i) = i
      rw [he i hi]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hx'.1 (h ▸ hi)) (fun h => hz (.inl (h ▸ hsub hi)))
    · intro y hy
      simp only [Equiv.trans_apply]
      rcases hy with rfl | hy
      · rw [Equiv.swap_apply_left]
        exact Or.inr (fun h => hz (.inl h))
      have h1 : e (d y) ≠ e (d x) := by
        intro h
        have := he' y hy
        rw [h] at this
        exact this.elim hx'.1 (fun hh => hh hx'.2)
      have h2 : e (d y) ≠ z := fun h => hz (.inr ⟨y, hy, h⟩)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact he' y hy

lemma normalize_paint [Fintype V] (s : Split G S L R) (hw : W ⊆ S)
    (p : Palette G U W c r f) (h : Regions G L W c f C)
    (ho : Labels (c '' W) C o) (hd : QuotientPaint G L R o d q) :
    ∃ d' a, QuotientPaint G L R o d' a ∧ Codes (c '' W) f a a ∧
      ∀ x ∈ U, d' x ∈ a '' (c '' W) ∨ d' x ∉ colors (c '' W) f := by
  have eq : ∀ x ∈ W, d x = q (c x) := fun x hx => hd.value _ _ (h.root_label ho x hx)
  have hp : ProperOn G W (q ∘ c) := by
    intro x hx y hy hxy
    simp only [Function.comp_apply, ← eq x hx, ← eq y hy]
    exact hd.right _ (s.swap.sub (hw hx)) _ (s.swap.sub (hw hy)) hxy
  obtain ⟨a, code⟩ := p.codes hp
  let B := c '' W
  obtain ⟨e, he⟩ := align B a q (fun i hi j hj => (code.eq i hi j hj).symm)
  have hsub : a '' B ⊆ colors B f := by
    rintro _ ⟨i, hi, rfl⟩
    rcases code.list i hi with e | e
    · exact Or.inl (e.symm ▸ hi)
    · exact Or.inr ⟨i, hi, e.symm⟩
  obtain ⟨e', he', hu⟩ := reserve U _ _ p.size hsub (e ∘ d)
  refine ⟨e' ∘ e ∘ d, a, ⟨?_, ?_, ?_⟩,
    ⟨code.list, fun _ _ _ _ => Iff.rfl, code.privateColor⟩, hu⟩
  · exact fun x hx y hy hxy => e'.injective.ne (e.injective.ne (hd.right _ hx _ hy hxy))
  · intro x hx y hy hxy
    simp only [Function.comp_apply, Equiv.apply_eq_iff_eq]
    exact hd.rule x hx y hy hxy
  · intro x i hx
    have hi := ((ho _ i).mp hx).1
    simp only [Function.comp_apply, hd.value _ _ hx, he i hi]
    exact he' _ ⟨i, hi, rfl⟩

-- Pick a safe swapping color on the unlabelled components. Only those
-- meeting U need to match the prescribed color.
lemma reserve_rule (p : Palette G U W c r f) (fit : Fit G L U W c r)
    (code : Codes (c '' W) f a a)
    (hu : ∀ x ∈ U, d x ∈ a '' (c '' W) ∨ d x ∉ colors (c '' W) f) :
    ∃ g : Hue → Hue, (∀ x ∈ U, g (d x) = d x) ∧
      (∀ i ∈ c '' W, ∀ j, g j = i ∨ g j = f i → j = a i) := by
  classical
  let B := c '' W
  let P := colors B f
  let Q := a '' B
  let g : Hue → Hue := fun j => if j ∈ Q ∨ j ∉ P then j else r
  refine ⟨g, fun x hx => if_pos (hu x hx), ?_⟩
  intro i hi j hj
  by_cases he : j ∈ Q ∨ j ∉ P
  · rw [show g j = j from if_pos he] at hj
    have hjP : j ∈ P := hj.elim (fun e => .inl (e.symm ▸ hi)) (fun e => .inr ⟨i, hi, e.symm⟩)
    obtain ⟨k, hk, ek⟩ := he.resolve_right (fun hn => hn hjP)
    exact ek.symm.trans (code.privateColor i hi k hk (ek.symm ▸ hj)).symm
  · rw [show g j = r from if_neg he] at hj
    rcases hj with h | h
    · obtain ⟨u, hu, eu⟩ := hi
      exact False.elim (fit.other u hu (eu.trans h.symm))
    · exact False.elim (p.avoid i hi h.symm)

lemma swap_list {i j k u : Hue} (hj : j = i ∨ j = k) (hu : u = i ∨ u = k) :
    Equiv.swap i j u = i ∨ Equiv.swap i j u = k := by
  rcases hj with rfl | rfl
  · simpa using hu
  rcases hu with rfl | rfl <;> simp

lemma swap_avoids {u v r j i k : Hue}
    (hv : v ≠ i ∧ v ≠ k) (hr : r ≠ i ∧ r ≠ k) (hj : j ≠ i ∧ j ≠ k)
    (hu : u = i ∨ u = k) : u ≠ Equiv.swap r j v := by
  rcases hu with rfl | rfl <;> rw [Equiv.swap_apply_def] <;> split
  · exact hj.1.symm
  · split
    · exact hr.1.symm
    · exact hv.1.symm
  · exact hj.2.symm
  · split
    · exact hr.2.symm
    · exact hv.2.symm

lemma disjoint_swaps (pal : Palette G U W c r f) (code : Codes (c '' W) f a a)
    {i j u v : Hue} (hi : i ∈ c '' W) (hj : j ∈ c '' W)
    (hu : u = i ∨ u = f i) (hv : v = j ∨ v = f j)
    (hne : a i ≠ a j) (huv : u ≠ v) :
    Equiv.swap i (a i) u ≠ Equiv.swap j (a j) v := by
  have hij : i ≠ j := fun he => hne (congrArg a he)
  by_cases he : f i = f j
  · have h1 : a i = i := (code.list i hi).resolve_right
      (fun e => hne (code.privateColor _ hj _ hi (.inr (e.trans he))).symm)
    have h2 : a j = j := (code.list j hj).resolve_right
      (fun e => hne (code.privateColor _ hi _ hj (.inr (e.trans he.symm))))
    simpa only [h1, h2, Equiv.swap_self, Equiv.refl_apply] using huv
  · intro eq
    have h1 := swap_list (code.list _ hi) hu
    have h2 := swap_list (code.list _ hj) hv
    rw [eq] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hij (h1.symm.trans h2)
    · exact pal.fresh _ hj ((h1.symm.trans h2) ▸ hi)
    · exact pal.fresh _ hi ((h2.symm.trans h1) ▸ hj)
    · exact he (h1.symm.trans h2)

-- Perform the prescribed swaps. Across the boundary of a filled region,
-- its two colors are absent on unlabelled neighbours. Two distinct regions
-- sharing a spare can touch only when neither one is being changed.
lemma repaint (s : Split G S L R) (hw : W = S \ U)
    (fit : Fit G L U W c r) (pal : Palette G U W c r f)
    (h : Filled G L W c f C) (ho : Labels (c '' W) C o)
    (hd : QuotientPaint G L R o d a) (code : Codes (c '' W) f a a)
    (hu : ∀ x ∈ U, d x ∈ a '' (c '' W) ∨ d x ∉ colors (c '' W) f) :
    G.Colorable 7 := by
  obtain ⟨g, hg, hpriv⟩ := reserve_rule pal fit code hu
  let new : V → Hue := fun x =>
    match o x with
    | some i => Equiv.swap i (a i) (c x)
    | none => Equiv.swap r (g (d x)) (c x)
  have boundary : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∀ i,
      o x = some i → o y = none → new x ≠ new y := by
    intro x hx y hy hxy i ex ey
    obtain ⟨hi, hxi⟩ := (ho x i).mp ex
    have hn : ¬ (c y = i ∨ c y = f i) := by
      intro he
      obtain ⟨j, hj, hyj⟩ := h.full i hi x hxi y ⟨hy, he⟩ hxy
      have e := (ho y j).mpr ⟨hj, hyj⟩
      rw [ey] at e
      contradiction
    have hn' : ¬ (g (d y) = i ∨ g (d y) = f i) := by
      intro he
      have eq := (hd.rule x hx y hy hxy).mp
        ((hd.value x i ex).trans (hpriv i hi (d y) he).symm)
      rw [ex, ey] at eq
      contradiction
    have hri : r ≠ i := by
      obtain ⟨z, hz, ez⟩ := hi
      exact fun e => fit.other z hz (ez.trans e.symm)
    simp only [new, ex, ey]
    exact swap_avoids (not_or.mp hn) ⟨hri, (pal.avoid _ hi).symm⟩ (not_or.mp hn')
      (swap_list (code.list _ hi) (h.sub i hi hxi).2)
  refine s.glue (c := new) ?_ hd.right ?_
  · intro x hx y hy hxy
    have hne := fit.proper _ hx _ hy hxy
    cases ex : o x with
    | none =>
      cases ey : o y with
      | none =>
        have eq := (hd.rule x hx y hy hxy).mpr (ex.trans ey.symm)
        simp only [new, ex, ey, eq]
        exact (Equiv.swap r (g (d y))).injective.ne hne
      | some j => exact (boundary y hy x hx hxy.symm j ey ex).symm
    | some i =>
      cases ey : o y with
      | none => exact boundary x hx y hy hxy i ex ey
      | some j =>
        simp only [new, ex, ey]
        by_cases e : i = j
        · subst j
          exact (Equiv.swap i (a i)).injective.ne hne
        obtain ⟨hi, hxi⟩ := (ho x i).mp ex
        obtain ⟨hj, hyj⟩ := (ho y j).mp ey
        have hneq : a i ≠ a j := by
          intro he
          have hh := (hd.rule x hx y hy hxy).mp
            ((hd.value x i ex).trans (he.trans (hd.value y j ey).symm))
          exact e (Option.some.inj (ex.symm.trans (hh.trans ey)))
        exact disjoint_swaps pal code hi hj (h.sub _ hi hxi).2 (h.sub _ hj hyj).2 hneq hne
  · intro x hx
    by_cases hxU : x ∈ U
    · have ex := h.free_label ho fit pal x hxU
      simp only [new, ex, fit.fixed x hxU, Equiv.swap_apply_left, hg x hxU]
    · have ex := h.root_label ho x (hw.symm ▸ And.intro hx hxU)
      simp only [new, ex, Equiv.swap_apply_left]
      exact (hd.value x (c x) ex).symm

lemma no_deficit [Fintype V] (hc : IsCritical8 G) (s : Split G S L R)
    (hs : S.ncard < 7) (hU : Largest G S U)
    (best : Best G L U (S \ U) c r) (h : (c '' (S \ U)).ncard < (S \ U).ncard) :
    False := by
  let W := S \ U
  have hw : W ⊆ S := Set.sdiff_subset
  have hs' : W.ncard + U.ncard ≤ 6 :=
    (Set.ncard_sdiff_add_ncard_of_subset hU.sub).le.trans (by omega)
  have hp : ProperOn G W c := fun x hx y hy => best.proper x (s.sub (hw hx)) y (s.sub (hw hy))
  obtain ⟨f, pal⟩ := make_palette hU hw hs' hp h r
  obtain ⟨C, hC⟩ := fill_regions best (hw.trans s.sub) pal
  obtain ⟨o, ho⟩ := hC.labels
  obtain ⟨d, q, hd⟩ := quotient_paint hc s rfl best.toFit hC.toRegions ho pal h
  obtain ⟨d', a, hd', code, hu⟩ := normalize_paint s hw pal hC.toRegions ho hd
  exact hc.1 (repaint s rfl best.toFit pal hC ho hd' code hu)

lemma best_injective [Fintype V] (hc : IsCritical8 G) (s : Split G S L R)
    (hs : S.ncard < 7) (hU : Largest G S U) (best : Best G L U (S \ U) c r) :
    Set.InjOn c (S \ U) := by
  apply (Set.ncard_image_iff).mp
  exact le_antisymm Set.ncard_image_le
    (le_of_not_gt (no_deficit hc s hs hU best))

theorem robust [Fintype V] (hc : IsCritical8 G)
    (hmin : ∀ w : V, 8 ≤ (G.neighborSet w).ncard)
    (_hcG : G.Connected) (hsize : 10 ≤ Fintype.card V) : Robust G 7 := by
  classical
  suffices ∀ n : ℕ, n < 7 → ∀ S : Set V, S.ncard = n → (G.induce Sᶜ).Connected from
    fun S h => this _ h S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn S hS
    by_contra h
    have hs : S.ncard < 7 := hS ▸ hn
    have hcut : Robust G S.ncard := fun T ht => ih T.ncard (by omega) (by omega) T rfl
    obtain ⟨L, R, s⟩ := split_of_not_connected (by omega) h
    obtain ⟨U, hu⟩ := largest_exists G S
    obtain ⟨c, r, hc'⟩ := best_exists hc hmin hs hcut s hu
    obtain ⟨d, t, hd⟩ := best_exists hc hmin hs hcut s.swap hu
    exact Fit.agree hc s hc'.toFit hd.toFit
      (best_injective hc s hs hu hc') (best_injective hc s.swap hs hu hd)

end Seven

namespace LocalEight

-- Contract the star on an independent pair. For the resulting coloring of G - v,
-- exactly that pair shares a color on the neighborhood.
def Off (G : SimpleGraph V) (v : V) (c : V → Fin 7) : Prop :=
  ∀ ⦃x y⦄, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y

def Lone (G : SimpleGraph V) (v : V) (c : V → Fin 7) (x : V) : Prop :=
  ∀ ⦃z⦄, G.Adj v z → c z = c x → z = x

lemma singletonConn (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨x, rfl⟩⟩ }
  rintro ⟨u, hu⟩ ⟨w, hw⟩
  change u = x at hu
  change w = x at hw
  subst u w
  exact Reachable.refl _

lemma allColors (hc : IsCritical8 G) {v : V} {c : V → Fin 7} (hp : Off G v c)
    (k : Fin 7) : ∃ z, G.Adj v z ∧ c z = k := by
  classical
  by_contra! h
  apply hc.1
  refine ⟨Coloring.mk (fun x => if x = v then k else c x) ?_⟩
  intro x y e
  by_cases hx : x = v
  · subst x
    simpa only [ite_true, if_neg e.ne.symm] using (h y e).symm
  by_cases hy : y = v
  · subst y
    simpa only [if_neg hx, ite_true] using h x e.symm
  simpa only [if_neg hx, if_neg hy] using hp hx hy e

lemma pairColor [Fintype V] (hc : IsCritical8 G) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃ c, Off G v c ∧ c a = c b := by
  classical
  let S : Set V := {x | x ≠ v ∧ x ≠ b}
  let π : V → S := fun x => if h : x ∈ S then ⟨x, h⟩ else ⟨a, ha.ne.symm, hab⟩
  let F : S → Set V := fun w => {x | π x = w}
  let H : SimpleGraph S :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, G.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, e⟩ => ⟨hne.symm, y, hy, x, hx, e.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hp : ∀ x, (π x).val = if x = v ∨ x = b then a else x := by
    intro x
    by_cases hx : x = v <;> by_cases hy : x = b <;> simp [π, S, hx, hy]
  have hf (i : S) (x : V) : x ∈ F i ↔ (if x = v ∨ x = b then a else x) = i.val := by
    rw [← hp]
    exact Subtype.ext_iff
  have hmem (i : S) : i.val ∈ F i := by
    rw [hf]
    simp [i.property.1, i.property.2]
  have hminor : IsMinor H G := by
    refine ⟨F, fun i => ⟨i.val, hmem i⟩, ?_, ?_, fun i j e => e.2⟩
    · intro i
      by_cases hi : a = i.val
      · have he : F i = {v, a} ∪ ({v, b} : Set V) := by
          ext x
          rw [hf, ← hi]
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          split <;> tauto
        rw [he]
        exact induce_union_connected (induce_pair_connected_of_adj ha).preconnected
          (induce_pair_connected_of_adj hb).preconnected ⟨v, Or.inl rfl, Or.inl rfl⟩
      · have he : F i = {i.val} := by
          apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (hmem i))
          intro x hx
          rw [hf] at hx
          split at hx
          · exact (hi hx).elim
          · exact hx
        rw [he]
        exact singletonConn G _
    · intro i j h
      exact Set.disjoint_left.mpr fun x hi hj => h ((show π x = i from hi).symm.trans hj)
  have hproper : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    have hlt : S.ncard < (Set.univ : Set V).ncard :=
      Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h => (h (Set.mem_univ v)).1 rfl⟩
    have eq : Fintype.card S = Fintype.card V := Fintype.card_congr e.toEquiv
    rw [Set.ncard_eq_toFinset_card', Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
    simp [eq] at hlt
  obtain ⟨c⟩ := hc.2 S H hminor hproper
  refine ⟨fun x => c (π x), ?_, congrArg c (Subtype.ext ?_)⟩
  · intro x y hx hy e
    apply c.valid
    refine ⟨?_, x, rfl, y, rfl, e⟩
    intro h
    have he := congrArg Subtype.val h
    rw [hp, hp] at he
    simp only [hx, hy, false_or] at he
    split at he <;> split at he
    · exact e.ne (by grind)
    · exact hn (by grind [Adj.symm])
    · exact hn (by grind [Adj.symm])
    · exact e.ne he
  · simp [hp, ha.ne.symm, hab]

lemma kempeColor [Fintype V] (hc : IsCritical8 G) {v a b : V}
    (hv : (G.neighborSet v).ncard = 8)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃ c, Off G v c ∧ ∀ x, G.Adj v x → x ≠ a → x ≠ b → Lone G v c x := by
  classical
  obtain ⟨c, h, e⟩ := pairColor hc ha hb hab hn
  let S := G.neighborSet v \ {b}
  have im : c '' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨z, hz, eq⟩ := allColors hc h i
    by_cases hzb : z = b
    · subst z
      exact ⟨a, ⟨ha, hab⟩, e.trans eq⟩
    exact ⟨z, ⟨hz, hzb⟩, eq⟩
  have hinj : Set.InjOn c S := by
    apply (Set.ncard_image_iff (Set.toFinite S)).mp
    rw [im, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet v from hb), hv]
  refine ⟨c, h, ?_⟩
  intro x hx hxa hxb z hz he
  by_cases hzb : z = b
  · subst z
    exact (hxa (hinj ⟨hx, hxb⟩ ⟨ha, hab⟩ (e.trans he).symm)).elim
  exact hinj ⟨hz, hzb⟩ ⟨hx, hxb⟩ he

lemma region (G : SimpleGraph V) (X : Set V) {x : V} (hx : x ∈ X) :
    ∃ S : Set V, x ∈ S ∧ S ⊆ X ∧ (G.induce S).Connected ∧
      ∀ ⦃p q⦄, p ∈ S → q ∈ X → G.Adj p q → q ∈ S := by
  let U : Set (Set V) := {T | x ∈ T ∧ T ⊆ X ∧ (G.induce T).Connected}
  have h1 : {x} ∈ U := ⟨rfl, Set.singleton_subset_iff.mpr hx, singletonConn G x⟩
  have hm : x ∈ ⋃₀ U := Set.mem_sUnion.mpr ⟨_, h1, rfl⟩
  have hs : ⋃₀ U ⊆ X := Set.sUnion_subset fun _ h => h.2.1
  have hcon : (G.induce (⋃₀ U)).Connected :=
    induce_sUnion_connected_of_pairwise_not_disjoint ⟨_, h1⟩
      (fun h k => ⟨x, h.1, k.1⟩) (fun h => h.2.2)
  refine ⟨_, hm, hs, hcon, ?_⟩
  intro p q hp hq e
  have hu : (⋃₀ U) ∪ {q} ∈ U :=
    ⟨Or.inl hm, Set.union_subset hs (Set.singleton_subset_iff.mpr hq),
      connected_induce_union hcon.preconnected (singletonConn G q).preconnected hp rfl e⟩
  exact Set.mem_sUnion.mpr ⟨_, hu, Or.inr rfl⟩

structure Root (G : SimpleGraph V) (v x : V) (P : Set V) : Prop where
  mem : x ∈ P
  conn : (G.induce P).Connected
  avoid : v ∉ P
  only : ∀ ⦃z⦄, z ∈ P → G.Adj v z → z = x

def Hits (G : SimpleGraph V) (P : Set V) (y : V) : Prop :=
  ∃ z ∈ P, G.Adj z y

-- A Kempe component with its far endpoint removed can be added to the
-- branch at x, and is confined to the two colors of its terminals.
lemma arm (hc : IsCritical8 G) {v x y : V} {c : V → Fin 7} (hp : Off G v c)
    (hx : G.Adj v x) (_hy : G.Adj v y) (hxy : x ≠ y) (lx : Lone G v c x)
    (ly : Lone G v c y) :
    ∃ P : Set V, Root G v x P ∧ Hits G P y ∧ ∀ z ∈ P, c z = c x ∨ c z = c y := by
  classical
  let X : Set V := {z | z ≠ v ∧ z ≠ y ∧ (c z = c x ∨ c z = c y)}
  obtain ⟨P, hP, sub, conn, grow⟩ := region G X
    (show x ∈ X from ⟨hx.ne.symm, hxy, Or.inl rfl⟩)
  have hroot : Root G v x P := by
    refine ⟨hP, conn, fun h => (sub h).1 rfl, ?_⟩
    intro z hz e
    rcases (sub hz).2.2 with he | he
    · exact lx e he
    exact ((sub hz).2.1 (ly e he)).elim
  refine ⟨P, hroot, ?_, fun z hz => (sub hz).2.2⟩
  by_contra hn
  let τ := Equiv.swap (c x) (c y)
  have cross (p q : V) (hq : q ≠ v) (h : G.Adj p q) (pm : p ∈ P) (qm : q ∉ P) :
      τ (c p) ≠ c q := by
    intro he
    apply qm
    refine grow pm ⟨hq, fun e => hn ⟨p, pm, e ▸ h⟩, ?_⟩ h
    rw [← he]
    rcases (sub pm).2.2 with eq | eq
    · right
      rw [eq, Equiv.swap_apply_left]
    left
    rw [eq, Equiv.swap_apply_right]
  let d : V → Fin 7 := fun z => if z ∈ P then τ (c z) else c z
  have hd : Off G v d := by
    intro p q hpv hqv e
    by_cases pm : p ∈ P <;> by_cases qm : q ∈ P <;> simp only [d, pm, qm, ite_true, ite_false]
    · exact τ.injective.ne (hp hpv hqv e)
    · exact cross p q hqv e pm qm
    · exact (cross q p hpv e.symm qm pm).symm
    exact hp hpv hqv e
  obtain ⟨z, hz, he⟩ := allColors hc hd (c x)
  by_cases zm : z ∈ P
  · have ez := hroot.only zm hz
    subst z
    have eq : c x = c y := by simpa [d, hP, τ, eq_comm] using he
    exact hxy (ly hx eq)
  have ez : z = x := lx hz (by simpa [d, zm] using he)
  exact zm (ez ▸ hP)

lemma star (hc : IsCritical8 G) {v x : V} {c : V → Fin 7} (hp : Off G v c)
    (hx : G.Adj v x) (lx : Lone G v c x) :
    ∃ P : Set V, Root G v x P ∧
      ∀ y, G.Adj v y → x ≠ y → Lone G v c y → Hits G P y := by
  let U : Set (Set V) := {T | Root G v x T}
  have h1 : {x} ∈ U :=
    ⟨rfl, singletonConn G x, hx.ne, fun _ hz _ => hz⟩
  refine ⟨⋃₀ U, ⟨Set.mem_sUnion.mpr ⟨_, h1, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact induce_sUnion_connected_of_pairwise_not_disjoint ⟨_, h1⟩
      (fun h k => ⟨x, h.mem, k.mem⟩) (fun h => h.conn)
  · intro h
    obtain ⟨_, ht, hv⟩ := Set.mem_sUnion.mp h
    exact ht.avoid hv
  · intro z h e
    obtain ⟨_, ht, hz⟩ := Set.mem_sUnion.mp h
    exact ht.only hz e
  intro y hy hxy ly
  obtain ⟨T, ht, ⟨z, hz, e⟩, _⟩ := arm hc hp hx hy hxy lx ly
  exact ⟨z, Set.mem_sUnion.mpr ⟨T, ht, hz⟩, e⟩

def Touch (G : SimpleGraph V) (P Q : Set V) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, G.Adj x y

lemma Touch.flip {P Q : Set V} (e : Touch G P Q) : Touch G Q P := by
  obtain ⟨x, hx, y, hy, h⟩ := e
  exact ⟨y, hy, x, hx, h.symm⟩

lemma minorList (L : List (Set V)) (hL : L.length = 7)
    (hconn : ∀ P ∈ L, (G.induce P).Connected)
    (hp : L.Pairwise (fun P Q => Disjoint P Q ∧ Touch G P Q)) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  let f : Fin 7 → Set V := fun i => L.get (i.cast hL.symm)
  have hf (i : Fin 7) : (G.induce (f i)).Connected :=
    hconn _ (List.get_mem L _)
  have ht (i j : Fin 7) (h : i < j) : Disjoint (f i) (f j) ∧ Touch G (f i) (f j) :=
    List.pairwise_iff_get.mp hp (i.cast hL.symm) (j.cast hL.symm) h
  have he (i j : Fin 7) (h : i ≠ j) : Disjoint (f i) (f j) ∧ Touch G (f i) (f j) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ht i j h
    · exact ⟨(ht j i h).1.symm, (ht j i h).2.flip⟩
  refine ⟨f, ?_, hf, fun i j h => (he i j h).1, fun i j h => (he i j h.ne).2⟩
  intro i
  obtain ⟨x, hx⟩ := (hf i).nonempty
  exact ⟨x, hx⟩

-- A five-clique and two disjoint connected sets meeting it by edges.
lemma twoExtra [Fintype V] (S P Q : Set V)
    (hS : S.ncard = 5) (hcl : G.IsClique S)
    (hp : (G.induce P).Connected) (hq : (G.induce Q).Connected)
    (hsp : Disjoint S P) (hsq : Disjoint S Q) (hpq : Disjoint P Q)
    (ep : ∀ x ∈ S, Hits G P x) (eq : ∀ x ∈ S, Hits G Q x)
    (epq : Touch G P Q) : IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  classical
  let W := Option (Option S)
  let f : W → Set V
    | none => P
    | some none => Q
    | some (some x) => {x.val}
  have hf (x : W) : (G.induce (f x)).Connected := by
    rcases x with _ | (_ | x)
    · exact hp
    · exact hq
    · exact singletonConn G _
  have he (x y : W) (h : x ≠ y) : Disjoint (f x) (f y) ∧ Touch G (f x) (f y) := by
    have ht (T : Set V) (d : Disjoint S T) (e : ∀ x ∈ S, Hits G T x) (z : S) :
        Disjoint T {z.val} ∧ Touch G T {z.val} := by
      obtain ⟨w, hw, he⟩ := e _ z.property
      exact ⟨Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp d z.property),
        w, hw, z.val, rfl, he⟩
    rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y)
    · exact (h rfl).elim
    · exact ⟨hpq, epq⟩
    · exact ht P hsp ep y
    · exact ⟨hpq.symm, epq.flip⟩
    · exact (h rfl).elim
    · exact ht Q hsq eq y
    · exact ⟨(ht P hsp ep x).1.symm, (ht P hsp ep x).2.flip⟩
    · exact ⟨(ht Q hsq eq x).1.symm, (ht Q hsq eq x).2.flip⟩
    · have hn : x.val ≠ y.val := fun eqv => h (by rw [Subtype.ext eqv])
      exact ⟨Set.disjoint_singleton.mpr hn, x.val, rfl, y.val, rfl, hcl x.property y.property hn⟩
  have card : Fintype.card W = 7 := by
    rw [Set.ncard_eq_toFinset_card'] at hS
    simp only [W, Fintype.card_option]
    simpa using congrArg (fun n : ℕ => n + 1 + 1) hS
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => f (e i), ?_, fun i => hf (e i), fun i j h => (he _ _ (e.injective.ne h)).1,
    fun i j h => (he _ _ (e.injective.ne h.ne)).2⟩
  intro i
  obtain ⟨x, hx⟩ := (hf (e i)).nonempty
  exact ⟨x, hx⟩

def Triple (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x ∈ G.neighborSet v, ∀ y ∈ G.neighborSet v, ∀ z ∈ G.neighborSet v,
    x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

def Four (G : SimpleGraph V) (v : V) : Prop :=
  ∃ A B : Set V, A.ncard = 4 ∧ B.ncard = 4 ∧ Disjoint A B ∧
    G.IsClique A ∧ G.IsClique B ∧ A ∪ B = G.neighborSet v

def TwoPaths (G : SimpleGraph V) : Prop :=
  ∀ S A B : Set V, S.ncard ≤ 5 → A.ncard = 2 → B.ncard = 2 →
    Disjoint S A → Disjoint S B → Disjoint A B →
    ∃ P Q : Set V, (G.induce P).Connected ∧ (G.induce Q).Connected ∧
      Disjoint P Q ∧ Disjoint S P ∧ Disjoint S Q ∧ (P ∩ A).Nonempty ∧
      (P ∩ B).Nonempty ∧ (Q ∩ A).Nonempty ∧ (Q ∩ B).Nonempty

lemma cone [Fintype V] {v : V} {W : Set V}
    (ws : W ⊆ G.neighborSet v) (wc : G.IsClique W) :
    (insert v W).ncard = W.ncard + 1 ∧ G.IsClique (insert v W) := by
  exact ⟨Set.ncard_insert_of_notMem (fun h => (show G.Adj v v from ws h).ne rfl),
    isClique_insert.mpr ⟨wc, fun _ hx _ => ws hx⟩⟩

lemma dominates {v x z : V} (hi : Triple G v) (hx : G.Adj v x) (hz : G.Adj v z)
    (hxz : x ≠ z) (hn : ¬ G.Adj x z) {w : V} (hw : G.Adj v w)
    (hxw : x ≠ w) (hzw : z ≠ w) : G.Adj x w ∨ G.Adj z w :=
  (hi x hx z hz w hw hxz hzw hxw).resolve_left hn |>.symm

-- An induced three-vertex path in the four remaining neighbors dominates
-- the four-clique. The fourth vertex can be joined to it by a Kempe star.
lemma noP3 [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    {v : V} (hv : (G.neighborSet v).ncard = 8) (hi : Triple G v)
    {W : Set V} (ws : W ⊆ G.neighborSet v) (wn : W.ncard = 4) (wc : G.IsClique W)
    {x y z : V} (hx : x ∈ G.neighborSet v \ W) (hy : y ∈ G.neighborSet v \ W)
    (hz : z ∈ G.neighborSet v \ W) (exy : G.Adj x y) (eyz : G.Adj y z)
    (hxz : x ≠ z) (hn : ¬ G.Adj x z) : False := by
  classical
  obtain ⟨t, ht, htx, hty, htz⟩ :
      ∃ t ∈ G.neighborSet v \ W, t ≠ x ∧ t ≠ y ∧ t ≠ z := by
    by_contra! h
    have sub : G.neighborSet v \ W ⊆ {x, y, z} := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact or_iff_not_imp_left.mpr fun hpx => or_iff_not_imp_left.mpr (h p hp hpx)
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_sdiff ws, hv, wn] at le
    have := Set.ncard_insert_le x ({y, z} : Set V)
    rw [Set.ncard_pair eyz.ne] at this
    omega
  obtain ⟨c, hp, hl⟩ := kempeColor hc hv hx.1 hz.1 hxz hn
  obtain ⟨P, hP, hit⟩ := star hc hp ht.1 (hl t ht.1 htx htz)
  let Q : Set V := {x, y} ∪ {y, z}
  have hQ : (G.induce Q).Connected :=
    induce_union_connected (induce_pair_connected_of_adj exy).preconnected
      (induce_pair_connected_of_adj eyz).preconnected ⟨y, Or.inr rfl, Or.inl rfl⟩
  have qmem (u : V) (hu : u ∈ Q) : u ∈ G.neighborSet v \ W ∧ t ≠ u := by
    simp only [Q, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with (rfl | rfl) | (rfl | rfl)
    · exact ⟨hx, htx⟩
    · exact ⟨hy, hty⟩
    · exact ⟨hy, hty⟩
    · exact ⟨hz, htz⟩
  obtain ⟨h5, cl⟩ := cone ws wc
  rw [wn] at h5
  apply hno
  refine twoExtra (insert v W) P Q h5 cl hP.conn hQ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Set.disjoint_insert_left.mpr ⟨hP.avoid, Set.disjoint_left.mpr ?_⟩
    intro w hw h
    exact ht.2 (hP.only h (ws hw) ▸ hw)
  · apply Set.disjoint_right.mpr
    intro p h h'
    have hm := (qmem _ h).1
    rcases h' with rfl | h'
    · exact (show G.Adj p p from hm.1).ne rfl
    exact hm.2 h'
  · exact Set.disjoint_left.mpr fun p h h' =>
      (qmem p h').2 (hP.only h (qmem p h').1.1).symm
  · rintro w (rfl | hw)
    · exact ⟨t, hP.mem, (show G.Adj w t from ht.1).symm⟩
    exact hit w (ws hw) (fun h => ht.2 (h ▸ hw))
      (hl w (ws hw) (fun h => hx.2 (h ▸ hw)) (fun h => hz.2 (h ▸ hw)))
  · rintro w (rfl | hw)
    · exact ⟨x, Or.inl (Or.inl rfl), (show G.Adj w x from hx.1).symm⟩
    rcases dominates hi hx.1 hz.1 hxz hn (ws hw)
        (fun h => hx.2 (h ▸ hw)) (fun h => hz.2 (h ▸ hw)) with e | e
    · exact ⟨x, Or.inl (Or.inl rfl), e⟩
    exact ⟨z, Or.inr (Or.inr rfl), e⟩
  · rcases dominates hi hx.1 hz.1 hxz hn ht.1 htx.symm htz.symm with e | e
    · exact ⟨t, hP.mem, x, Or.inl (Or.inl rfl), e.symm⟩
    exact ⟨t, hP.mem, z, Or.inr (Or.inr rfl), e.symm⟩

lemma noTwoPairs [Fintype V] (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (hlink : TwoPaths G) {v : V} (hi : Triple G v)
    {W : Set V} (ws : W ⊆ G.neighborSet v) (wn : W.ncard = 4) (wc : G.IsClique W)
    {A B : Set V} (sa : A ⊆ G.neighborSet v \ W) (sb : B ⊆ G.neighborSet v \ W)
    (na : A.ncard = 2) (nb : B.ncard = 2) (dab : Disjoint A B)
    (ca : G.IsClique A) (hn : ∀ x ∈ A, ∀ z ∈ B, ¬ G.Adj x z) : False := by
  obtain ⟨h5, cl⟩ := cone ws wc
  rw [wn] at h5
  have ds : ∀ T : Set V, T ⊆ G.neighborSet v \ W → Disjoint (insert v W) T := by
    intro T sub
    refine Set.disjoint_insert_left.mpr ⟨fun h => (show G.Adj v v from (sub h).1).ne rfl,
      Set.disjoint_left.mpr fun _ h h' => (sub h').2 h⟩
  have cross (T : Set V) (ta : (T ∩ A).Nonempty) (tb : (T ∩ B).Nonempty) :
      ∀ w ∈ insert v W, Hits G T w := by
    obtain ⟨x, xt, xa⟩ := ta
    obtain ⟨z, zt, zb⟩ := tb
    have hx := sa xa
    have hz := sb zb
    rintro w (rfl | hw)
    · exact ⟨x, xt, (show G.Adj w x from hx.1).symm⟩
    have hxz : x ≠ z := fun e => Set.disjoint_left.mp dab (e ▸ xa) zb
    rcases dominates hi hx.1 hz.1 hxz (hn _ xa _ zb) (ws hw)
        (fun h => hx.2 (h ▸ hw)) (fun h => hz.2 (h ▸ hw)) with e | e
    · exact ⟨x, xt, e⟩
    exact ⟨z, zt, e⟩
  obtain ⟨P, Q, cp, cq, dpq, dsp, dsq, pa, pb, qa, qb⟩ :=
    hlink _ _ _ h5.le na nb (ds A sa) (ds B sb) dab
  apply hno
  refine twoExtra _ _ _ h5 cl cp cq dsp dsq dpq (cross P pa pb) (cross Q qa qb) ?_
  obtain ⟨x, xp, xa⟩ := pa
  obtain ⟨y, yq, ya⟩ := qa
  exact ⟨x, xp, y, yq, ca xa ya (fun e => Set.disjoint_left.mp dpq (e ▸ xp) yq)⟩

lemma isolated [Fintype V] (hsmall : ∀ S : Set V, S.ncard = 6 → G.IsClique S → False)
    {v : V} (hv : (G.neighborSet v).ncard = 8) (hi : Triple G v)
    {W : Set V} (ws : W ⊆ G.neighborSet v) (wn : W.ncard = 4) (wc : G.IsClique W)
    {x : V} (hx : x ∈ G.neighborSet v \ W) {T : Set V}
    (ts : T ⊆ G.neighborSet v \ W) (tn : T.ncard = 3) (tc : G.IsClique T)
    (nx : x ∉ T) (n : ∀ y ∈ T, ¬ G.Adj x y) : Four G v := by
  have no5 (S : Set V) (sub : S ⊆ G.neighborSet v) (card : S.ncard = 5)
      (cl : G.IsClique S) : False := by
    obtain ⟨h, c⟩ := cone sub cl
    exact hsmall _ (by rw [h, card]) c
  obtain ⟨w, hw, xw⟩ : ∃ w ∈ W, ¬ G.Adj x w := by
    by_contra! h
    exact no5 (insert x W) (Set.insert_subset_iff.mpr ⟨hx.1, ws⟩)
      (by rw [Set.ncard_insert_of_notMem hx.2, wn])
      (isClique_insert.mpr ⟨wc, fun a ha _ => h a ha⟩)
  have lone (a : V) (ha : a ∈ W) (xa : ¬ G.Adj x a) :
      G.IsClique (insert a T) := by
    apply isClique_insert.mpr
    refine ⟨tc, ?_⟩
    intro y hy hay
    exact ((dominates hi hx.1 (ws ha) (fun e => hx.2 (e ▸ ha)) xa (ts hy).1
      (fun e => nx (e ▸ hy)) hay).resolve_left (n y hy))
  have cl : G.IsClique (insert x (W \ {w})) := by
    refine isClique_insert.mpr ⟨wc.subset Set.sdiff_subset, ?_⟩
    intro a ha hxa
    by_contra h
    have hne : a ≠ w := ha.2
    have nW : w ∉ T := fun h => (ts h).2 hw
    have nA : a ∉ insert w T :=
      fun hm => hm.elim hne (fun ht => (ts ht).2 ha.1)
    refine no5 (insert a (insert w T)) ?_ ?_ ?_
    · exact Set.insert_subset_iff.mpr ⟨ws ha.1, Set.insert_subset_iff.mpr
        ⟨ws hw, fun _ ht => (ts ht).1⟩⟩
    · rw [Set.ncard_insert_of_notMem nA, Set.ncard_insert_of_notMem nW, tn]
    · refine isClique_insert.mpr ⟨lone w hw xw, ?_⟩
      intro b hb hab
      rcases hb with he | ht
      · exact wc ha.1 (he ▸ hw) hab
      exact (lone a ha.1 h) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ ht) hab
  let A := insert x (W \ {w})
  let B := insert w T
  have ca : A.ncard = 4 := by
    have xt : x ∉ W \ {w} := fun h => hx.2 h.1
    rw [Set.ncard_insert_of_notMem xt, Set.ncard_sdiff_singleton_of_mem hw, wn]
  have cb : B.ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (show w ∉ T from fun h => (ts h).2 hw), tn]
  have d : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro a aa ab
    rcases aa with h | h <;> rcases ab with k | k
    · exact hx.2 (h ▸ k ▸ hw)
    · exact nx (h ▸ k)
    · exact h.2 k
    · exact (ts k).2 h.1
  refine ⟨A, B, ca, cb, d, cl, lone w hw xw, Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · exact Set.union_subset (Set.insert_subset_iff.mpr
      ⟨hx.1, fun _ h => ws h.1⟩) (Set.insert_subset_iff.mpr ⟨ws hw, fun _ h => (ts h).1⟩)
  · rw [Set.ncard_union_eq d, ca, cb, hv]

lemma fromFour [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (hsmall : ∀ S : Set V, S.ncard = 6 → G.IsClique S → False)
    (hlink : TwoPaths G) {v : V} (hv : (G.neighborSet v).ncard = 8) (hi : Triple G v)
    {W : Set V} (ws : W ⊆ G.neighborSet v) (wn : W.ncard = 4) (wc : G.IsClique W) :
    Four G v := by
  classical
  let J := G.neighborSet v \ W
  have nj : J.ncard = 4 := by rw [Set.ncard_sdiff ws, hv, wn]
  by_cases jc : G.IsClique J
  · exact ⟨W, J, wn, nj, Set.disjoint_sdiff_right, wc, jc, Set.union_sdiff_cancel ws⟩
  rw [isClique_iff, Set.Pairwise] at jc
  push Not at jc
  obtain ⟨x, hx, z, hz, hxz, hn⟩ := jc
  let A := {y ∈ J | y = x ∨ G.Adj x y}
  let B := J \ A
  have sa : A ⊆ J := fun _ h => h.1
  have sb : B ⊆ J := Set.sdiff_subset
  have dab : Disjoint A B := Set.disjoint_sdiff_right
  have ax : x ∈ A := ⟨hx, Or.inl rfl⟩
  have bz : z ∈ B := ⟨hz, fun h => h.2.elim hxz.symm hn⟩
  have bmiss (y : V) (hy : y ∈ B) : ¬ G.Adj x y := fun e => hy.2 ⟨hy.1, Or.inr e⟩
  have ca : G.IsClique A := by
    intro p hp q hq hpq
    by_contra he
    rcases hp.2 with px | px <;> rcases hq.2 with qx | qx
    · exact hpq (px.trans qx.symm)
    · exact he (px ▸ qx)
    · exact he (qx ▸ px.symm)
    exact noP3 hc hno hv hi ws wn wc hp.1 hx hq.1 px.symm qx hpq he
  have cb : G.IsClique B := by
    intro p hp q hq hpq
    exact (dominates hi hx.1 (sb hp).1 (fun e => hp.2 (e ▸ ax)) (bmiss p hp)
      (sb hq).1 (fun e => hq.2 (e ▸ ax)) hpq).resolve_left (bmiss q hq)
  have sep : ∀ p ∈ A, ∀ q ∈ B, ¬ G.Adj p q := by
    intro p hp q hq e
    rcases hp.2 with px | px
    · exact bmiss q hq (px ▸ e)
    exact noP3 hc hno hv hi ws wn wc hx hp.1 hq.1 px e (fun h => hq.2 (h ▸ ax)) (bmiss q hq)
  have n := Set.ncard_sdiff_add_ncard_of_subset sa
  change B.ncard + A.ncard = J.ncard at n
  have ap := (Set.ncard_pos (Set.toFinite A)).mpr ⟨x, ax⟩
  have bp := (Set.ncard_pos (Set.toFinite B)).mpr ⟨z, bz⟩
  rcases show A.ncard = 1 ∨ B.ncard = 1 ∨ (A.ncard = 2 ∧ B.ncard = 2) by omega with h | h | h
  · exact isolated hsmall hv hi ws wn wc hx sb (by omega) cb
      (Set.disjoint_left.mp dab ax) (sep x ax)
  · exact isolated hsmall hv hi ws wn wc hz sa (by omega) ca
      (Set.disjoint_right.mp dab bz) (fun p hp e => sep p hp z bz e.symm)
  exact (noTwoPairs hno hlink hi ws wn wc sa sb h.1 h.2 dab ca sep).elim

-- The Ramsey case. Edges already ensure the four vertices are distinct.
def Avoid4 (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
    G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d → False

lemma avoidFrom [Fintype V] {U : Set V}
    (hn : ¬ ∃ W ⊆ U, W.ncard = 4 ∧ G.IsClique W) : Avoid4 G U := by
  intro a b c d ha hb hc hd ab ac ad bc bd cd
  apply hn
  refine ⟨{a, b, c, d}, ?_, ?_, ?_⟩
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, ha, hb, hc, hd, and_self]
  · exact Set.ncard_eq_four.mpr ⟨a, b, c, d, ab.ne, ac.ne, ad.ne, bc.ne, bd.ne, cd.ne, rfl⟩
  simp only [isClique_insert, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  exact ⟨⟨⟨isClique_singleton _, fun _ => cd⟩, fun _ => bc, fun _ => bd⟩,
    fun _ => ab, fun _ => ac, fun _ => ad⟩

lemma missed [Fintype V] {v : V} (hi : Triple G v) {x : V} (hx : G.Adj v x) :
    G.IsClique ((G.neighborSet v \ G.neighborSet x) \ {x}) := by
  intro y hy z hz hyz
  have hxy : x ≠ y := (show y ≠ x from hy.2).symm
  have hxz : x ≠ z := (show z ≠ x from hz.2).symm
  exact ((hi _ hx _ hy.1.1 _ hz.1.1 hxy hyz hxz).resolve_left hy.1.2).resolve_right hz.1.2

lemma upper [Fintype V] {U T : Set V} (h4 : Avoid4 G U) (ts : T ⊆ U)
    (tc : G.IsClique T) : T.ncard ≤ 3 := by
  by_contra! h
  obtain ⟨A, aT, nA⟩ := Set.exists_subset_card_eq (show 4 ≤ T.ncard from h)
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Set.ncard_eq_four.mp nA
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at aT
  obtain ⟨ha, hb, hc, hd⟩ := aT
  exact h4 (ts ha) (ts hb) (ts hc) (ts hd) (tc ha hb ab) (tc ha hc ac)
    (tc ha hd ad) (tc hb hc bc) (tc hb hd bd) (tc hc hd cd)

lemma commonBound [Fintype V] {v : V} (hi : Triple G v) (h4 : Avoid4 G (G.neighborSet v))
    {x y : V} (hx : G.Adj v x) (hy : G.Adj v y) (xy : G.Adj x y) :
    ((G.neighborSet v ∩ G.neighborSet x) ∩ G.neighborSet y).ncard ≤ 2 := by
  by_contra! h
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := (Set.two_lt_ncard (Set.toFinite _)).mp h
  have no : ∀ a ∈ (G.neighborSet v ∩ G.neighborSet x) ∩ G.neighborSet y,
      ∀ b ∈ (G.neighborSet v ∩ G.neighborSet x) ∩ G.neighborSet y, ¬ G.Adj a b :=
    fun _ ha _ hb => h4 hx hy ha.1.1 hb.1.1 xy ha.1.2 hb.1.2 ha.2 hb.2
  exact (hi p hp.1.1 q hq.1.1 r hr.1.1 pq qr pr).elim (no _ hp _ hq)
    (fun e => e.elim (no _ hq _ hr) (no _ hp _ hr))

-- There is a vertex with exactly three non-neighbors. Otherwise all local
-- degrees are at least five and a neighborhood of size five is complete
-- to the three vertices outside it.
lemma threeMissed [Fintype V] {v : V} (hv : (G.neighborSet v).ncard = 8)
    (hi : Triple G v) (h4 : Avoid4 G (G.neighborSet v)) :
    ∃ x ∈ G.neighborSet v, ((G.neighborSet v \ G.neighborSet x) \ {x}).ncard = 3 := by
  classical
  by_contra! hn
  let U := G.neighborSet v
  have bnd (x : V) (hx : x ∈ U) : (U \ G.neighborSet x).ncard ≤ 3 := by
    have hmx : x ∈ U \ G.neighborSet x := ⟨hx, fun h => (show G.Adj x x from h).ne rfl⟩
    have h1 := Set.ncard_sdiff_singleton_add_one hmx
    have h2 := upper h4 (T := (U \ G.neighborSet x) \ {x})
      (fun _ h => h.1.1) (missed hi hx)
    have h3 := hn x hx
    change ((U \ G.neighborSet x) \ {x}).ncard ≠ 3 at h3
    omega
  have u8 : U.ncard = 8 := hv
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite U)).mp (by omega)
  let N := U ∩ G.neighborSet x
  have nm : N.ncard + (U \ G.neighborSet x).ncard = U.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard ..
  have lb : 5 ≤ N.ncard := by have := bnd x hx; omega
  have nbound (y : V) (hy : y ∈ N) : N.ncard ≤ 5 ∧ U \ G.neighborSet y ⊆ N := by
    have c : (N ∩ G.neighborSet y).ncard ≤ 2 := commonBound hi h4 hx hy.1 hy.2
    have h2 : N.ncard = (N ∩ G.neighborSet y).ncard + (N \ G.neighborSet y).ncard :=
      (Set.ncard_inter_add_ncard_sdiff_eq_ncard ..).symm
    have sub : N \ G.neighborSet y ⊆ U \ G.neighborSet y := fun _ h => ⟨h.1.1, h.2⟩
    have h3 := Set.ncard_le_ncard sub
    have h4' := bnd y hy.1
    refine ⟨by omega, ?_⟩
    rw [← Set.eq_of_subset_of_ncard_le sub (by omega)]
    exact Set.sdiff_subset
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite N)).mp (by omega)
  have ny := (nbound y hy).1
  have other : ((U \ G.neighborSet x) \ {x}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem
      (show x ∈ U \ G.neighborSet x from ⟨hx, fun h => (show G.Adj x x from h).ne rfl⟩)]
    omega
  obtain ⟨a, b, ab, eq⟩ := Set.ncard_eq_two.mp other
  have ha : a ∈ (U \ G.neighborSet x) \ {x} := eq.symm ▸ Set.mem_insert _ _
  have hb : b ∈ (U \ G.neighborSet x) \ {x} := eq.symm ▸ Set.mem_insert_of_mem _ rfl
  have comp (p : V) (hp : p ∈ N) (z : V) (hz : z ∈ U \ G.neighborSet x) : G.Adj p z := by
    by_contra h
    exact hz.2 ((nbound p hp).2 ⟨hz.1, h⟩).2
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ :=
    (Set.two_lt_ncard (Set.toFinite N)).mp (by omega)
  have anti (m : V) (hm : m ∈ N) (n : V) (hn' : n ∈ N) : ¬ G.Adj m n :=
    fun e => h4 hm.1 hn'.1 ha.1.1 hb.1.1 e (comp _ hm _ ha.1) (comp _ hm _ hb.1)
      (comp _ hn' _ ha.1) (comp _ hn' _ hb.1) (missed hi hx ha hb ab)
  exact (hi _ hp.1 _ hq.1 _ hr.1 pq qr pr).elim (anti p hp q hq)
    (fun e => e.elim (anti q hq r hr) (anti p hp r hr))

lemma disjointColors {v x y w z : V} {c : V → Fin 7} {P Q : Set V}
    (hx : Lone G v c x) (hy : Lone G v c y) (hw : G.Adj v w) (hz : G.Adj v z)
    (p : ∀ t ∈ P, c t = c x ∨ c t = c y)
    (q : ∀ t ∈ Q, c t = c w ∨ c t = c z)
    (xw : x ≠ w) (xz : x ≠ z) (yw : y ≠ w) (yz : y ≠ z) : Disjoint P Q := by
  apply Set.disjoint_left.mpr
  intro t ht kt
  rcases p t ht with h | h <;> rcases q t kt with k | k
  · exact xw (hx hw (k.symm.trans h)).symm
  · exact xz (hx hz (k.symm.trans h)).symm
  · exact yw (hy hw (k.symm.trans h)).symm
  · exact yz (hy hz (k.symm.trans h)).symm

lemma Root.out {v x z : V} {P : Set V} (h : Root G v x P)
    (hz : G.Adj v z) (hxz : x ≠ z) : z ∉ P := fun m => hxz (h.only m hz).symm

lemma Root.extend {v x z : V} {P : Set V} (h : Root G v x P)
    (hz : G.Adj z x) : (G.induce (insert z P)).Connected := by
  rw [← Set.singleton_union]
  exact connected_induce_union (singletonConn G z).preconnected h.conn.preconnected
    rfl h.mem hz

-- The required eight-vertex pattern is a triangle a,b,c, a path p,q,r,s,
-- a common neighbor x of the path, and six cross edges. We use three
-- simultaneous Kempe arms pc, qs, ar, and contract xp and bq.
lemma pattern [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    {v : V} (hv : (G.neighborSet v).ncard = 8)
    {x a b c p q r s : V} (vx : G.Adj v x)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (vp : G.Adj v p) (vq : G.Adj v q) (vr : G.Adj v r) (vs : G.Adj v s)
    (xa : ¬ G.Adj x a) (xb : ¬ G.Adj x b) (xc : ¬ G.Adj x c) (nxb : x ≠ b)
    (xp : G.Adj x p) (xq : G.Adj x q) (xr : G.Adj x r) (xs : G.Adj x s)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (pq : G.Adj p q) (qr : G.Adj q r) (rs : G.Adj r s)
    (pr : p ≠ r) (ps : p ≠ s) (qs : q ≠ s)
    (ap : G.Adj a p) (bp : G.Adj b p) (as' : G.Adj a s) (cs : G.Adj c s)
    (bq : G.Adj b q) (cr : G.Adj c r) : False := by
  have ax : a ≠ x := fun e => xb (e ▸ ab)
  have cx : c ≠ x := fun e => xb (e ▸ bc.symm)
  have sb : s ≠ b := fun e => xb (e ▸ xs)
  have rb : r ≠ b := fun e => xb (e ▸ xr)
  have pc : p ≠ c := fun e => xc (e ▸ xp)
  have ar : a ≠ r := fun e => xa (e ▸ xr)
  have cq : c ≠ q := fun e => xc (e ▸ xq)
  have qa : q ≠ a := fun e => xa (e ▸ xq)
  obtain ⟨f, hf, lone⟩ := kempeColor hc hv vx vb nxb xb
  have lp := lone _ vp xp.ne.symm bp.ne.symm
  have lq := lone _ vq xq.ne.symm bq.ne.symm
  have lr := lone _ vr xr.ne.symm rb
  have ls := lone _ vs xs.ne.symm sb
  have la := lone _ va ax ab.ne
  have lc := lone _ vc cx bc.ne.symm
  obtain ⟨P, hP, ⟨u, up, uc⟩, cp⟩ := arm hc hf vp vc pc lp lc
  obtain ⟨Q, hQ, ⟨w, wq, ws⟩, cQ⟩ := arm hc hf vq vs qs lq ls
  obtain ⟨R, hR, ⟨y, yr, yr'⟩, cR⟩ := arm hc hf va vr ar la lr
  have dpq := disjointColors lp lc vq vs cp cQ pq.ne ps cq cs.ne
  have dpr := disjointColors lp lc va vr cp cR ap.ne.symm pr ac.ne.symm cr.ne
  have dqr := disjointColors lq ls va vr cQ cR qa qr.ne as'.ne.symm rs.ne.symm
  let I := insert x P
  let J := insert b Q
  have di : v ∉ I := fun h => h.elim vx.ne hP.avoid
  have dj : v ∉ J := fun h => h.elim vb.ne hQ.avoid
  have dij : Disjoint I J :=
    Set.disjoint_insert_left.mpr ⟨fun h => h.elim nxb (hQ.out vx xq.ne.symm),
      Set.disjoint_insert_right.mpr ⟨hP.out vb bp.ne.symm, dpq⟩⟩
  have dir : Disjoint I R := Set.disjoint_insert_left.mpr ⟨hR.out vx ax, dpr⟩
  have djr : Disjoint J R := Set.disjoint_insert_left.mpr ⟨hR.out vb ab.ne, dqr⟩
  have ci : c ∉ I := fun h => h.elim cx (hP.out vc pc)
  have si : s ∉ I := fun h => h.elim xs.ne.symm (hP.out vs ps)
  have ri : r ∉ I := fun h => h.elim xr.ne.symm (hP.out vr pr)
  have cj : c ∉ J := fun h => h.elim bc.ne.symm (hQ.out vc cq.symm)
  have sj : s ∉ J := fun h => h.elim sb (hQ.out vs qs)
  have rj : r ∉ J := fun h => h.elim rb (hQ.out vr qr.ne)
  have xi : x ∈ I := Or.inl rfl
  have bj : b ∈ J := Or.inl rfl
  have pi' : p ∈ I := Or.inr hP.mem
  have qj : q ∈ J := Or.inr hQ.mem
  apply hno
  refine minorList [{v}, I, J, {c}, {s}, R, {r}] rfl ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨singletonConn G _, hP.extend xp, hQ.extend bq, singletonConn G _, singletonConn G _,
      hR.conn, singletonConn G _⟩
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, List.Pairwise.nil,
    Set.disjoint_singleton_left, Set.disjoint_singleton_right, Set.mem_singleton_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨di, v, rfl, x, xi, vx⟩, ⟨dj, v, rfl, b, bj, vb⟩,
      ⟨vc.ne, v, rfl, c, rfl, vc⟩, ⟨vs.ne, v, rfl, s, rfl, vs⟩,
      ⟨hR.avoid, v, rfl, a, hR.mem, va⟩, vr.ne, v, rfl, r, rfl, vr⟩
  · exact ⟨⟨dij, x, xi, q, qj, xq⟩, ⟨ci, u, Or.inr up, c, rfl, uc⟩,
      ⟨si, x, xi, s, rfl, xs⟩, ⟨dir, p, pi', a, hR.mem, ap.symm⟩,
      ri, x, xi, r, rfl, xr⟩
  · exact ⟨⟨cj, b, bj, c, rfl, bc⟩, ⟨sj, w, Or.inr wq, s, rfl, ws⟩,
      ⟨djr, b, bj, a, hR.mem, ab.symm⟩, rj, q, qj, r, rfl, qr⟩
  · exact ⟨⟨cs.ne, c, rfl, s, rfl, cs⟩, ⟨hR.out vc ac.ne, c, rfl, a, hR.mem, ac.symm⟩,
      cr.ne, c, rfl, r, rfl, cr⟩
  · exact ⟨⟨hR.out vs as'.ne, s, rfl, a, hR.mem, as'.symm⟩, rs.ne.symm, s, rfl, r, rfl, rs.symm⟩
  exact ⟨hR.out vr ar, y, yr, r, rfl, yr'⟩

-- Of the four neighbors of x, a pair of disjoint edges cannot be all
-- the edges. Each member of the triangle would cover one of the edges.
lemma pathOrder [Fintype V] {v x : V} (hi : Triple G v) (h4 : Avoid4 G (G.neighborSet v))
    {T N : Set V} (ts : T ⊆ G.neighborSet v) (tc : G.IsClique T) (tn : T.ncard = 3)
    (vx : G.Adj v x) (ns : N ⊆ G.neighborSet v ∩ G.neighborSet x)
    (nn : N.ncard = 4) (dt : Disjoint T N) :
    ∃ p ∈ N, ∃ q ∈ N, ∃ r ∈ N, ∃ s ∈ N, G.Adj p q ∧ G.Adj q r ∧ G.Adj r s ∧
      p ≠ r ∧ p ≠ s ∧ q ≠ s := by
  classical
  by_contra hn
  have n3 (p q r : V) (hp : p ∈ N) (hq : q ∈ N) (hr : r ∈ N) (pr : p ≠ r)
      (pq : G.Adj p q) (qr : G.Adj q r) : False := by
    have no : ¬ G.Adj p r :=
      fun e => h4 vx (ns hp).1 (ns hq).1 (ns hr).1 (ns hp).2 (ns hq).2 (ns hr).2 pq e qr
    have sub : ({p, q, r} : Set V) ⊆ N := by simp [Set.insert_subset_iff, Set.singleton_subset_iff, hp, hq, hr]
    have n3 : ({p, q, r} : Set V).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, pq.ne, pr, qr.ne, rfl⟩
    obtain ⟨s, hs, hne⟩ := (Set.ncard_pos (Set.toFinite (N \ {p, q, r}))).mp
      (by rw [Set.ncard_sdiff sub, nn, n3]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    rcases dominates hi (ns hp).1 (ns hr).1 pr no (ns hs).1 (Ne.symm hne.1) (Ne.symm hne.2.2) with e | e
    · exact hn ⟨s, hs, p, hp, q, hq, r, hr, e.symm, pq, qr, hne.2.1, hne.2.2, pr⟩
    exact hn ⟨p, hp, q, hq, r, hr, s, hs, pq, qr, e, pr, (Ne.symm hne.1), (Ne.symm hne.2.1)⟩
  obtain ⟨p, hp, q, hq, pq⟩ : ∃ p ∈ N, ∃ q ∈ N, G.Adj p q := by
    obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ :=
      (Set.two_lt_ncard (Set.toFinite N)).mp (by omega)
    rcases hi _ (ns hp).1 _ (ns hq).1 _ (ns hr).1 pq qr pr with e | e | e
    · exact ⟨p, hp, q, hq, e⟩
    · exact ⟨q, hq, r, hr, e⟩
    exact ⟨p, hp, r, hr, e⟩
  have n2 : (N \ {p, q}).ncard = 2 := by
    rw [Set.ncard_sdiff (show ({p, q} : Set V) ⊆ N from by simp [Set.insert_subset_iff, Set.singleton_subset_iff, hp, hq]), nn, Set.ncard_pair pq.ne]
  obtain ⟨r, s, rs, er⟩ := Set.ncard_eq_two.mp n2
  have hr : r ∈ N \ {p, q} := er.symm ▸ Set.mem_insert _ _
  have hs : s ∈ N \ {p, q} := er.symm ▸ Set.mem_insert_of_mem _ rfl
  have noP (t : V) (ht : t ∈ N \ {p, q}) : ¬ G.Adj p t :=
    n3 q p t hq hp ht.1 (fun e => ht.2 (Or.inr e.symm)) pq.symm
  have noQ (t : V) (ht : t ∈ N \ {p, q}) : ¬ G.Adj q t :=
    n3 p q t hp hq ht.1 (fun e => ht.2 (Or.inl e.symm)) pq
  have prs : G.Adj r s :=
    (dominates hi (ns hp).1 (ns hr.1).1 (fun e => hr.2 (Or.inl e.symm)) (noP r hr)
      (ns hs.1).1 (fun e => hs.2 (Or.inl e.symm)) rs).resolve_left (noP s hs)
  have half (a : V) (ha : a ∈ T) :
      (G.Adj a p ∧ G.Adj a q) ∨ (G.Adj a r ∧ G.Adj a s) := by
    have ne {t : V} (ht : t ∈ N) : a ≠ t := fun e => Set.disjoint_left.mp dt (e ▸ ha) ht
    have cover (y : V) (hy : y ∈ N) (z : V) (hz : z ∈ N) (yz : y ≠ z) (no : ¬ G.Adj y z) :
        G.Adj a y ∨ G.Adj a z :=
      (hi _ (ts ha) _ (ns hy).1 _ (ns hz).1 (ne hy) yz (ne hz)).imp_right
        (fun e => e.resolve_left no)
    have h1 := cover p hp r hr.1 (fun e => hr.2 (Or.inl e.symm)) (noP r hr)
    have h2 := cover p hp s hs.1 (fun e => hs.2 (Or.inl e.symm)) (noP s hs)
    have h3 := cover q hq r hr.1 (fun e => hr.2 (Or.inr e.symm)) (noQ r hr)
    have h4' := cover q hq s hs.1 (fun e => hs.2 (Or.inr e.symm)) (noQ s hs)
    tauto
  have separate (a b : V) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) :
      ¬ (G.Adj a p ∧ G.Adj a q ∧ G.Adj b p ∧ G.Adj b q) ∧
      ¬ (G.Adj a r ∧ G.Adj a s ∧ G.Adj b r ∧ G.Adj b s) := by
    constructor
    · rintro ⟨ap, aq, bp, bq⟩
      exact h4 (ts ha) (ts hb) (ns hp).1 (ns hq).1 (tc ha hb ab) ap aq bp bq pq
    · rintro ⟨ar, as', br, bs⟩
      exact h4 (ts ha) (ts hb) (ns hr.1).1 (ns hs.1).1 (tc ha hb ab) ar as' br bs prs
  obtain ⟨a, b, c, ab, ac, bc, et⟩ := Set.ncard_eq_three.mp tn
  have ha : a ∈ T := et.symm ▸ Set.mem_insert _ _
  have hb : b ∈ T := et.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hc : c ∈ T := et.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have a1 := half a ha
  have b1 := half b hb
  have c1 := half c hc
  have ab1 := separate a b ha hb ab
  have ac1 := separate a c ha hc ac
  have bc1 := separate b c hb hc bc
  grind only

-- For the ordered path p,q,r,s the only additional edge can be ps.
-- The three other neighbors of v form a triangle. Each sees at least
-- one end of each nonedge. No edge sees two of the triangle completely.
-- The six orders of the triangle and four rotations exhaust the pattern.
set_option maxHeartbeats 800000 in
lemma schedule {T : Set V} {a b c p q r s : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hit : ∀ t ∈ T, (G.Adj t p ∨ G.Adj t r) ∧ (G.Adj t q ∨ G.Adj t s) ∧
      (G.Adj t p ∨ G.Adj t s ∨ G.Adj p s))
    (gap : ¬ (G.Adj a p ∧ G.Adj b p ∧ G.Adj c p))
    (gap' : ¬ (G.Adj a s ∧ G.Adj b s ∧ G.Adj c s))
    (unique : ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      ¬ (G.Adj t p ∧ G.Adj u p ∧ G.Adj t q ∧ G.Adj u q) ∧
      ¬ (G.Adj t q ∧ G.Adj u q ∧ G.Adj t r ∧ G.Adj u r) ∧
      ¬ (G.Adj t r ∧ G.Adj u r ∧ G.Adj t s ∧ G.Adj u s) ∧
      ¬ (G.Adj p s ∧ G.Adj t p ∧ G.Adj u p ∧ G.Adj t s ∧ G.Adj u s))
    (banned : ∀ t ∈ T, ∀ u ∈ T, ∀ w ∈ T, t ≠ u → t ≠ w → u ≠ w →
      ¬ (G.Adj t p ∧ G.Adj t s ∧ G.Adj u p ∧ G.Adj u q ∧ G.Adj w r ∧ G.Adj w s) ∧
      (G.Adj p s →
        ¬ (G.Adj t q ∧ G.Adj t p ∧ G.Adj u q ∧ G.Adj u r ∧ G.Adj w s ∧ G.Adj w p) ∧
        ¬ (G.Adj t r ∧ G.Adj t q ∧ G.Adj u r ∧ G.Adj u s ∧ G.Adj w p ∧ G.Adj w q) ∧
        ¬ (G.Adj t s ∧ G.Adj t r ∧ G.Adj u s ∧ G.Adj u p ∧ G.Adj w q ∧ G.Adj w r))) : False := by
  have s1 := hit a ha
  have s2 := hit b hb
  have s3 := hit c hc
  have d1 := unique a ha b hb ab
  have d2 := unique a ha c hc ac
  have d3 := unique b hb c hc bc
  have v1 := banned a ha b hb c hc ab ac bc
  have v2 := banned a ha c hc b hb ac ab bc.symm
  have v3 := banned b hb a ha c hc ab.symm bc ac
  have v4 := banned b hb c hc a ha bc ab.symm ac.symm
  have v5 := banned c hc a ha b hb ac.symm bc.symm ab
  have v6 := banned c hc b hb a ha bc.symm ac.symm ab.symm
  clear hit unique banned
  by_cases h : G.Adj p s <;> grind (splits := 32) only

lemma findFour [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    {v : V} (hv : (G.neighborSet v).ncard = 8) (hi : Triple G v) :
    ∃ W ⊆ G.neighborSet v, W.ncard = 4 ∧ G.IsClique W := by
  classical
  by_contra hn
  have h4 := avoidFrom hn
  obtain ⟨x, hx, ht⟩ := threeMissed hv hi h4
  let T := (G.neighborSet v \ G.neighborSet x) \ {x}
  let N := G.neighborSet v ∩ G.neighborSet x
  have ts : T ⊆ G.neighborSet v := fun _ h => h.1.1
  have tc : G.IsClique T := missed hi hx
  have dt : Disjoint T N := Set.disjoint_left.mpr fun _ hu hu' => hu.1.2 hu'.2
  have nn : N.ncard = 4 := by
    have h := Set.ncard_sdiff_singleton_add_one
      (show x ∈ G.neighborSet v \ G.neighborSet x from ⟨hx, fun e => (show G.Adj x x from e).ne rfl⟩)
    have k := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet v) (G.neighborSet x)
    dsimp only [N]
    omega
  obtain ⟨p, hp, q, hq, r, hr, s, hs, pq, qr, rs, pr, ps, qs⟩ :=
    pathOrder hi h4 ts tc ht hx (Set.Subset.refl N) nn dt
  change T.ncard = 3 at ht
  obtain ⟨a, b, c, ab, ac, bc, et⟩ := Set.ncard_eq_three.mp ht
  have ha : a ∈ T := et.symm ▸ Set.mem_insert _ _
  have hb : b ∈ T := et.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hc' : c ∈ T := et.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have gap (u : V) (hu : u ∈ N) : ¬ (G.Adj a u ∧ G.Adj b u ∧ G.Adj c u) := by
    rintro ⟨au, bu, cu⟩
    exact h4 (ts ha) (ts hb) (ts hc') hu.1 (tc ha hb ab) (tc ha hc' ac) au
      (tc hb hc' bc) bu cu
  refine schedule (q := q) (r := r) ha hb hc' ab ac bc ?_ (gap p hp) (gap s hs) ?_ ?_
  · intro t ht'
    have col (w z : V) (hw : w ∈ N) (hz : z ∈ N) (ne : w ≠ z) :
        G.Adj t w ∨ G.Adj t z ∨ G.Adj w z := by
      have nt (y : V) (hy : y ∈ N) : t ≠ y := fun h => Set.disjoint_left.mp dt (h ▸ ht') hy
      exact (hi t (ts ht') _ hw.1 _ hz.1 (nt _ hw) ne (nt _ hz)).imp_right Or.symm
    have npr : ¬ G.Adj p r :=
      fun e => h4 hx hp.1 hq.1 hr.1 hp.2 hq.2 hr.2 pq e qr
    have nqs : ¬ G.Adj q s :=
      fun e => h4 hx hq.1 hr.1 hs.1 hq.2 hr.2 hs.2 qr e rs
    exact ⟨(col _ _ hp hr pr).imp_right (fun e => e.resolve_right npr),
      (col _ _ hq hs qs).imp_right (fun e => e.resolve_right nqs), col _ _ hp hs ps⟩
  · intro t ht' u hu tu
    have no (w z : V) (hw : w ∈ N) (hz : z ∈ N) (wz : G.Adj w z) :
        ¬ (G.Adj t w ∧ G.Adj u w ∧ G.Adj t z ∧ G.Adj u z) := by
      rintro ⟨tw, uw, tz, uz⟩
      exact h4 (ts ht') (ts hu) hw.1 hz.1 (tc ht' hu tu) tw tz uw uz wz
    exact ⟨no _ _ hp hq pq, no _ _ hq hr qr, no _ _ hr hs rs, fun e => no _ _ hp hs e.1 e.2⟩
  intro t ht' u hu w hw tu tw uw
  have ban (i j k l : V) (iN : i ∈ N) (jN : j ∈ N) (kN : k ∈ N) (lN : l ∈ N)
      (ij : G.Adj i j) (jk : G.Adj j k) (kl : G.Adj k l) (ik : i ≠ k) (il : i ≠ l)
      (jl : j ≠ l) :
      ¬ (G.Adj t i ∧ G.Adj t l ∧ G.Adj u i ∧ G.Adj u j ∧ G.Adj w k ∧ G.Adj w l) := by
    rintro ⟨ti, tl, ui, uj, wk, wl⟩
    exact pattern hc hno hv hx (ts ht') (ts hu) (ts hw) iN.1 jN.1 kN.1 lN.1
      ht'.1.2 hu.1.2 hw.1.2 (Ne.symm hu.2) iN.2 jN.2 kN.2 lN.2
      (tc ht' hu tu) (tc ht' hw tw) (tc hu hw uw)
      ij jk kl ik il jl ti ui tl wl uj wk
  exact ⟨ban _ _ _ _ hp hq hr hs pq qr rs pr ps qs, fun e =>
    ⟨ban _ _ _ _ hq hr hs hp qr rs e.symm qs pq.ne.symm pr.symm,
     ban _ _ _ _ hr hs hp hq rs e.symm pq pr.symm qr.ne.symm qs.symm,
     ban _ _ _ _ hs hp hq hr e.symm pq qr qs.symm rs.ne.symm pr⟩⟩

theorem split [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (_hr : Robust G 7) (_hmin : ∀ w : V, 8 ≤ (G.neighborSet w).ncard)
    (hsmall : ∀ S : Set V, S.ncard = 6 → G.IsClique S → False)
    (hlink : ∀ S A B : Set V, S.ncard ≤ 5 → A.ncard = 2 → B.ncard = 2 →
      Disjoint S A → Disjoint S B → Disjoint A B →
      ∃ P Q : Set V, (G.induce P).Connected ∧ (G.induce Q).Connected ∧
        Disjoint P Q ∧ Disjoint S P ∧ Disjoint S Q ∧ (P ∩ A).Nonempty ∧
        (P ∩ B).Nonempty ∧ (Q ∩ A).Nonempty ∧ (Q ∩ B).Nonempty)
    (v : V) (hv : (G.neighborSet v).ncard = 8)
    (hi : ∀ x ∈ G.neighborSet v, ∀ y ∈ G.neighborSet v, ∀ z ∈ G.neighborSet v,
      x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z) :
    ∃ A B : Set V, A.ncard = 4 ∧ B.ncard = 4 ∧ Disjoint A B ∧
      G.IsClique A ∧ G.IsClique B ∧ A ∪ B = G.neighborSet v := by
  obtain ⟨W, ws, wn, wc⟩ := findFour hc hno hv hi
  exact fromFour hc hno hsmall hlink hv hi ws wn wc

end LocalEight

/-- Both halves at v are contained in N(u). We can therefore copy the
colour of u at v in a colouring of the proper minor obtained by deleting v. -/
lemma obstruction [Fintype V] (hc : IsCritical8 G)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) (hr : Robust G 7)
    (hmin : ∀ w, 8 ≤ (G.neighborSet w).ncard)
    {u v : V} (huv : u ≠ v) (hne : ¬ G.Adj u v)
    (fu : LocalEight.Four G u) (fv : LocalEight.Four G v) : False := by
  obtain ⟨A, B, hA, hB, hab, ha, hb, hs⟩ := fu
  obtain ⟨C, D, hC, hD, _, hcl, hdl, he⟩ := fv
  have lhs : C ⊆ G.neighborSet v := Set.subset_union_left.trans he.le
  have rhs : D ⊆ G.neighborSet v := Set.subset_union_right.trans he.le
  apply Branches.no_copy hc huv
  rw [← he]
  exact Set.union_subset
    (Branches.half_subset hno hr hmin ha hb hab hs hA hB huv hne lhs hcl hC)
    (Branches.half_subset hno hr hmin ha hb hab hs hA hB huv hne rhs hdl hD)

end DegreeEight

open DegreeEight

theorem OMA.solution : OMA.R_arxiv_2208_07335_R1.H2 := by
  intro V _ G hc hno hconn hcard hmin hind u v huv hne hu hv
  have hr := Seven.robust hc hmin hconn hcard
  have hsmall := Branches.no_six hno hr hmin
  have hlink := Link.two_paths hr
  have half : ∀ w : V, (G.neighborSet w).ncard = 8 → LocalEight.Four G w :=
    fun w hw => LocalEight.split hc hno hr hmin hsmall hlink w hw (hind w hw)
  exact obstruction hc hno hr hmin huv hne (half u hu) (half v hv)
