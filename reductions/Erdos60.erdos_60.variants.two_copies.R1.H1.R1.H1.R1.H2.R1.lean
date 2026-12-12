import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos60.erdos_60.variants.two_copies.R1.H1.R1.H1.R1.H2.R1 of step Erdos60.erdos_60.variants.two_copies.R1.H1.R1.H1.R1.H2
-- Credit: @thehalvo

/-
# Open packings after deleting the edges at one vertex

A set is an open packing if distinct members have disjoint neighborhoods.
Given a missing edge uv with a unique path u,a,b,v of length three,
isolate u and add v to the former neighborhood of u. The resulting set S
has exactly one overlap, at b between a and v. The number of remaining
edges plus the size of S exceeds the extremal number by one.

The first three hypotheses are proved below. Attaching u to an open
packing gives the edge bound in H1. Consequently no packing avoiding u
is as large as S. Minimize the total weight of the set while retaining
the exceptional pair and the size of S. The exchange theorem H2 shows
that every replacement touching the pair loses vertices, and that no
replacement preserving size decreases the weight. The exact count H3
comes from the single repeated neighbor.

H4 is the remaining extremal inequality. We use degree as the weight.
Choosing a counterexample with a smallest possible initial degree bounds
the degrees of all three other vertices of the exceptional path. The
exchange of ua for uv makes a the initial vertex. Reversing the path
gives the same bound at b.
For every packing of size one less, even the graph outside that packing
has a saturation constraint. Every missing pair of exterior vertices
distinct from u must be joined by a path of length three avoiding u.
This follows by attaching u to the packing and applying extremality.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Filter Finset

/-- The cost of attaching an isolated vertex to an open packing. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (u : Fin n),
    (cycleGraph 4).Free D → (∀ z, ¬D.Adj u z) →
    ∀ P : Finset (Fin n), u ∉ P →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w) →
      D.edgeSet.ncard + P.card ≤ extremalNumber n (cycleGraph 4)

lemma no_rectangle {n : ℕ} {F : SimpleGraph (Fin n)} (hf : (cycleGraph 4).Free F)
    {a b c d : Fin n} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : F.Adj a b) (hbc : F.Adj b c) (hcd : F.Adj c d) (hda : F.Adj d a) : False := by
  apply hf
  let f : Fin 4 → Fin n := ![a, b, c, d]
  have hm : ∀ {i j}, (cycleGraph 4).Adj i j → F.Adj (f i) (f j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact hab
      | exact hab.symm
      | exact hbc
      | exact hbc.symm
      | exact hcd
      | exact hcd.symm
      | exact hda
      | exact hda.symm
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hac h).elim
      | exact (hac.symm h).elim
      | exact (hbd h).elim
      | exact (hbd.symm h).elim
      | exact (hab.ne h).elim
      | exact (hab.ne.symm h).elim
      | exact (hbc.ne h).elim
      | exact (hbc.ne.symm h).elim
      | exact (hcd.ne h).elim
      | exact (hcd.ne.symm h).elim
      | exact (hda.ne h).elim
      | exact (hda.ne.symm h).elim
  exact ⟨⟨⟨f, hm⟩, hi⟩⟩

lemma isolate_count {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) :
    (F.deleteIncidenceSet u).edgeSet.ncard + F.degree u = F.edgeSet.ncard := by
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeSet,
    card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (F.degree_le_card_edgeFinset u)]

lemma extend_packing {n : ℕ} (D : SimpleGraph (Fin n)) (u : Fin n)
    (hfree : (cycleGraph 4).Free D) (hi : ∀ z, ¬D.Adj u z)
    (P : Finset (Fin n)) (hu : u ∉ P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w) :
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧
      D.edgeSet.ncard + P.card = F.edgeSet.ncard ∧
      (∀ x y, F.Adj x y ↔ D.Adj x y ∨ (x = u ∧ y ∈ P) ∨ (y = u ∧ x ∈ P)) := by
  classical
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => D.Adj x y ∨ (x = u ∧ y ∈ P) ∨ (y = u ∧ x ∈ P)
      symm := ⟨by
        rintro x y (h | h | h)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨by
        rintro x (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact h.ne rfl
        · exact hu h
        · exact hu h⟩ }
  have hstay {x y : Fin n} (hx : x ≠ u) (hy : y ≠ u) (h : F.Adj x y) : D.Adj x y :=
    h.resolve_right fun h' => h'.elim (fun h1 => hx h1.1) (fun h1 => hy h1.1)
  have hdel : F.deleteIncidenceSet u = D := by
    ext x y
    rw [deleteIncidenceSet_adj]
    exact ⟨fun h => hstay h.2.1 h.2.2 h.1,
      fun h => ⟨Or.inl h, fun eq => hi y (eq ▸ h), fun eq => hi x (eq ▸ h.symm)⟩⟩
  have hneigh : F.neighborFinset u = P := by
    ext x
    rw [mem_neighborFinset]
    exact ⟨fun h => h.elim (hi x · |>.elim) (fun e =>
      e.elim And.right (fun f => (hu f.2).elim)), fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hmem {x : Fin n} (h : F.Adj u x) : x ∈ P :=
    hneigh ▸ (mem_neighborFinset F u x).mpr h
  have hcenter {a b c d : Fin n} (ha : a = u) (hac : a ≠ c) (hbd : b ≠ d)
      (hab : F.Adj a b) (hbc : F.Adj b c) (hcd : F.Adj c d) (hda : F.Adj d a) : False := by
    subst a
    exact hp b (hmem hab) d (hmem hda.symm) hbd c
      (hstay hab.ne.symm hac.symm hbc) (hstay hda.ne hac.symm hcd.symm)
  have hf : (cycleGraph 4).Free F := by
    rintro ⟨f⟩
    have hab : F.Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
    have hbc : F.Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
    have hcd : F.Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
    have hda : F.Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
    have hac : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective e)
    have hbd : f 1 ≠ f 3 := fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective e)
    by_cases h0 : f 0 = u
    · exact hcenter h0 hac hbd hab hbc hcd hda
    by_cases h1 : f 1 = u
    · exact hcenter h1 hbd hac.symm hbc hcd hda hab
    by_cases h2 : f 2 = u
    · exact hcenter h2 hac.symm hbd.symm hcd hda hab hbc
    by_cases h3 : f 3 = u
    · exact hcenter h3 hbd.symm hac hda hab hbc hcd
    exact no_rectangle hfree hac hbd (hstay h0 h1 hab) (hstay h1 h2 hbc)
      (hstay h2 h3 hcd) (hstay h3 h0 hda)
  have hc := isolate_count F u
  rw [hdel, ← card_neighborFinset_eq_degree, hneigh] at hc
  exact ⟨F, hf, hc, fun _ _ => Iff.rfl⟩

theorem packing_bound : H1 := by
  classical
  intro n D u hfree hi P hu hp
  obtain ⟨F, hf, hc, _⟩ := extend_packing D u hfree hi P hu hp
  rw [hc, ← Set.fintypeCard_eq_ncard, card_edgeSet]
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf

/-- Minimize an arbitrary weight subject to one prescribed overlap.
Here U is the incoming packing and B the set removed to make room for U. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (u a v b : Fin n) (S : Finset (Fin n))
    (wt : Fin n → ℕ),
    let clean := fun P : Finset (Fin n) =>
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w
    let almost := fun P : Finset (Fin n) =>
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → D.Adj y w →
        ((x = a ∧ y = v) ∨ (x = v ∧ y = a)) ∧ w = b
    u ∉ S → a ∈ S → v ∈ S → almost S →
    (∀ P, u ∉ P → clean P → P.card < S.card) →
    ∃ T : Finset (Fin n), u ∉ T ∧ a ∈ T ∧ v ∈ T ∧ T.card = S.card ∧ almost T ∧
      ∀ U B : Finset (Fin n), Disjoint U T → u ∉ U → clean U → B ⊆ T →
      (∀ x ∈ T \ B, ∀ y ∈ U, ∀ w, D.Adj x w → ¬D.Adj y w) →
        U.card < B.card ∨ (U.card = B.card ∧ a ∉ B ∧ v ∉ B ∧
          ∑ x ∈ B, wt x ≤ ∑ x ∈ U, wt x)

theorem minimal_exchange : H2 := by
  classical
  intro n D u a v b S wt clean almost hu ha hv hs hmax
  let family := univ.filter fun T : Finset (Fin n) =>
    u ∉ T ∧ a ∈ T ∧ v ∈ T ∧ T.card = S.card ∧ almost T
  have hex : family.Nonempty := ⟨S, mem_filter.mpr ⟨mem_univ _, hu, ha, hv, rfl, hs⟩⟩
  obtain ⟨T, ht, hmin⟩ := exists_min_image family (fun P => ∑ x ∈ P, wt x) hex
  obtain ⟨htu, hta, htv, hcard, hpair⟩ := (mem_filter.mp ht).2
  refine ⟨T, htu, hta, htv, hcard, hpair, ?_⟩
  intro U B hd huu hclean hB hsep
  let R := (T \ B) ∪ U
  have hdis : Disjoint (T \ B) U := hd.symm.mono_left sdiff_subset
  have hrcard : R.card = T.card - B.card + U.card := by
    rw [show R = (T \ B) ∪ U from rfl, card_union_of_disjoint hdis, card_sdiff_of_subset hB]
  have hru : u ∉ R := fun h => (mem_union.mp h).elim
    (fun e => htu (mem_sdiff.mp e).1) huu
  have hrpair : almost R := by
    intro x hx y hy hne w hxw hyw
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hpair x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne w hxw hyw
    · exact (hsep x hx y hy w hxw hyw).elim
    · exact (hsep y hy x hx w hyw hxw).elim
    · exact (hclean x hx y hy hne w hxw hyw).elim
  by_cases hlt : U.card < B.card
  · exact Or.inl hlt
  have hboth : a ∈ R ∧ v ∈ R := by
    by_contra h
    have hcleanR : clean R := by
      intro x hx y hy hne w hxw hyw
      apply h
      rcases (hrpair x hx y hy hne w hxw hyw).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    have := hmax R hru hcleanR
    omega
  have hcleanE : clean (R.erase a) := by
    intro x hx y hy hne w hxw hyw
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    obtain ⟨hya, hy⟩ := mem_erase.mp hy
    exact (hrpair x hx y hy hne w hxw hyw).1.elim (fun p => hxa p.1) (fun p => hya p.2)
  have he := hmax (R.erase a) (fun h => hru (mem_erase.mp h).2) hcleanE
  have heq := card_erase_add_one hboth.1
  have hb := card_le_card hB
  have hre : R.card = S.card := by omega
  have keep {x : Fin n} (hx : x ∈ R) (hxt : x ∈ T) : x ∉ B :=
    (mem_sdiff.mp ((mem_union.mp hx).resolve_right (fun h => disjoint_left.mp hd h hxt))).2
  refine Or.inr ⟨by omega, keep hboth.1 hta, keep hboth.2 htv, ?_⟩
  have hwt := hmin R (mem_filter.mpr ⟨mem_univ _, hru, hboth.1, hboth.2, hre, hrpair⟩)
  change (∑ x ∈ T, wt x) ≤ ∑ x ∈ (T \ B) ∪ U, wt x at hwt
  rw [sum_union hdis, ← sum_sdiff (f := wt) hB] at hwt
  exact Nat.le_of_add_le_add_left hwt

/-- The only repeated neighbor is b, while the vertex u is never covered. -/
def H3 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) [DecidableRel D.Adj] (u a v b : Fin n)
    (T : Finset (Fin n)), (∀ z, ¬D.Adj u z) → a ∈ T → v ∈ T → a ≠ v →
    D.Adj a b → D.Adj v b →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ w, D.Adj x w → D.Adj y w →
      ((x = a ∧ y = v) ∨ (x = v ∧ y = a)) ∧ w = b) →
    (∑ x ∈ T, D.degree x) = (T.biUnion (fun x => D.neighborFinset x)).card + 1 ∧
    (∑ x ∈ T, D.degree x) ≤ n

theorem capacity_bound : H3 := by
  intro n D inst u a v b T hi ha hv hav hab hvb hpair
  let W := (T.erase a).biUnion (fun x => D.neighborFinset x)
  have hdis : (↑(T.erase a) : Set (Fin n)).PairwiseDisjoint (fun x => D.neighborFinset x) := by
    intro x hx y hy hxy
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    obtain ⟨hya, hy⟩ := mem_erase.mp hy
    refine disjoint_left.mpr ?_
    intro z hxz hyz
    exact (hpair x hx y hy hxy z ((mem_neighborFinset _ _ _).mp hxz)
      ((mem_neighborFinset _ _ _).mp hyz)).1.elim (fun p => hxa p.1) (fun p => hya p.2)
  have hw : W.card = ∑ x ∈ T.erase a, D.degree x := by
    simpa only [card_neighborFinset_eq_degree] using card_biUnion hdis
  have hint : D.neighborFinset a ∩ W = {b} := by
    ext z
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨haz, hz⟩
      obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
      obtain ⟨hya, hy⟩ := mem_erase.mp hy
      exact (hpair a ha y hy hya.symm z ((mem_neighborFinset _ _ _).mp haz)
        ((mem_neighborFinset _ _ _).mp hyz)).2
    · rintro rfl
      exact ⟨(mem_neighborFinset _ _ _).mpr hab, mem_biUnion.mpr ⟨v,
        mem_erase.mpr ⟨hav.symm, hv⟩, (mem_neighborFinset _ _ _).mpr hvb⟩⟩
  have hu : T.biUnion (fun x => D.neighborFinset x) = D.neighborFinset a ∪ W := by
    calc
      _ = (insert a (T.erase a)).biUnion (fun x => D.neighborFinset x) := by rw [insert_erase ha]
      _ = _ := biUnion_insert
  have hc := card_union_add_card_inter (D.neighborFinset a) W
  rw [hint, card_singleton, ← hu, card_neighborFinset_eq_degree, hw, add_comm (D.degree a),
    sum_erase_add T (fun x => D.degree x) ha] at hc
  refine ⟨hc.symm, ?_⟩
  have hn : u ∉ T.biUnion (fun x => D.neighborFinset x) := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    exact hi x ((mem_neighborFinset _ _ _).mp hx).symm
  have hle := card_le_univ (insert u (T.biUnion (fun x => D.neighborFinset x)))
  rw [card_insert_of_notMem hn, Fintype.card_fin, hc] at hle
  exact hle

/-- Isolate u. Every overlap in its old neighborhood enlarged by v
records a path from u to v, so any property Q of those paths is inherited. -/
lemma puncture {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hf : (cycleGraph 4).Free F) {u v : Fin n} (huv : u ≠ v) (hm : ¬F.Adj u v)
    (Q : Fin n → Fin n → Prop)
    (hq : ∀ x w, F.Adj u x → F.Adj x w → F.Adj w v → Q x w) :
    let D := F.deleteIncidenceSet u
    let S := insert v (F.neighborFinset u)
    (cycleGraph 4).Free D ∧ (∀ z, ¬D.Adj u z) ∧ u ∉ S ∧ v ∈ S ∧
      D.edgeSet.ncard + S.card = F.edgeSet.ncard + 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w, D.Adj x w → D.Adj y w →
        (y = v ∧ Q x w) ∨ (x = v ∧ Q y w) := by
  intro D S
  have hv : v ∉ F.neighborFinset u := fun h => hm ((mem_neighborFinset _ _ _).mp h)
  refine ⟨fun h => hf (h.mono_right (F.deleteIncidenceSet_le u)),
    fun _ h => (deleteIncidenceSet_adj.mp h).2.1 rfl, ?_, mem_insert_self _ _, ?_, ?_⟩
  · exact fun h => (mem_insert.mp h).elim huv
      (fun hx => ((mem_neighborFinset F u u).mp hx).ne rfl)
  · have hc : S.card = F.degree u + 1 := by
      rw [show S = insert v (F.neighborFinset u) from rfl,
        card_insert_of_notMem hv, card_neighborFinset_eq_degree]
    rw [hc, ← Nat.add_assoc, isolate_count]
  · intro x hx y hy hxy w hxw hyw
    obtain ⟨hxw, _, hwu⟩ := deleteIncidenceSet_adj.mp hxw
    have hyw := (deleteIncidenceSet_adj.mp hyw).1
    rcases mem_insert.mp hx with xv | hxn <;> rcases mem_insert.mp hy with yv | hyn
    · exact (hxy (xv.trans yv.symm)).elim
    · exact Or.inr ⟨xv, hq y w ((mem_neighborFinset _ _ _).mp hyn) hyw (xv ▸ hxw.symm)⟩
    · exact Or.inl ⟨yv, hq x w ((mem_neighborFinset _ _ _).mp hxn) hxw (yv ▸ hyw.symm)⟩
    · exact (no_rectangle hf hxy hwu hxw hyw.symm
        ((mem_neighborFinset _ _ _).mp hyn).symm ((mem_neighborFinset _ _ _).mp hxn)).elim

lemma saturated (hpack : H1) {n : ℕ} {F : SimpleGraph (Fin n)} (hf : (cycleGraph 4).Free F)
    (hc : F.edgeSet.ncard = extremalNumber n (cycleGraph 4)) {x y : Fin n}
    (hxy : x ≠ y) (hm : ¬F.Adj x y) :
    ∃ z w, F.Adj x z ∧ F.Adj z w ∧ F.Adj w y := by
  classical
  by_contra h
  obtain ⟨hd, hi, hu, _, he, hs⟩ := puncture hf hxy hm (fun _ _ => False)
    (fun z w hxz hzw hwy => h ⟨z, w, hxz, hzw, hwy⟩)
  have hb := hpack n _ _ hd hi _ hu (fun i hi' j hj hij w hiw hjw =>
    (hs i hi' j hj hij w hiw hjw).elim And.right And.right)
  omega

lemma outside_saturated (hpack : H1) {n : ℕ} {D : SimpleGraph (Fin n)} {u : Fin n}
    (hd : (cycleGraph 4).Free D) (hi : ∀ z, ¬D.Adj u z)
    (P : Finset (Fin n)) (hu : u ∉ P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w)
    (hc : D.edgeSet.ncard + P.card = extremalNumber n (cycleGraph 4))
    (x y : Fin n) (hxu : x ≠ u) (hyu : y ≠ u) (hx : x ∉ P) (hy : y ∉ P)
    (hxy : x ≠ y) (hm : ¬D.Adj x y) :
    ∃ z w, D.Adj x z ∧ D.Adj z w ∧ D.Adj w y := by
  obtain ⟨F, hf, hcard, hadj⟩ := extend_packing D u hd hi P hu hp
  have stay {s t : Fin n} (hs : s ≠ u) (ht : t ≠ u) (h : F.Adj s t) : D.Adj s t :=
    ((hadj s t).mp h).resolve_right fun e =>
      e.elim (fun p => hs p.1) (fun p => ht p.1)
  have avoid {s t : Fin n} (hs : s ∉ P) (h : F.Adj s t) : t ≠ u := by
    rintro rfl
    rcases (hadj _ _).mp h.symm with e | e | e
    · exact hi s e
    · exact hs e.2
    · exact hu e.2
  obtain ⟨z, w, hxz, hzw, hwy⟩ := saturated hpack hf (hcard.symm.trans hc) hxy
    (fun h => hm (stay hxu hyu h))
  have hz := avoid hx hxz
  have hw := avoid hy hwy.symm
  exact ⟨z, w, stay hxu hz hxz, stay hz hw hzw, stay hw hyu hwy⟩


lemma isolate_neighbors {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x u : Fin n} (h : x ≠ u) :
    (F.deleteIncidenceSet u).neighborFinset x = (F.neighborFinset x).erase u := by
  ext y
  rw [mem_neighborFinset, deleteIncidenceSet_adj, mem_erase, mem_neighborFinset]
  exact ⟨fun p => ⟨p.2.2, p.1⟩, fun p => ⟨p.2, h, p.1⟩⟩

/-- Exchange the edge ua for uv. The new missing pair a,u again has
a unique path, now a,b,v,u. This controls the degree of the first
interior vertex by the minimum degree of any offending endpoint. -/
lemma swap_bound {n k : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (least : ∀ (G : SimpleGraph (Fin n)) (x y s t : Fin n), (cycleGraph 4).Free G →
      G.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
      x ≠ y → ¬G.Adj x y → G.Adj x s → G.Adj s t → G.Adj t y →
      (∀ i j, G.Adj x i → G.Adj i j → G.Adj j y → i = s ∧ j = t) →
      k ≤ (G.neighborSet x).ncard)
    (hf : (cycleGraph 4).Free F) (he : F.edgeSet.ncard = extremalNumber n (cycleGraph 4))
    {u v a b : Fin n} (huv : u ≠ v) (hm : ¬F.Adj u v)
    (hua : F.Adj u a) (hab : F.Adj a b) (hbv : F.Adj b v)
    (hq : ∀ i j, F.Adj u i → F.Adj i j → F.Adj j v → i = a ∧ j = b) :
    k ≤ (F.deleteIncidenceSet u).degree a := by
  let D := F.deleteIncidenceSet u
  let S := insert v (F.neighborFinset u)
  let P := S.erase a
  have ha : a ∈ S := mem_insert_of_mem ((mem_neighborFinset F u a).mpr hua)
  have hav : a ≠ v := fun e => hm (e ▸ hua)
  have hbu : b ≠ u := fun e => hm (e ▸ hbv)
  obtain ⟨hd, hi, hu, hv, hs, hsing⟩ := puncture hf huv hm (fun i j => i = a ∧ j = b) hq
  have hp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w := by
    intro x hx y hy hxy w hxw hyw
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    obtain ⟨hya, hy⟩ := mem_erase.mp hy
    exact (hsing x hx y hy hxy w hxw hyw).elim (fun e => hxa e.2.1) (fun e => hya e.2.1)
  have hpu : u ∉ P := fun h => hu (mem_erase.mp h).2
  obtain ⟨G, hg, hc, hadj⟩ := extend_packing D u hd hi P hpu hp
  have hge : G.edgeSet.ncard = extremalNumber n (cycleGraph 4) := by
    have hpc : P.card + 1 = S.card := card_erase_add_one ha
    change D.edgeSet.ncard + S.card = F.edgeSet.ncard + 1 at hs
    omega
  have hkeep (z : Fin n) : G.Adj a z ↔ D.Adj a z := by
    rw [hadj]
    exact ⟨fun h => h.resolve_right (fun e => e.elim (fun p => hua.ne.symm p.1)
      (fun p => (mem_erase.mp p.2).1 rfl)), Or.inl⟩
  have hmiss : ¬G.Adj a u := fun h => hi a ((hkeep _).mp h).symm
  have hga : G.Adj a b := (hkeep b).mpr (deleteIncidenceSet_adj.mpr ⟨hab, hua.ne.symm, hbu⟩)
  have hgb : G.Adj b v := (hadj _ _).mpr
    (Or.inl (deleteIncidenceSet_adj.mpr ⟨hbv, hbu, huv.symm⟩))
  have hgv : G.Adj v u := (hadj _ _).mpr (Or.inr (Or.inr ⟨rfl, mem_erase.mpr ⟨hav.symm, hv⟩⟩))
  have hnew : ∀ i j, G.Adj a i → G.Adj i j → G.Adj j u → i = b ∧ j = v := by
    intro i j hai hij hju
    have hai' := (hkeep _).mp hai
    have hiu := (deleteIncidenceSet_adj.mp hai').2.2
    have hj : j ∈ P := ((hadj _ _).mp hju.symm).elim (fun h => (hi _ h).elim)
      (fun e => e.elim And.right (fun p => (hpu p.2).elim))
    have hij' := ((hadj _ _).mp hij).resolve_right
      (fun e => e.elim (fun p => hiu p.1) (fun p => hju.ne p.1))
    obtain ⟨hja, hj⟩ := mem_erase.mp hj
    exact (hsing a ha j hj hja.symm i hai' hij'.symm).elim
      (fun e => ⟨e.2.2, e.1⟩) (fun e => (hav e.1).elim)
  have hset : G.neighborSet a = D.neighborSet a := by
    ext z
    exact hkeep z
  have hmin := least G a u b v hg hge hua.ne.symm hmiss hga hgb hgv hnew
  rw [hset, ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree] at hmin
  exact hmin

/-- The residual inequality for graphs satisfying the exchange and saturation constraints. -/
def H4 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) [DecidableRel D.Adj] (u a v b : Fin n)
    (T : Finset (Fin n)),
    let clean := fun P : Finset (Fin n) =>
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w
    (cycleGraph 4).Free D → (∀ z, ¬D.Adj u z) → u ∉ T → a ∈ T → v ∈ T → a ≠ v →
    D.Adj a b → D.Adj v b →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ w, D.Adj x w → D.Adj y w →
      ((x = a ∧ y = v) ∨ (x = v ∧ y = a)) ∧ w = b) →
    (∑ x ∈ T, D.degree x) = (T.biUnion (fun x => D.neighborFinset x)).card + 1 →
    (∑ x ∈ T, D.degree x) ≤ n →
    T.card ≤ D.degree a + 1 → T.card ≤ D.degree v + 1 → T.card ≤ D.degree b + 1 →
    (∀ U B : Finset (Fin n), Disjoint U T → u ∉ U → clean U → B ⊆ T →
      (∀ x ∈ T \ B, ∀ y ∈ U, ∀ w, D.Adj x w → ¬D.Adj y w) →
        U.card < B.card ∨ (U.card = B.card ∧ a ∉ B ∧ v ∉ B ∧
          ∑ x ∈ B, D.degree x ≤ ∑ x ∈ U, D.degree x)) →
    (∀ P : Finset (Fin n), u ∉ P → clean P → P.card + 1 = T.card →
      ∀ x y, x ≠ u → y ≠ u → x ∉ P → y ∉ P → x ≠ y → ¬D.Adj x y →
        ∃ z w, D.Adj x z ∧ D.Adj z w ∧ D.Adj w y) →
    D.edgeSet.ncard + T.card ≤ extremalNumber n (cycleGraph 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1.H2 := by
  intro hpack hex hcap hbound
  filter_upwards [hbound] with n hn
  intro G inst hg hgc x y hxy hmissing hsingle
  classical
  let bad := fun k : ℕ =>
    ∃ (G : SimpleGraph (Fin n)) (x y s t : Fin n),
      (cycleGraph 4).Free G ∧ G.edgeSet.ncard = extremalNumber n (cycleGraph 4) ∧
      x ≠ y ∧ ¬G.Adj x y ∧ G.Adj x s ∧ G.Adj s t ∧ G.Adj t y ∧
      (∀ i j, G.Adj x i → G.Adj i j → G.Adj j y → i = s ∧ j = t) ∧
      (G.neighborSet x).ncard = k
  have hexists : ∃ k, bad k := by
    obtain ⟨⟨s, t⟩, hst⟩ := Set.ncard_eq_one.mp hsingle
    have hpath : G.Adj x s ∧ G.Adj s t ∧ G.Adj t y :=
      (Set.ext_iff.mp hst (s, t)).mpr (Set.mem_singleton _)
    refine ⟨_, G, x, y, s, t, hg, hgc, hxy, hmissing, hpath.1, hpath.2.1, hpath.2.2, ?_, rfl⟩
    intro i j hxi hij hjy
    exact Prod.mk.inj (Set.mem_singleton_iff.mp
      ((Set.ext_iff.mp hst (i, j)).mp ⟨hxi, hij, hjy⟩))
  let k := Nat.find hexists
  have least : ∀ (G : SimpleGraph (Fin n)) (x y s t : Fin n), (cycleGraph 4).Free G →
      G.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
      x ≠ y → ¬G.Adj x y → G.Adj x s → G.Adj s t → G.Adj t y →
      (∀ i j, G.Adj x i → G.Adj i j → G.Adj j y → i = s ∧ j = t) →
      k ≤ (G.neighborSet x).ncard := by
    intro F u v a b hf he huv hm hua hab hbv hq
    exact Nat.find_min' hexists ⟨F, u, v, a, b, hf, he, huv, hm, hua, hab, hbv, hq, rfl⟩
  obtain ⟨F, u, v, a, b, hf, he, huv, hm, hua, hab, hbv, hq, hsize⟩ := Nat.find_spec hexists
  have hav : a ≠ v := fun e => hm (e ▸ hua)
  have hbu : b ≠ u := fun e => hm (e ▸ hbv)
  let D := F.deleteIncidenceSet u
  let S := insert v (F.neighborFinset u)
  have ha : a ∈ S := mem_insert_of_mem ((mem_neighborFinset F u a).mpr hua)
  have had : D.Adj a b := deleteIncidenceSet_adj.mpr ⟨hab, hua.ne.symm, hbu⟩
  have hvd : D.Adj v b := deleteIncidenceSet_adj.mpr ⟨hbv.symm, huv.symm, hbu⟩
  have hrev : ∀ i j, F.Adj v i → F.Adj i j → F.Adj j u → i = b ∧ j = a :=
    fun i j hvi hij hju => (hq j i hju.symm hij.symm hvi.symm).symm
  have hnm : ¬F.Adj v u := fun h => hm h.symm
  have hdegA : k ≤ D.degree a := swap_bound least hf he huv hm hua hab hbv hq
  have hdegB : k ≤ D.degree b := by
    have h := swap_bound least hf he huv.symm hnm hbv.symm hab.symm hua.symm hrev
    rw [← card_neighborFinset_eq_degree, isolate_neighbors F hbv.ne,
      card_erase_of_mem ((mem_neighborFinset F b v).mpr hbv)] at h
    change k ≤ (F.deleteIncidenceSet u).degree b
    rw [← card_neighborFinset_eq_degree, isolate_neighbors F hbu]
    exact h.trans pred_card_le_card_erase
  have hdegV : k ≤ D.degree v := by
    have h := least F v u b a hf he huv.symm hnm hbv.symm hab.symm hua.symm hrev
    change k ≤ (F.deleteIncidenceSet u).degree v
    rw [← card_neighborFinset_eq_degree, isolate_neighbors F huv.symm,
      erase_eq_of_notMem (fun h => hnm ((mem_neighborFinset _ _ _).mp h))]
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree] at h
    exact h.trans_eq (card_neighborFinset_eq_degree F v).symm
  have hsc : S.card = k + 1 := by
    change (insert v (F.neighborFinset u)).card = k + 1
    rw [card_insert_of_notMem (fun h => hm ((mem_neighborFinset _ _ _).mp h)),
      card_neighborFinset_eq_degree]
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree] at hsize
    exact congrArg (· + 1) hsize
  obtain ⟨hd, hi, hu, hv, hs, hsing⟩ := puncture hf huv hm (fun x w => x = a ∧ w = b) hq
  change D.edgeSet.ncard + S.card = F.edgeSet.ncard + 1 at hs
  have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w, D.Adj x w → D.Adj y w →
      ((x = a ∧ y = v) ∨ (x = v ∧ y = a)) ∧ w = b := by
    intro x hx y hy hne w hxw hyw
    rcases hsing x hx y hy hne w hxw hyw with ⟨yv, xa, wb⟩ | ⟨xv, ya, wb⟩
    · exact ⟨Or.inl ⟨xa, yv⟩, wb⟩
    · exact ⟨Or.inr ⟨xv, ya⟩, wb⟩
  have hmax : ∀ P : Finset (Fin n), u ∉ P →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w, D.Adj x w → ¬D.Adj y w) → P.card < S.card := by
    intro P hpu hp
    have hb := hpack n D u hd hi P hpu hp
    omega
  obtain ⟨T, htu, hta, htv, htc, htp, ht⟩ :=
    hex n D u a v b S (fun x => D.degree x) hu ha hv hpair hmax
  obtain ⟨heq, hle⟩ := hcap n D u a v b T hi hta htv hav had hvd htp
  have halt := hn D u a v b T hd hi htu hta htv hav had hvd htp heq hle
    (by omega) (by omega) (by omega) ht
  have hc : D.edgeSet.ncard + T.card ≤ extremalNumber n (cycleGraph 4) := by
    apply halt
    intro P hpu hp hpc
    exact outside_saturated hpack (D := D) hd hi P hpu hp (by omega)
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1_H2_R1
