import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Decomposition of a subcubic support by removal of minimal nonempty even edge sets. -/

open SimpleGraph
open scoped Classical

namespace NetworkSupport

variable {V : Type} [Fintype V]

private noncomputable abbrev inc (S : Finset (Sym2 V)) (v : V) :=
  (S.filter fun e => v ∈ e).card

private abbrev Balanced (S : Finset (Sym2 V)) := ∀ v : V, Even (inc S v)

private noncomputable abbrev space (S : Finset (Sym2 V)) :=
  S.powerset.filter Balanced

private theorem mem_space {S T : Finset (Sym2 V)} :
    T ∈ space S ↔ T ⊆ S ∧ Balanced T := by simp [space]

omit [Fintype V] in
private theorem inc_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) (v : V) :
    inc A v ≤ inc B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype V] in
private theorem inc_split {A B : Finset (Sym2 V)} (h : A ⊆ B) (v : V) :
    inc (B \ A) v + inc A v = inc B v := by
  classical
  have eq : (B \ A).filter (v ∈ ·) = B.filter (v ∈ ·) \ A.filter (v ∈ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold inc
  rw [show (B \ A).filter (v ∈ ·) = _ from eq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (v ∈ ·) h)

private theorem inc_graph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inc G.edgeFinset v = G.degree v := by
  rw [inc, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

private theorem edges_support {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hs : S ⊆ G.edgeFinset) : (fromEdgeSet (S : Set (Sym2 V))).edgeFinset = S := by
  classical
  ext e
  simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact and_iff_left_of_imp fun he => G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hs he))

private theorem lift_support {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hs : S ⊆ G.edgeFinset) : fromEdgeSet (S : Set (Sym2 V)) ≤ G := by
  apply edgeSet_subset_edgeSet.mp
  intro e he
  exact G.mem_edgeFinset.mp (hs (by rw [← edges_support hs]; exact mem_edgeFinset.mpr he))

omit [Fintype V] in
private theorem trail_inc {G : SimpleGraph V} {u w : V} {p : G.Walk u w} (hp : p.IsTrail) (v : V) :
    Even (inc hp.edgesFinset v) ↔ u ≠ w → v ≠ u ∧ v ≠ w := by
  classical
  convert hp.even_countP_edges_iff v using 2
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl

omit [Fintype V] in
private theorem trail_size {G : SimpleGraph V} {u w : V} {p : G.Walk u w} (hp : p.IsTrail) :
    hp.edgesFinset.card = p.length := by
  exact p.length_edges

private theorem trail_sub {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    {p : G.Walk u w} (hp : p.IsTrail) : hp.edgesFinset ⊆ G.edgeFinset := by
  intro e he
  exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)

private theorem cycle_of_even (K : SimpleGraph V) [DecidableRel K.Adj]
    (nonempty : K.edgeFinset.Nonempty) (even : ∀ v, Even (K.degree v)) :
    ∃ v, ∃ c : K.Walk v v, c.IsCycle := by
  classical
  by_contra! ac
  have acyclic : K.IsAcyclic := fun _ c => ac _ c
  obtain ⟨u,v,uv⟩ := ne_bot_iff_exists_adj.mp (edgeFinset_nonempty.mp nonempty)
  let C := K.connectedComponentMk u
  let U : C.supp := ⟨u,rfl⟩
  let W : C.supp := ⟨v,C.mem_supp_of_adj_mem_supp U.property uv⟩
  let : Nontrivial C.supp := ⟨U,W,fun h => uv.ne (congrArg Subtype.val h)⟩
  have tree : (K.induce C.supp).IsTree := ⟨C.connected_toSimpleGraph, acyclic.induce _⟩
  obtain ⟨z,hz⟩ := tree.exists_vert_degree_one_of_nontrivial
  rw [degree_induce_of_neighborSet_subset (fun t ht => C.mem_supp_of_adj_mem_supp z.property ht)] at hz
  simpa [hz] using even z.val

private theorem path_of_boundary (K : SimpleGraph V) [DecidableRel K.Adj] {x y : V}
    (odd : ∀ v, Odd (K.degree v) ↔ v = x ∨ v = y) : ∃ p : K.Walk x y, p.IsPath := by
  classical
  let C := K.connectedComponentMk x
  let X : C.supp := ⟨x,rfl⟩
  have deg (u : C.supp) : (K.induce C.supp).degree u = K.degree u.val :=
    degree_induce_of_neighborSet_subset fun _ ht => C.mem_supp_of_adj_mem_supp u.property ht
  have start : Odd ((K.induce C.supp).degree X) := (deg X).symm ▸ (odd x).2 (Or.inl rfl)
  obtain ⟨z,hz,ho⟩ := (K.induce C.supp).exists_ne_odd_degree_of_exists_odd_degree X start
  rw [deg] at ho
  rcases (odd _).mp ho with h | h
  · exact (hz (Subtype.ext h)).elim
  · exact (C.reachable_of_mem_supp X.property (h ▸ z.property)).exists_isPath

private theorem components_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hc : C ⊆ G.edgeFinset) (hne : C.Nonempty) (he : Balanced C)
    (min : ∀ T ⊆ C, Balanced T → T.Nonempty → T = C) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = C.card := by
  classical
  let K := fromEdgeSet (C : Set (Sym2 V))
  let : DecidableRel K.Adj := Classical.decRel _
  let : Fintype K.edgeSet := K.fintypeEdgeSet
  have edges : K.edgeFinset = C := by
    convert! edges_support hc using 1
    ext e
    simp only [mem_edgeFinset]
    rfl
  obtain ⟨v,p,hp⟩ := cycle_of_even K (edges.symm ▸ hne) (fun v => by
    rw [← inc_graph, edges]; exact he v)
  let P := hp.isTrail.edgesFinset
  have sub : P ⊆ C := edges ▸ trail_sub hp.isTrail
  have size : P.card = p.length := trail_size hp.isTrail
  have ne : P.Nonempty := Finset.card_pos.mp (by rw [size]; have := hp.three_le_length; omega)
  have eq := min P sub (fun v => (trail_inc hp.isTrail v).2 (by simp)) ne
  have le : K ≤ G := lift_support hc
  exact ⟨v,p.mapLe le,hp.mapLe le,by simpa [← eq] using size.symm⟩

private theorem components_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hs : S ⊆ G.edgeFinset) {x y : V} (hxy : x ≠ y)
    (odd : ∀ v, Odd (inc S v) ↔ v = x ∨ v = y)
    (zero : ∀ T ⊆ S, Balanced T → T = ∅) :
    ∃ p : G.Walk x y, p.IsPath ∧ S.card = p.length := by
  classical
  let K := fromEdgeSet (S : Set (Sym2 V))
  let : DecidableRel K.Adj := Classical.decRel _
  let : Fintype K.edgeSet := K.fintypeEdgeSet
  have edges : K.edgeFinset = S := by
    convert! edges_support hs using 1
    ext e
    simp only [mem_edgeFinset]
    rfl
  obtain ⟨p,hp⟩ := path_of_boundary K (x := x) (y := y) (fun v => by rw [← inc_graph, edges]; exact odd v)
  let P := hp.isTrail.edgesFinset
  have sub : P ⊆ S := edges ▸ trail_sub hp.isTrail
  have rem : Balanced (S \ P) := by
    intro v
    have sum := inc_split sub v
    have par := trail_inc hp.isTrail v
    have bound := odd v
    change Even (inc P v) ↔ _ at par
    rw [show (x ≠ y → v ≠ x ∧ v ≠ y) ↔ ¬ (v = x ∨ v = y) by tauto] at par
    rw [← Nat.not_even_iff_odd, ← sum, Nat.even_add] at bound
    tauto
  have nil := zero _ Finset.sdiff_subset rem
  have eq : P = S := Finset.Subset.antisymm sub (Finset.sdiff_eq_empty_iff_subset.mp nil)
  have le : K ≤ G := lift_support hs
  exact ⟨p.mapLe le,hp.mapLe le,by simpa [← eq] using trail_size hp.isTrail⟩

private theorem count_split {C S : Finset (Sym2 V)} (hcs : C ⊆ S) (bal : Balanced C)
    (small : ∀ v, inc S v ≤ 2) (hne : C.Nonempty)
    (min : ∀ T ⊆ C, Balanced T → T.Nonempty → T = C) :
    (space S).card = 2 * (space (S \ C)).card := by
  classical
  have all : space C = {∅, C} := by
    ext T
    rw [mem_space]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨sub, ev⟩
      exact (T.eq_empty_or_nonempty).imp_right (min T sub ev)
    · rintro (rfl | rfl)
      · exact ⟨Finset.empty_subset _, by simp [Balanced, inc]⟩
      · exact ⟨Finset.Subset.refl _, bal⟩
  have size : (space C).card = 2 := by simp [all, Ne.symm hne.ne_empty]
  rw [← size, ← Finset.card_product]
  apply Finset.card_nbij' (fun T => (T ∩ C, T \ C)) (fun p => p.1 ∪ p.2)
  · intro T ht
    obtain ⟨sub,ev⟩ := mem_space.mp ht
    have left : T ∩ C ⊆ C := Finset.inter_subset_right
    have right : T \ C ⊆ S \ C := fun e he =>
      Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩
    have halves (v : V) : Even (inc (T ∩ C) v) ∧ Even (inc (T \ C) v) := by
      have h := inc_split (show T ∩ C ⊆ T from Finset.inter_subset_left) v
      have eq : T \ (T ∩ C) = T \ C := by ext e; simp
      rw [eq] at h
      have a := inc_mono left v
      have b := inc_mono right v
      have s := inc_split hcs v
      have ce := bal v
      have te := ev v
      have bound := small v
      simp only [Nat.even_iff] at ce te ⊢
      omega
    exact Finset.mem_product.mpr ⟨mem_space.mpr ⟨left, fun v => (halves v).1⟩,
      mem_space.mpr ⟨right, fun v => (halves v).2⟩⟩
  · rintro ⟨A,B⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨sa,ea⟩ := mem_space.mp ha
    obtain ⟨sb,eb⟩ := mem_space.mp hb
    have dj : Disjoint B A := Finset.disjoint_left.mpr (fun e he h => (Finset.mem_sdiff.mp (sb he)).2 (sa h))
    refine mem_space.mpr ⟨Finset.union_subset (sa.trans hcs) (sb.trans Finset.sdiff_subset), ?_⟩
    intro v
    have h := inc_split (show A ⊆ A ∪ B from Finset.subset_union_left) v
    have eq : (A ∪ B) \ A = B := by
      ext e
      have dis : e ∈ B → e ∉ A := fun h => Finset.disjoint_left.mp dj h
      simp; tauto
    rw [eq] at h
    exact h ▸ (eb v).add (ea v)
  · intro T _
    ext e
    simp; tauto
  · rintro ⟨A,B⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have sa := (mem_space.mp ha).1
    have sb := (mem_space.mp hb).1
    apply Prod.ext
    · ext e
      have h₁ := @sa e
      have h₂ : e ∈ B → e ∉ C := fun h => (Finset.mem_sdiff.mp (sb h)).2
      simp; tauto
    · ext e
      have h₁ := @sa e
      have h₂ : e ∈ B → e ∉ C := fun h => (Finset.mem_sdiff.mp (sb h)).2
      simp; tauto

private theorem decompose (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y)
    (b : Bool) (S : Finset (Sym2 V)) (hs : S ⊆ G.edgeFinset) (small : ∀ v, inc S v ≤ 2)
    (bd : ∀ v, Odd (inc S v) ↔ b = true ∧ (v = x ∨ v = y)) :
    ∃ cs : List ℕ,
      (∀ d ∈ cs, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = d) ∧
      (space S).card = 2^cs.length ∧
      (if b then ∃ p : G.Walk x y, p.IsPath ∧ S.card = p.length + cs.sum
       else S.card = cs.sum) := by
  classical
  let F := (space S).filter Finset.Nonempty
  by_cases existsC : F.Nonempty
  · obtain ⟨C,hm,least⟩ := F.exists_min_image Finset.card existsC
    obtain ⟨hm,ne⟩ := Finset.mem_filter.mp hm
    obtain ⟨sub,bal⟩ := mem_space.mp hm
    have min (T) (st : T ⊆ C) (ev : Balanced T) (nt : T.Nonempty) : T = C :=
      Finset.eq_of_subset_of_card_le st (least T (Finset.mem_filter.mpr
        ⟨mem_space.mpr ⟨st.trans sub,ev⟩,nt⟩))
    obtain ⟨v,c,hc,clen⟩ := components_cycle (sub.trans hs) ne bal min
    have bd' (v : V) : Odd (inc (S \ C) v) ↔ b = true ∧ (v = x ∨ v = y) := by
      have h := bd v
      rw [← inc_split sub v, ← Nat.not_even_iff_odd, Nat.even_add] at h
      simpa [bal v, Nat.not_even_iff_odd] using h
    have size := Finset.card_sdiff_add_card_eq_card sub
    have pos := Finset.card_pos.mpr ne
    obtain ⟨cs,cycles,count,len⟩ := decompose G hxy b (S \ C)
      (Finset.sdiff_subset.trans hs) (fun v => (inc_mono Finset.sdiff_subset v).trans (small v)) bd'
    refine ⟨C.card :: cs,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact ⟨v,c,hc,clen⟩
      · exact cycles _ h
    · rw [count_split sub bal small ne min, count, List.length_cons, pow_succ, Nat.mul_comm]
    · cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons] at len ⊢; omega
      | true =>
        obtain ⟨p,hp,pl⟩ := len
        exact ⟨p,hp,by simp only [List.sum_cons]; omega⟩
  · have zero (T) (st : T ⊆ S) (ev : Balanced T) : T = ∅ := by
      by_contra h
      exact existsC ⟨T,Finset.mem_filter.mpr ⟨mem_space.mpr ⟨st,ev⟩,Finset.nonempty_iff_ne_empty.mpr h⟩⟩
    have eq : space S = {∅} := by
      ext T
      rw [mem_space, Finset.mem_singleton]
      refine ⟨fun h => zero _ h.1 h.2,?_⟩
      rintro rfl
      exact ⟨Finset.empty_subset _,by simp [Balanced,inc]⟩
    refine ⟨[],by simp,by simp [eq],?_⟩
    cases b with
    | false =>
      have ev : Balanced S := fun v => Nat.not_odd_iff_even.mp (by simpa using bd v)
      simp [zero S (Finset.Subset.refl _) ev]
    | true =>
      simpa using components_path hs hxy (by simpa using bd) zero
termination_by S.card
decreasing_by omega

end NetworkSupport

open NetworkSupport in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro V G _ _ x y hxy hx hy hdeg b S hs bd
  apply decompose G hxy b S hs _ bd
  intro v
  have h := (inc_mono hs v).trans_eq (inc_graph G v)
  by_cases ex : v = x
  · subst v
    exact h.trans_eq hx
  by_cases ey : v = y
  · subst v
    exact h.trans_eq hy
  have parity := bd v
  simp only [ex, ey, or_self, and_false, iff_false, Nat.odd_iff] at parity
  rw [hdeg v ex ey] at h
  change inc S v % 2 ≠ 1 at parity
  omega
