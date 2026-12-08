import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Upper bound for the edge book E(s) consisting of s copies of K_{3,3} glued along one edge:
ex(n, E(s)) <= (1 + o(1)) * (1/2) * n^(5/3).

Proof outline:
1. Pass to an induced subgraph G' maximizing 2*e(G[S]) - 2*delta*|S|, ensuring every vertex
   has degree >= delta while losing at most delta*n edges.
2. For each ordered adjacent pair (u, v) in G', take a maximal collection of pairwise
   vertex-disjoint K_{2,2} copies between N(v)\{u} and N(u)\{v}. Since G' is E(s)-free,
   the collection has size <= s - 1, leaving at most 4*(s - 1) removed vertices, after which
   the remaining bipartite graph has no C_4. Counting common neighbors gives
   w(u, v) <= d(u) * sqrt(d(v)) + 4*s*(d(u) + d(v)).
3. For each vertex u, the sum of w(u, v) over v in N(u) equals the sum of c(u, a)*(c(u, a) - 1)
   over a != u. Weighting by 1 / d(u), summing over u, and applying Cauchy-Schwarz yields
   (Q - M)^2 / (n * M) <= sqrt(M) * sqrt(Q) + 4*s*M + (4*s + 1)/delta * Q,
   where M = sum d(v) and Q = sum d(v)^2 >= M^2 / n.
4. Setting delta = eta * n^(2/3) with small eta > 0 forces M <= (1 + eps/2) * n^(5/3)
   for all sufficiently large n, giving e(G) <= (1 + eps) * (1/2) * n^(5/3).
-/

open SimpleGraph Filter Finset

namespace E713EdgeBook

private abbrev edgeBook (s : ℕ) : SimpleGraph (Bool ⊕ (Fin s × Bool × Fin 2)) :=
  SimpleGraph.fromRel (fun (u v : Bool ⊕ (Fin s × Bool × Fin 2)) =>
    (u = Sum.inl false ∧ v = Sum.inl true) ∨
    (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
    (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
    (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k)))

/- ### Part 1: Minimum-degree induced subgraph -/

private lemma orderedEdges_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S) :
    ((S.erase v ×ˢ S.erase v).filter (fun p => G.Adj p.1 p.2)).card +
      2 * (S.filter (fun u => G.Adj v u)).card =
    ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
  let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let E0 := (S.erase v ×ˢ S.erase v).filter (fun p => G.Adj p.1 p.2)
  let E1 := E.filter (fun p => p.1 = v)
  let E2 := E.filter (fun p => p.2 = v)
  have hdisj01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [E0, E1, E, mem_filter, mem_product, mem_erase] at hp0 hp1
    exact hp0.1.1.1 hp1.2
  have hdisj02 : Disjoint E0 E2 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp2
    simp only [E0, E2, E, mem_filter, mem_product, mem_erase] at hp0 hp2
    exact hp0.1.2.1 hp2.2
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [E1, E2, E, mem_filter] at hp1 hp2
    have hadj : G.Adj v v := by
      have h := hp1.1.2
      rw [hp1.2, hp2.2] at h
      exact h
    exact G.loopless.irrefl v hadj
  have hunion : E = E0 ∪ (E1 ∪ E2) := by
    ext p
    simp only [E, E0, E1, E2, mem_union, mem_filter, mem_product, mem_erase]
    constructor
    · intro hp
      by_cases h1 : p.1 = v
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : p.2 = v
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
        · exact Or.inl ⟨⟨⟨h1, hp.1.1⟩, ⟨h2, hp.1.2⟩⟩, hp.2⟩
    · intro hp
      rcases hp with h0 | h1 | h2
      · exact ⟨⟨h0.1.1.2, h0.1.2.2⟩, h0.2⟩
      · exact h1.1
      · exact h2.1
  have hcard1 : E1.card = (S.filter (fun u => G.Adj v u)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [E1, E, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
    · intro p1 hp1 p2 hp2 h
      simp only [E1, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) h
    · intro u hu
      simp only [mem_filter] at hu
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E1, E, mem_filter, mem_product]
      exact ⟨⟨⟨hv, hu.1⟩, hu.2⟩, trivial⟩
  have hcard2 : E2.card = (S.filter (fun u => G.Adj v u)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [E2, E, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1.1.1, (hp.2 ▸ hp.1.2).symm⟩
    · intro p1 hp1 p2 hp2 h
      simp only [E2, mem_filter] at hp1 hp2
      exact Prod.ext h (hp1.2.trans hp2.2.symm)
    · intro u hu
      simp only [mem_filter] at hu
      refine ⟨(u, v), ?_, rfl⟩
      simp only [E2, E, mem_filter, mem_product]
      exact ⟨⟨⟨hu.1, hv⟩, hu.2.symm⟩, trivial⟩
  have hcard : E.card = E0.card + (E1.card + E2.card) := by
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
      Finset.card_union_of_disjoint hdisj12]
  rw [hcard1, hcard2] at hcard
  dsimp only [E, E0] at hcard
  omega

private lemma induce_degree_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (fun u => G.Adj v.1 u)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, mem_filter] at hu ⊢
    exact ⟨u.2, hu⟩
  · intro u1 _ u2 _ h
    exact Subtype.ext h
  · intro u hu
    simp only [mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
    exact hu.2

private lemma orderedEdges_eq_sum_deg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ v : S, (G.induce (S : Set V)).degree v := by
  calc ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card
      = ∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ v : S, (S.filter (fun u => G.Adj v.1 u)).card := by
        rw [Finset.sum_coe_sort S (fun v => (S.filter (fun u => G.Adj v u)).card)]
    _ = ∑ v : S, (G.induce (S : Set V)).degree v := by
        refine Finset.sum_congr rfl fun v _ => (induce_degree_eq G S v).symm

private lemma exists_min_deg_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ S : Finset V,
      (2 * (G.edgeFinset.card : ℝ) - 2 * δ * (Fintype.card V : ℝ) ≤
        ∑ v : S, ((G.induce (S : Set V)).degree v : ℝ)) ∧
      (∀ v : S, δ ≤ ((G.induce (S : Set V)).degree v : ℝ)) := by
  let f : Finset V → ℝ := fun S =>
    (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card : ℝ) - 2 * δ * (S.card : ℝ)
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨Finset.univ, Finset.mem_univ _⟩
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨S, ?_, ?_⟩
  · have h1 : f Finset.univ ≤ f S := hmax Finset.univ (Finset.mem_univ _)
    have h2 : (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun p => G.Adj p.1 p.2)).card = 2 * G.edgeFinset.card := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [← hsum]
      calc (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
            (fun p => G.Adj p.1 p.2)).card
          = ∑ v : V, ((Finset.univ : Finset V).filter (fun u => G.Adj v u)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ v : V, G.degree v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1
            ext u
            simp [SimpleGraph.mem_neighborFinset]
    have h3 : (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card : ℝ) =
        ∑ v : S, ((G.induce (S : Set V)).degree v : ℝ) := by
      rw [orderedEdges_eq_sum_deg G S]
      push_cast
      rfl
    have h4 : 0 ≤ 2 * δ * (S.card : ℝ) := by positivity
    simp only [f, Finset.card_univ] at h1
    rw [h2] at h1
    push_cast at h1
    linarith
  · intro v
    have h1 : f (S.erase v.1) ≤ f S := hmax (S.erase v.1) (Finset.mem_univ _)
    have h2 := orderedEdges_erase G S v.1 v.2
    have h3 : (S.erase v.1).card + 1 = S.card := Finset.card_erase_add_one v.2
    have h2r : (((S.erase v.1 ×ˢ S.erase v.1).filter (fun p => G.Adj p.1 p.2)).card : ℝ) +
        2 * ((S.filter (fun u => G.Adj v.1 u)).card : ℝ) =
        (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card : ℝ) := by exact_mod_cast h2
    have h3r : ((S.erase v.1).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast h3
    have hdeg : ((G.induce (S : Set V)).degree v : ℝ) =
        ((S.filter (fun u => G.Adj v.1 u)).card : ℝ) := by
      exact_mod_cast induce_degree_eq G S v
    have h4 : 2 * δ * ((S.erase v.1).card : ℝ) + 2 * δ = 2 * δ * (S.card : ℝ) := by
      rw [← h3r]; ring
    simp only [f] at h1
    linarith

private lemma free_induce {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : H.Free G) (S : Set V) : H.Free (G.induce S) := by
  rintro ⟨f⟩
  exact hfree ⟨(SimpleGraph.Embedding.induce S).toCopy.comp f⟩

/- ### Part 2: Maximal K_{2,2} packing and walk-of-length-3 bound -/

private def isK22 {V : Type*} (G : SimpleGraph V) (A B : Finset V)
    (q : V × V × V × V) : Prop :=
  q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B ∧
  q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
  G.Adj q.1 q.2.2.1 ∧ G.Adj q.1 q.2.2.2 ∧
  G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2

private def qVerts {V : Type*} [DecidableEq V] (q : V × V × V × V) : Finset V :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private lemma qVerts_card_le {V : Type*} [DecidableEq V] (q : V × V × V × V) :
    (qVerts q).card ≤ 4 := by
  unfold qVerts
  calc ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset V).card
      ≤ ({q.2.1, q.2.2.1, q.2.2.2} : Finset V).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({q.2.2.1, q.2.2.2} : Finset V).card + 1 + 1 := by
        have := Finset.card_insert_le q.2.1 ({q.2.2.1, q.2.2.2} : Finset V); omega
    _ ≤ ({q.2.2.2} : Finset V).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le q.2.2.1 ({q.2.2.2} : Finset V); omega
    _ = 4 := by simp

private def validPack {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (k : ℕ) (P : Fin k → V × V × V × V) : Prop :=
  (∀ i, isK22 G A B (P i)) ∧
  (∀ i j, i ≠ j → Disjoint (qVerts (P i)) (qVerts (P j)))

private lemma pack_lt_s {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : ℕ} (hfree : (edgeBook s).Free G) {u v : V} (huv : G.Adj u v)
    {k : ℕ} (P : Fin k → V × V × V × V)
    (hP : validPack G ((G.neighborFinset v).erase u) ((G.neighborFinset u).erase v) k P) :
    k < s := by
  by_contra hge
  have hsk : s ≤ k := Nat.le_of_not_lt hge
  let Q : Fin s → V × V × V × V := fun i => P ⟨i.1, Nat.lt_of_lt_of_le i.2 hsk⟩
  have hQ1 : ∀ i, isK22 G ((G.neighborFinset v).erase u) ((G.neighborFinset u).erase v) (Q i) :=
    fun i => hP.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hsk⟩
  have hQ2 : ∀ i j, i ≠ j → Disjoint (qVerts (Q i)) (qVerts (Q j)) := by
    intro i j hij
    exact hP.2 _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  let f : Bool ⊕ (Fin s × Bool × Fin 2) → V := fun x =>
    match x with
    | Sum.inl false => u
    | Sum.inl true => v
    | Sum.inr (i, false, 0) => (Q i).1
    | Sum.inr (i, false, 1) => (Q i).2.1
    | Sum.inr (i, true, 0) => (Q i).2.2.1
    | Sum.inr (i, true, 1) => (Q i).2.2.2
  have hf_mem : ∀ i b j, f (Sum.inr (i, b, j)) ∈ qVerts (Q i) := by
    intro i b j
    cases b <;> fin_cases j <;> simp [f, qVerts]
  have hf_ne_u : ∀ i b j, f (Sum.inr (i, b, j)) ≠ u := by
    intro i b j
    have hq := hQ1 i
    cases b <;> fin_cases j
    · exact (Finset.mem_erase.mp hq.1).1
    · exact (Finset.mem_erase.mp hq.2.1).1
    · exact fun h => G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_erase.mp hq.2.2.1).2)
    · exact fun h => G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_erase.mp hq.2.2.2.1).2)
  have hf_ne_v : ∀ i b j, f (Sum.inr (i, b, j)) ≠ v := by
    intro i b j
    have hq := hQ1 i
    cases b <;> fin_cases j
    · exact fun h => G.loopless.irrefl v (h ▸ (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_erase.mp hq.1).2)
    · exact fun h => G.loopless.irrefl v (h ▸ (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_erase.mp hq.2.1).2)
    · exact (Finset.mem_erase.mp hq.2.2.1).1
    · exact (Finset.mem_erase.mp hq.2.2.2.1).1
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl bx =>
      cases y with
      | inl by_ =>
        cases bx <;> cases by_
        · rfl
        · exact False.elim (G.ne_of_adj huv hxy)
        · exact False.elim (G.ne_of_adj huv hxy.symm)
        · rfl
      | inr py =>
        rcases py with ⟨iy, by_, jy⟩
        cases bx
        · exact False.elim (hf_ne_u iy by_ jy hxy.symm)
        · exact False.elim (hf_ne_v iy by_ jy hxy.symm)
    | inr px =>
      rcases px with ⟨ix, bx, jx⟩
      cases y with
      | inl by_ =>
        cases by_
        · exact False.elim (hf_ne_u ix bx jx hxy)
        · exact False.elim (hf_ne_v ix bx jx hxy)
      | inr py =>
        rcases py with ⟨iy, by_, jy⟩
        by_cases hij : ix = iy
        · subst hij
          have hq := hQ1 ix
          cases bx <;> cases by_ <;> fin_cases jx <;> fin_cases jy <;> simp only [f] at hxy
          · rfl
          · exact False.elim (hq.2.2.2.2.1 hxy)
          · exact False.elim (hq.2.2.2.2.1 hxy.symm)
          · rfl
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.1 hxy)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.1 hxy)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.2.1 hxy)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.2.2 hxy)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.1 hxy.symm)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.2.1 hxy.symm)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.1 hxy.symm)
          · exact False.elim (G.ne_of_adj hq.2.2.2.2.2.2.2.2.2 hxy.symm)
          · rfl
          · exact False.elim (hq.2.2.2.2.2.1 hxy)
          · exact False.elim (hq.2.2.2.2.2.1 hxy.symm)
          · rfl
        · exfalso
          exact Finset.disjoint_left.mp (hQ2 ix iy hij) (hf_mem ix bx jx) (hxy ▸ hf_mem iy by_ jy)
  have hrel : ∀ x y,
      ((x = Sum.inl false ∧ y = Sum.inl true) ∨
       (∃ i j, x = Sum.inl false ∧ y = Sum.inr (i, true, j)) ∨
       (∃ i j, x = Sum.inl true ∧ y = Sum.inr (i, false, j)) ∨
       (∃ i j l, x = Sum.inr (i, false, j) ∧ y = Sum.inr (i, true, l))) →
      G.Adj (f x) (f y) := by
    intro x y hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, l, rfl, rfl⟩
    · exact huv
    · have hq := hQ1 i
      fin_cases j
      · exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_erase.mp hq.2.2.1).2
      · exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_erase.mp hq.2.2.2.1).2
    · have hq := hQ1 i
      fin_cases j
      · exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_erase.mp hq.1).2
      · exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_erase.mp hq.2.1).2
    · have hq := hQ1 i
      fin_cases j <;> fin_cases l
      · exact hq.2.2.2.2.2.2.1
      · exact hq.2.2.2.2.2.2.2.1
      · exact hq.2.2.2.2.2.2.2.2.1
      · exact hq.2.2.2.2.2.2.2.2.2
  have hmap : ∀ {x y}, (edgeBook s).Adj x y → G.Adj (f x) (f y) := by
    intro x y hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with hr | hr
    · exact hrel x y hr
    · exact (hrel y x hr).symm
  exact hfree ⟨⟨⟨f, hmap⟩, hinj⟩⟩

private lemma exists_blocker {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : ℕ} (hfree : (edgeBook s).Free G) {u v : V} (huv : G.Adj u v) :
    ∃ S : Finset V, S.card ≤ 4 * s ∧
      ∀ q, ¬ isK22 G (((G.neighborFinset v).erase u) \ S)
                     (((G.neighborFinset u).erase v) \ S) q := by
  let A := (G.neighborFinset v).erase u
  let B := (G.neighborFinset u).erase v
  suffices h : ∀ r k (P : Fin k → V × V × V × V),
      validPack G A B k P → s - k ≤ r →
      ∃ S : Finset V, S.card ≤ 4 * s ∧ ∀ q, ¬ isK22 G (A \ S) (B \ S) q by
    exact h s 0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩ (by omega)
  intro r
  induction r with
  | zero =>
    intro k P hP hle
    have hk := pack_lt_s G hfree huv P hP
    omega
  | succ r ih =>
    intro k P hP hle
    let S : Finset V := Finset.univ.biUnion (fun i => qVerts (P i))
    by_cases hex : ∃ q, isK22 G (A \ S) (B \ S) q
    · obtain ⟨q, hq⟩ := hex
      have hqAB : isK22 G A B q :=
        ⟨(Finset.mem_sdiff.mp hq.1).1, (Finset.mem_sdiff.mp hq.2.1).1,
         (Finset.mem_sdiff.mp hq.2.2.1).1, (Finset.mem_sdiff.mp hq.2.2.2.1).1,
         hq.2.2.2.2⟩
      have hqdisj : ∀ i, Disjoint (qVerts (P i)) (qVerts q) := by
        intro i
        rw [Finset.disjoint_right]
        intro x hx hxi
        have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩
        simp only [qVerts, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hq.1).2 hxS
        · exact (Finset.mem_sdiff.mp hq.2.1).2 hxS
        · exact (Finset.mem_sdiff.mp hq.2.2.1).2 hxS
        · exact (Finset.mem_sdiff.mp hq.2.2.2.1).2 hxS
      let P' : Fin (k + 1) → V × V × V × V := Fin.snoc P q
      have hP' : validPack G A B (k + 1) P' := by
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [P'] using hqAB
          · intro j; simpa [P'] using hP.1 j
        · intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro hij; exact False.elim (hij rfl)
            · intro j' _; simpa [P'] using (hqdisj j').symm
          · intro i'
            refine Fin.lastCases ?_ ?_ j
            · intro _; simpa [P'] using hqdisj i'
            · intro j' hij
              have hij' : i' ≠ j' := fun h => hij (by subst h; rfl)
              simpa [P'] using hP.2 i' j' hij'
      have hk := pack_lt_s G hfree huv P hP
      exact ih (k + 1) P' hP' (by omega)
    · push Not at hex
      have hk := pack_lt_s G hfree huv P hP
      have hScard : S.card ≤ 4 * s := by
        calc S.card
            ≤ ∑ i : Fin k, (qVerts (P i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, 4 := Finset.sum_le_sum (fun i _ => qVerts_card_le (P i))
          _ = 4 * k := by simp [mul_comm]
          _ ≤ 4 * s := by omega
      exact ⟨S, hScard, hex⟩

private lemma c4_free_bip_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A' B' : Finset V) (hno : ∀ q, ¬ isK22 G A' B' q) :
    (((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card : ℝ) ≤
      (A'.card : ℝ) + (B'.card : ℝ) * Real.sqrt (A'.card : ℝ) := by
  let e := ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card
  let degB : V → ℕ := fun a => (B'.filter (fun b => G.Adj a b)).card
  have he_sum : e = ∑ a ∈ A', degB a := by
    simp only [e, degB]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpairs : ∑ a ∈ A', degB a * (degB a - 1) ≤ B'.card * (B'.card - 1) := by
    let T := A'.biUnion (fun a =>
      ((B'.filter (fun b => G.Adj a b)).offDiag).image (fun p => (a, p)))
    let P := B'.offDiag
    have hTcard : T.card = ∑ a ∈ A', degB a * (degB a - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
        rw [Finset.offDiag_card]
        have : degB a * degB a - degB a = degB a * (degB a - 1) := by
          cases hd : degB a with
          | zero => simp
          | succ m => simp [Nat.mul_succ, Nat.succ_mul]
        exact this
      · intro a1 _ a2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨p1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨p2, _, h⟩
        have hfst := congrArg Prod.fst h; simp only at hfst; exact hne hfst.symm
    have hPcard : P.card = B'.card * (B'.card - 1) := by
      rw [Finset.offDiag_card]
      cases hb : B'.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    rw [← hTcard, ← hPcard]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨a, _, hx'⟩
      rcases Finset.mem_image.mp hx' with ⟨p, hp, rfl⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.1.1, hp.2.1.1, hp.2.2⟩
    · intro x1 hx1 x2 hx2 hEq
      rcases Finset.mem_biUnion.mp hx1 with ⟨a1, ha1, hx1'⟩
      rcases Finset.mem_image.mp hx1' with ⟨p1, hp1, rfl⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨a2, ha2, hx2'⟩
      rcases Finset.mem_image.mp hx2' with ⟨p2, hp2, rfl⟩
      simp only at hEq
      subst hEq
      by_cases ha : a1 = a2
      · subst ha; rfl
      · exfalso
        simp only [Finset.mem_offDiag, Finset.mem_filter] at hp1 hp2
        exact hno (a1, a2, p1.1, p1.2)
          ⟨ha1, ha2, hp1.1.1, hp1.2.1.1, ha, hp1.2.2, hp1.1.2, hp1.2.1.2, hp2.1.2, hp2.2.1.2⟩
  have hsum_sq : (∑ a ∈ A', (degB a : ℝ) ^ 2) ≤ (e : ℝ) + (B'.card : ℝ) ^ 2 := by
    have h1 : ∑ a ∈ A', (degB a : ℝ) * ((degB a : ℝ) - 1) ≤ (B'.card : ℝ) ^ 2 := by
      have hcast : (∑ a ∈ A', (degB a * (degB a - 1) : ℕ) : ℝ) ≤
          ((B'.card * (B'.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpairs
      have hlhs : ∑ a ∈ A', (degB a : ℝ) * ((degB a : ℝ) - 1) =
          (∑ a ∈ A', (degB a * (degB a - 1) : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        cases hd : degB a with
        | zero => simp
        | succ m => push_cast; ring
      have hrhs : ((B'.card * (B'.card - 1) : ℕ) : ℝ) ≤ (B'.card : ℝ) ^ 2 := by
        cases hb : B'.card with
        | zero => simp
        | succ m =>
          push_cast
          nlinarith
      linarith
    have h2 : ∑ a ∈ A', (degB a : ℝ) ^ 2 =
        (∑ a ∈ A', (degB a : ℝ) * ((degB a : ℝ) - 1)) + (e : ℝ) := by
      rw [he_sum]
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hcs : (e : ℝ) ^ 2 ≤ (A'.card : ℝ) * ∑ a ∈ A', (degB a : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := A') (f := fun a => (degB a : ℝ))
    have he_r : (e : ℝ) = ∑ a ∈ A', (degB a : ℝ) := by exact_mod_cast he_sum
    rw [he_r]
    exact h
  have hquad : (e : ℝ) ^ 2 ≤ (A'.card : ℝ) * (e : ℝ) + (A'.card : ℝ) * (B'.card : ℝ) ^ 2 := by
    have ha0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_contra hgt
  push Not at hgt
  have hA0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (B'.card : ℝ) := Nat.cast_nonneg _
  have hsq : Real.sqrt (A'.card : ℝ) ^ 2 = (A'.card : ℝ) := Real.sq_sqrt hA0
  have hpos : 0 ≤ (B'.card : ℝ) * Real.sqrt (A'.card : ℝ) := by positivity
  nlinarith

private def walk3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : ℕ :=
  (((G.neighborFinset v).erase u ×ˢ (G.neighborFinset u).erase v).filter
    (fun p => G.Adj p.1 p.2)).card

private lemma walk3_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : ℕ} (hfree : (edgeBook s).Free G) {u v : V} (huv : G.Adj u v) :
    (walk3 G u v : ℝ) ≤
      (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ) +
      (4 * (s : ℝ) + 1) * ((G.degree u : ℝ) + (G.degree v : ℝ)) := by
  obtain ⟨S, hScard, hno⟩ := exists_blocker G hfree huv
  let A := (G.neighborFinset v).erase u
  let B := (G.neighborFinset u).erase v
  let A' := A \ S
  let B' := B \ S
  have hsplit : walk3 G u v ≤
      ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card +
      S.card * B.card + A.card * S.card := by
    have hsub : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ⊆
        ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)) ∪ ((S ×ˢ B) ∪ (A ×ˢ S)) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        A', B'] at hp ⊢
      by_cases h1 : p.1 ∈ S
      · exact Or.inr (Or.inl ⟨h1, hp.1.2⟩)
      · by_cases h2 : p.2 ∈ S
        · exact Or.inr (Or.inr ⟨hp.1.1, h2⟩)
        · exact Or.inl ⟨⟨⟨hp.1.1, h1⟩, ⟨hp.1.2, h2⟩⟩, hp.2⟩
    calc walk3 G u v
        ≤ (((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)) ∪ ((S ×ˢ B) ∪ (A ×ˢ S))).card :=
          Finset.card_le_card hsub
      _ ≤ ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card + ((S ×ˢ B) ∪ (A ×ˢ S)).card :=
          Finset.card_union_le _ _
      _ ≤ ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card +
            ((S ×ˢ B).card + (A ×ˢ S).card) := by
          have := Finset.card_union_le (S ×ˢ B) (A ×ˢ S); omega
      _ = ((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card +
            S.card * B.card + A.card * S.card := by
          simp [Finset.card_product, add_assoc]
  have hAcard : A.card ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_erase_le
  have hBcard : B.card ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_erase_le
  have hA'card : A'.card ≤ G.degree v := (Finset.card_le_card Finset.sdiff_subset).trans hAcard
  have hB'card : B'.card ≤ G.degree u := (Finset.card_le_card Finset.sdiff_subset).trans hBcard
  have hc4 := c4_free_bip_bound G A' B' hno
  have hsplit_r : (walk3 G u v : ℝ) ≤
      (((A' ×ˢ B').filter (fun p => G.Adj p.1 p.2)).card : ℝ) +
      (S.card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hsplit
  have hScard_r : (S.card : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hScard
  have hAcard_r : (A.card : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hAcard
  have hBcard_r : (B.card : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hBcard
  have hA'card_r : (A'.card : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hA'card
  have hB'card_r : (B'.card : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hB'card
  have hsqrt : Real.sqrt (A'.card : ℝ) ≤ Real.sqrt (G.degree v : ℝ) :=
    Real.sqrt_le_sqrt hA'card_r
  have hprod : (B'.card : ℝ) * Real.sqrt (A'.card : ℝ) ≤
      (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ) :=
    mul_le_mul hB'card_r hsqrt (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
  have hdv0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
  nlinarith

/- ### Part 3: Weighted 4-walk identity and global Cauchy-Schwarz inequality -/

private def cn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u a : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset a).card

private lemma sum_walk3_eq_sum_cn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ v ∈ G.neighborFinset u, walk3 G u v =
      ∑ a ∈ Finset.univ.erase u, cn G u a * (cn G u a - 1) := by
  let L := (G.neighborFinset u).biUnion (fun v =>
    (((G.neighborFinset v).erase u ×ˢ (G.neighborFinset u).erase v).filter
      (fun p => G.Adj p.1 p.2)).image (fun p => (v, p.1, p.2)))
  let R := (Finset.univ.erase u).biUnion (fun a =>
    ((G.neighborFinset u ∩ G.neighborFinset a).offDiag).image (fun p => (a, p.1, p.2)))
  have hL : L.card = ∑ v ∈ G.neighborFinset u, walk3 G u v := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2)]
      rfl
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨p2, _, h⟩
      have hfst := congrArg Prod.fst h; simp only at hfst; exact hne hfst.symm
  have hR : R.card = ∑ a ∈ Finset.univ.erase u, cn G u a * (cn G u a - 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2)]
      rw [Finset.offDiag_card]
      change cn G u a * cn G u a - cn G u a = cn G u a * (cn G u a - 1)
      cases hc : cn G u a with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨p2, _, h⟩
      have hfst := congrArg Prod.fst h; simp only at hfst; exact hne hfst.symm
  rw [← hL, ← hR]
  refine Finset.card_bij (fun x _ => (x.2.1, x.1, x.2.2)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨v, hv, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hv hab
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hab.1.1.1, Finset.mem_univ _⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(v, b), ?_, rfl⟩
    simp only [Finset.mem_offDiag, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨⟨hv, hab.1.1.2.symm⟩, ⟨hab.1.2.2, hab.2⟩, hab.1.2.1.symm⟩
  · intro x1 _ x2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨a, ha, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨⟨v, b⟩, hvb, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
    simp only [Finset.mem_offDiag, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hvb
    refine ⟨(v, a, b), ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hvb.1.1, ?_⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    exact ⟨⟨⟨ha, hvb.1.2.symm⟩, ⟨hvb.2.2.symm, hvb.2.1.1⟩⟩, hvb.2.1.2⟩

private lemma sum_cn_eq_sum_deg_pred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ a ∈ Finset.univ.erase u, cn G u a =
      ∑ v ∈ G.neighborFinset u, (G.degree v - 1) := by
  let L := (Finset.univ.erase u).biUnion (fun a =>
    (G.neighborFinset u ∩ G.neighborFinset a).image (fun v => (a, v)))
  let R := (G.neighborFinset u).biUnion (fun v =>
    ((G.neighborFinset v).erase u).image (fun a => (v, a)))
  have hL : L.card = ∑ a ∈ Finset.univ.erase u, cn G u a := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      rfl
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨v2, _, h⟩
      have hfst := congrArg Prod.fst h; simp only at hfst; exact hne hfst.symm
  have hR : R.card = ∑ v ∈ G.neighborFinset u, (G.degree v - 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hu : u ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset G v u).mpr ((SimpleGraph.mem_neighborFinset G u v).mp hv).symm
      exact Finset.card_erase_of_mem hu
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, h⟩
      have hfst := congrArg Prod.fst h; simp only at hfst; exact hne hfst.symm
  rw [← hL, ← hR]
  refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨v, hv, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
    refine Finset.mem_biUnion.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hv.1, ?_⟩
    refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨ha, hv.2.symm⟩
  · intro x1 _ x2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨v, hv, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨a, ha, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset] at hv
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ha
    refine ⟨(a, v), ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ _⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨hv, ha.2.symm⟩

private lemma sum_neighbor_f {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f v = ∑ v : V, (G.degree v : ℝ) * f v := by
  calc ∑ u : V, ∑ v ∈ G.neighborFinset u, f v
      = ∑ u : V, ∑ v : V, if G.Adj u v then f v else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset]
    _ = ∑ v : V, ∑ u : V, if G.Adj u v then f v else 0 := Finset.sum_comm
    _ = ∑ v : V, (G.degree v : ℝ) * f v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : ((Finset.univ : Finset V).filter (fun u => G.Adj u v)).card = G.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        exact_mod_cast hcard

private lemma main_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s n : ℕ}
    (hfree : (edgeBook s).Free G) (hn : Fintype.card V ≤ n)
    (δ : ℝ) (hδ : 1 ≤ δ) (hdeg : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hMpos : 0 < ∑ v : V, (G.degree v : ℝ)) :
    let M : ℝ := ∑ v : V, (G.degree v : ℝ)
    let Q : ℝ := ∑ v : V, (G.degree v : ℝ) ^ 2
    (Q - M) ^ 2 / ((n : ℝ) * M) ≤
      Real.sqrt M * Real.sqrt Q +
      (4 * (s : ℝ) + 1) * M +
      (4 * (s : ℝ) + 2) / δ * Q := by
  intro M Q
  have hδpos : 0 < δ := by linarith
  have hdeg_pos : ∀ v : V, 0 < (G.degree v : ℝ) := fun v => lt_of_lt_of_le hδpos (hdeg v)
  have hdeg_ge1 : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have h : (1 : ℝ) ≤ (G.degree v : ℝ) := le_trans hδ (hdeg v)
    exact_mod_cast h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hV : 0 < Fintype.card V := by
      by_contra h0
      have h0' : Fintype.card V = 0 := by omega
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0'
      simp at hMpos
    exact_mod_cast lt_of_lt_of_le hV hn
  -- Step 1: Upper bound on weighted sum of walk3
  have hLHS : ∑ u : V, (∑ v ∈ G.neighborFinset u, (walk3 G u v : ℝ)) / (G.degree u : ℝ) ≤
      Real.sqrt M * Real.sqrt Q +
      (4 * (s : ℝ) + 1) * M +
      (4 * (s : ℝ) + 1) / δ * Q := by
    have h1 : ∑ u : V, (∑ v ∈ G.neighborFinset u, (walk3 G u v : ℝ)) / (G.degree u : ℝ) ≤
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (Real.sqrt (G.degree v : ℝ) + (4 * (s : ℝ) + 1) +
            (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun v hv => ?_
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
      have hw := walk3_bound G hfree huv
      have hdu : 0 < (G.degree u : ℝ) := hdeg_pos u
      have hduδ : δ ≤ (G.degree u : ℝ) := hdeg u
      have hdv0 : 0 ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      have hs0 : 0 ≤ 4 * (s : ℝ) + 1 := by positivity
      have hdiv : (G.degree v : ℝ) / (G.degree u : ℝ) ≤ (G.degree v : ℝ) / δ :=
        div_le_div_of_nonneg_left hdv0 hδpos hduδ
      rw [div_le_iff₀ hdu]
      have hcalc : (Real.sqrt (G.degree v : ℝ) + (4 * (s : ℝ) + 1) +
          (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ)) * (G.degree u : ℝ) =
          (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ) +
          (4 * (s : ℝ) + 1) * (G.degree u : ℝ) +
          (4 * (s : ℝ) + 1) * ((G.degree v : ℝ) / δ * (G.degree u : ℝ)) := by ring
      rw [hcalc]
      have hge : (G.degree v : ℝ) ≤ (G.degree v : ℝ) / δ * (G.degree u : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
        exact mul_le_mul_of_nonneg_left hduδ hdv0
      nlinarith
    have h2 : ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (Real.sqrt (G.degree v : ℝ) + (4 * (s : ℝ) + 1) +
            (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ)) =
        (∑ v : V, (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ)) +
        (4 * (s : ℝ) + 1) * M +
        (4 * (s : ℝ) + 1) / δ * Q := by
      rw [sum_neighbor_f G (fun v =>
        Real.sqrt (G.degree v : ℝ) + (4 * (s : ℝ) + 1) +
        (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ))]
      have hsplit : ∀ v : V,
          (G.degree v : ℝ) * (Real.sqrt (G.degree v : ℝ) + (4 * (s : ℝ) + 1) +
            (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ)) =
          (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) +
          (4 * (s : ℝ) + 1) * (G.degree v : ℝ) +
          (4 * (s : ℝ) + 1) / δ * (G.degree v : ℝ) ^ 2 := fun v => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have h3 : ∑ v : V, (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) ≤
        Real.sqrt M * Real.sqrt Q := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun v => Real.sqrt (G.degree v : ℝ)) (fun v => (G.degree v : ℝ))
      have hsq : ∀ v : V, Real.sqrt (G.degree v : ℝ) ^ 2 = (G.degree v : ℝ) :=
        fun v => Real.sq_sqrt (Nat.cast_nonneg _)
      simp_rw [hsq] at hcs
      have hcomm : ∑ v : V, (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) =
          ∑ v : V, Real.sqrt (G.degree v : ℝ) * (G.degree v : ℝ) :=
        Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [hcomm]
      have hM0 : 0 ≤ M := le_of_lt hMpos
      have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun v _ => sq_nonneg _
      have hsum0 : 0 ≤ ∑ v : V, Real.sqrt (G.degree v : ℝ) * (G.degree v : ℝ) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      rw [← Real.sqrt_mul hM0]
      exact Real.le_sqrt_of_sq_le hcs
    linarith
  -- Step 2: Lower bound on weighted sum of cn*(cn-1)
  let S : V → ℝ := fun u => ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ)
  have hSu : ∀ u : V, S u = ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - 1) := by
    intro u
    have hnat := sum_cn_eq_sum_deg_pred G u
    have hcast : ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) =
        ∑ v ∈ G.neighborFinset u, ((G.degree v - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [S]
    rw [hcast]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv1 := hdeg_ge1 v
    rw [Nat.cast_sub hv1, Nat.cast_one]
  have hsumS : ∑ u : V, S u = Q - M := by
    simp_rw [hSu]
    rw [sum_neighbor_f G (fun v => (G.degree v : ℝ) - 1)]
    have hsplit : ∀ v : V, (G.degree v : ℝ) * ((G.degree v : ℝ) - 1) =
        (G.degree v : ℝ) ^ 2 - (G.degree v : ℝ) := fun v => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rfl
  have hRHS1 : ∀ u : V,
      S u ^ 2 / (n : ℝ) - S u ≤
        ∑ a ∈ Finset.univ.erase u, ((cn G u a : ℝ) * ((cn G u a : ℝ) - 1)) := by
    intro u
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase u) (f := fun a => (cn G u a : ℝ))
    have hcard : ((Finset.univ.erase u : Finset V).card : ℝ) ≤ (n : ℝ) := by
      have : (Finset.univ.erase u : Finset V).card ≤ n :=
        (Finset.card_erase_le.trans (by simp)).trans hn
      exact_mod_cast this
    have hsumsq0 : 0 ≤ ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    have hle : S u ^ 2 ≤ (n : ℝ) * ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard hsumsq0)
    have hdiv : S u ^ 2 / (n : ℝ) ≤ ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) ^ 2 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    have hexpand : ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) * ((cn G u a : ℝ) - 1) =
        (∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) ^ 2) - S u := by
      simp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hRHS2 : (Q - M) ^ 2 / ((n : ℝ) * M) - Q / δ ≤
      ∑ u : V, (∑ v ∈ G.neighborFinset u, (walk3 G u v : ℝ)) / (G.degree u : ℝ) := by
    have heq : ∀ u : V,
        ∑ v ∈ G.neighborFinset u, (walk3 G u v : ℝ) =
          ∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) * ((cn G u a : ℝ) - 1) := by
      intro u
      have hnat := sum_walk3_eq_sum_cn G u
      have hcast : ∑ v ∈ G.neighborFinset u, (walk3 G u v : ℝ) =
          ∑ a ∈ Finset.univ.erase u, ((cn G u a * (cn G u a - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases hc : cn G u a with
      | zero => simp
      | succ m => push_cast; ring
    simp_rw [heq]
    have hstep1 : ∑ u : V, (S u ^ 2 / (n : ℝ) - S u) / (G.degree u : ℝ) ≤
        ∑ u : V, (∑ a ∈ Finset.univ.erase u, (cn G u a : ℝ) * ((cn G u a : ℝ) - 1)) /
          (G.degree u : ℝ) :=
      Finset.sum_le_sum fun u _ => div_le_div_of_nonneg_right (hRHS1 u) (le_of_lt (hdeg_pos u))
    have hstep2 : ∑ u : V, (S u ^ 2 / (n : ℝ) - S u) / (G.degree u : ℝ) =
        (∑ u : V, S u ^ 2 / (G.degree u : ℝ)) / (n : ℝ) -
        ∑ u : V, S u / (G.degree u : ℝ) := by
      simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ => by ring
    have hcs2 : (Q - M) ^ 2 ≤ M * ∑ u : V, S u ^ 2 / (G.degree u : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun u => Real.sqrt (G.degree u : ℝ))
        (fun u => S u / Real.sqrt (G.degree u : ℝ))
      have hl : ∑ u : V, Real.sqrt (G.degree u : ℝ) * (S u / Real.sqrt (G.degree u : ℝ)) =
          Q - M := by
        rw [← hsumS]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hpos : Real.sqrt (G.degree u : ℝ) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hdeg_pos u))
        field_simp [hpos]
      have hr1 : ∑ u : V, Real.sqrt (G.degree u : ℝ) ^ 2 = M := by
        refine Finset.sum_congr rfl fun u _ => Real.sq_sqrt (Nat.cast_nonneg _)
      have hr2 : ∑ u : V, (S u / Real.sqrt (G.degree u : ℝ)) ^ 2 =
          ∑ u : V, S u ^ 2 / (G.degree u : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hl, hr1, hr2] at hcs
      exact hcs
    have hterm1 : (Q - M) ^ 2 / ((n : ℝ) * M) ≤
        (∑ u : V, S u ^ 2 / (G.degree u : ℝ)) / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hMpos) hn_pos]
      nlinarith
    have hterm2 : ∑ u : V, S u / (G.degree u : ℝ) ≤ Q / δ := by
      have h1 : ∑ u : V, S u / (G.degree u : ℝ) ≤ ∑ u : V, S u / δ := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hSu0 : 0 ≤ S u := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
        exact div_le_div_of_nonneg_left hSu0 hδpos (hdeg u)
      rw [← Finset.sum_div, hsumS] at h1
      have h2 : (Q - M) / δ ≤ Q / δ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hδpos)
      exact h1.trans h2
    linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hcomb : (Q - M) ^ 2 / ((n : ℝ) * M) ≤
      Real.sqrt M * Real.sqrt Q + (4 * (s : ℝ) + 1) * M +
      (4 * (s : ℝ) + 1) / δ * Q + Q / δ := by linarith
  have heq_last : (4 * (s : ℝ) + 1) / δ * Q + Q / δ = (4 * (s : ℝ) + 2) / δ * Q := by ring
  linarith

/- ### Part 4: Asymptotic algebra and final theorem -/

private lemma algebra_contradiction (s : ℕ) (x M Q η c0 : ℝ)
    (hx1 : 1 ≤ x) (hη : 0 < η) (hc0 : 1 < c0)
    (hM : c0 * x ^ 5 ≤ M) (hQ : M ^ 2 / x ^ 3 ≤ Q)
    (hmain : (Q - M) ^ 2 / (x ^ 3 * M) ≤
      Real.sqrt M * Real.sqrt Q +
      (4 * (s : ℝ) + 1) * M +
      (4 * (s : ℝ) + 2) / (η * x ^ 2) * Q)
    (hx_big : (2 + (4 * (s : ℝ) + 1) + (4 * (s : ℝ) + 2) / η) / (1 - 1 / c0) < x) :
    False := by
  have hxpos : 0 < x := by linarith
  have hx3 : 0 < x ^ 3 := by positivity
  have hx5 : 0 < x ^ 5 := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hQM : M / Q ≤ x ^ 3 / M := by
    rw [div_le_div_iff₀ hQpos hMpos]
    have := (div_le_iff₀ hx3).mp hQ
    nlinarith
  have hx3M : x ^ 3 / M ≤ 1 / (c0 * x ^ 2) := by
    rw [div_le_div_iff₀ hMpos (by positivity)]
    nlinarith
  have hMQ_bound : M / Q ≤ 1 / (c0 * x ^ 2) := hQM.trans hx3M
  have hMQ_x2 : M / Q ≤ 1 / x ^ 2 := by
    have : 1 / (c0 * x ^ 2) ≤ 1 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg x]
    exact hMQ_bound.trans this
  -- Multiply hmain by x^3 * M / Q^2
  have hfac : 0 < x ^ 3 * M / Q ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hmain (le_of_lt hfac)
  have hL : (Q - M) ^ 2 / (x ^ 3 * M) * (x ^ 3 * M / Q ^ 2) = (1 - M / Q) ^ 2 := by
    field_simp [ne_of_gt hx3, ne_of_gt hMpos, ne_of_gt hQpos]
  have hL_lb : 1 - 2 / x ≤ (1 - M / Q) ^ 2 := by
    have h1 : 1 - 2 * (M / Q) ≤ (1 - M / Q) ^ 2 := by nlinarith [sq_nonneg (M / Q)]
    have h2 : 1 / x ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (by positivity) hxpos]
      nlinarith
    have h3 : 2 * (M / Q) ≤ 2 * (1 / x) := by linarith
    have h4 : 2 * (1 / x) = 2 / x := by ring
    linarith
  -- Bound the 3 terms on the RHS after multiplying by x^3 * M / Q^2
  have hT1 : Real.sqrt M * Real.sqrt Q * (x ^ 3 * M / Q ^ 2) ≤ 1 / c0 := by
    have hpos1 : 0 ≤ Real.sqrt M * Real.sqrt Q * (x ^ 3 * M / Q ^ 2) := by positivity
    have hpos2 : 0 ≤ 1 / c0 := by positivity
    have hsq_le : (Real.sqrt M * Real.sqrt Q * (x ^ 3 * M / Q ^ 2)) ^ 2 ≤ (1 / c0) ^ 2 := by
      have hsq1 : (Real.sqrt M * Real.sqrt Q * (x ^ 3 * M / Q ^ 2)) ^ 2 =
          (x ^ 2 * (M / Q)) ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hMpos), Real.sq_sqrt (le_of_lt hQpos)]
        field_simp [ne_of_gt hQpos]
      rw [hsq1]
      have hbase : x ^ 2 * (M / Q) ≤ 1 / c0 := by
        have := mul_le_mul_of_nonneg_left hMQ_bound (sq_nonneg x)
        have heq : x ^ 2 * (1 / (c0 * x ^ 2)) = 1 / c0 := by
          field_simp [ne_of_gt hxpos, ne_of_gt (lt_trans zero_lt_one hc0)]
        linarith
      have hbase0 : 0 ≤ x ^ 2 * (M / Q) := by positivity
      have hpow3 : (x ^ 2 * (M / Q)) ^ 3 ≤ (1 / c0) ^ 3 :=
        pow_le_pow_left₀ hbase0 hbase 3
      have hc0_le : (1 / c0) ^ 3 ≤ (1 / c0) ^ 2 := by
        have h1c : 1 / c0 ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        nlinarith [sq_nonneg (1 / c0)]
      exact hpow3.trans hc0_le
    nlinarith
  have hT2 : (4 * (s : ℝ) + 1) * M * (x ^ 3 * M / Q ^ 2) ≤ (4 * (s : ℝ) + 1) / x := by
    have h1 : M * (x ^ 3 * M / Q ^ 2) = x ^ 3 * (M / Q) ^ 2 := by ring
    rw [mul_assoc, h1]
    have h2 : (M / Q) ^ 2 ≤ (1 / x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMQ_x2 2
    have h3 : x ^ 3 * (M / Q) ^ 2 ≤ 1 / x := by
      have h3' := mul_le_mul_of_nonneg_left h2 (le_of_lt hx3)
      have heq : x ^ 3 * (1 / x ^ 2) ^ 2 = 1 / x := by
        field_simp [ne_of_gt hxpos]
      linarith
    have hs0 : 0 ≤ 4 * (s : ℝ) + 1 := by positivity
    calc (4 * (s : ℝ) + 1) * (x ^ 3 * (M / Q) ^ 2)
        ≤ (4 * (s : ℝ) + 1) * (1 / x) := mul_le_mul_of_nonneg_left h3 hs0
      _ = (4 * (s : ℝ) + 1) / x := by ring
  have hT3 : (4 * (s : ℝ) + 2) / (η * x ^ 2) * Q * (x ^ 3 * M / Q ^ 2) ≤
      ((4 * (s : ℝ) + 2) / η) / x := by
    have h1 : (4 * (s : ℝ) + 2) / (η * x ^ 2) * Q * (x ^ 3 * M / Q ^ 2) =
        ((4 * (s : ℝ) + 2) / η) * (x * (M / Q)) := by
      field_simp [ne_of_gt hη, ne_of_gt hxpos, ne_of_gt hQpos]
    rw [h1]
    have h2 : x * (M / Q) ≤ 1 / x := by
      have h2' := mul_le_mul_of_nonneg_left hMQ_x2 (le_of_lt hxpos)
      have heq : x * (1 / x ^ 2) = 1 / x := by field_simp [ne_of_gt hxpos]
      linarith
    have hs0 : 0 ≤ (4 * (s : ℝ) + 2) / η := by positivity
    calc ((4 * (s : ℝ) + 2) / η) * (x * (M / Q))
        ≤ ((4 * (s : ℝ) + 2) / η) * (1 / x) := mul_le_mul_of_nonneg_left h2 hs0
      _ = ((4 * (s : ℝ) + 2) / η) / x := by ring
  have hcomb : 1 - 2 / x ≤
      1 / c0 + (4 * (s : ℝ) + 1) / x + ((4 * (s : ℝ) + 2) / η) / x := by
    rw [hL, add_mul, add_mul] at hscaled
    linarith
  have hgap : 0 < 1 - 1 / c0 := by
    have : 1 / c0 < 1 := (div_lt_one (by linarith)).mpr hc0
    linarith
  have hfin : (2 + (4 * (s : ℝ) + 1) + (4 * (s : ℝ) + 2) / η) / x < 1 - 1 / c0 := by
    rw [div_lt_iff₀ hxpos]
    have := (div_lt_iff₀ hgap).mp hx_big
    linarith
  have hsum_div : 2 / x + (4 * (s : ℝ) + 1) / x + ((4 * (s : ℝ) + 2) / η) / x =
      (2 + (4 * (s : ℝ) + 1) + (4 * (s : ℝ) + 2) / η) / x := by ring
  linarith

private lemma rpow_five_thirds (n : ℕ) (_hn : 1 ≤ n) :
    ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 5 = (n : ℝ) ^ (5 / 3 : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 5, ← Real.rpow_mul hn0]
  norm_num

private lemma rpow_three_thirds (n : ℕ) :
    ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hn0]
  norm_num

private lemma edgeBook_upper (s : ℕ) (_hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (extremalNumber n (edgeBook s) : ℝ) ≤ (1 + ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ) := by
  let η : ℝ := ε / 4
  let c0 : ℝ := 1 + ε / 2
  have hη : 0 < η := by positivity
  have hc0 : 1 < c0 := by simp [c0]; linarith
  have hgap : 0 < 1 - 1 / c0 := by
    have : 1 / c0 < 1 := (div_lt_one (by linarith)).mpr hc0
    linarith
  let B1 : ℝ := (2 + (4 * (s : ℝ) + 1) + (4 * (s : ℝ) + 2) / η) / (1 - 1 / c0)
  let B2 : ℝ := Real.sqrt (1 / η)
  let B : ℝ := max (max B1 B2) 1
  let N0 : ℕ := (⌈B⌉₊ + 1) ^ 3
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hN0_pos : 1 ≤ N0 := by
    dsimp [N0]
    exact Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hn1 : 1 ≤ n := hN0_pos.trans hn
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx_gt_B : B < x := by
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
    have hceil : B < ((⌈B⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil B
      push_cast
      linarith
    have hpow : (((⌈B⌉₊ + 1 : ℕ) : ℝ)) ^ 3 ≤ x ^ 3 := by
      rw [rpow_three_thirds n]
      exact_mod_cast hn
    have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hcp : (0 : ℝ) ≤ ((⌈B⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : ((⌈B⌉₊ + 1 : ℕ) : ℝ) ≤ x := by
      by_contra hlt
      push Not at hlt
      have : x ^ 3 < (((⌈B⌉₊ + 1 : ℕ) : ℝ)) ^ 3 := by
        exact pow_lt_pow_left₀ hlt hx0 (by norm_num)
      linarith
    linarith
  have hx1 : 1 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx_gt_B)
  have hx_big : B1 < x := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx_gt_B
  have hx_B2 : B2 < x := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx_gt_B
  have hδ1 : 1 ≤ η * x ^ 2 := by
    have h1 : 1 / η ≤ x ^ 2 := by
      have hsq : B2 ^ 2 ≤ x ^ 2 := by
        have hB2_0 : 0 ≤ B2 := Real.sqrt_nonneg _
        nlinarith
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have := (div_le_iff₀ hη).mp h1
    linarith
  -- Bound extremalNumber n (edgeBook s)
  let K : ℕ := ⌊(1 + ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ)⌋₊
  have hK_le : (K : ℝ) ≤ (1 + ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  suffices hex_le : extremalNumber n (edgeBook s) ≤ K by
    exact le_trans (by exact_mod_cast hex_le) hK_le
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  classical
  by_contra hgt
  push Not at hgt
  have he_gt : (1 + ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ) < (G.edgeFinset.card : ℝ) := by
    have h1 : (K : ℝ) + 1 ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hgt
    have h2 : (1 + ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let δ : ℝ := η * x ^ 2
  have hδ0 : 0 ≤ δ := by positivity
  obtain ⟨S, hS_edges, hS_deg⟩ := exists_min_deg_subgraph G δ hδ0
  let G' := G.induce (S : Set (Fin n))
  let M : ℝ := ∑ v : S, (G'.degree v : ℝ)
  let Q : ℝ := ∑ v : S, (G'.degree v : ℝ) ^ 2
  have hx3 : x ^ 3 = (n : ℝ) := rpow_three_thirds n
  have hx5 : x ^ 5 = (n : ℝ) ^ (5 / 3 : ℝ) := rpow_five_thirds n hn1
  have hM_lb : c0 * x ^ 5 ≤ M := by
    have h1 : 2 * (G.edgeFinset.card : ℝ) - 2 * δ * x ^ 3 ≤ M := by
      rw [Fintype.card_fin, ← hx3] at hS_edges
      exact hS_edges
    have h2 : (1 + ε) * x ^ 5 < 2 * (G.edgeFinset.card : ℝ) := by
      rw [hx5]; linarith
    have h3 : 2 * δ * x ^ 3 = (ε / 2) * x ^ 5 := by
      simp only [δ, η]; ring
    simp only [c0]
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM_lb
  have hScard : Fintype.card S ≤ n := by
    rw [Fintype.card_coe]
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have hQ_lb : M ^ 2 / x ^ 3 ≤ Q := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
      (f := fun v => (G'.degree v : ℝ))
    have hcard_r : ((Finset.univ : Finset S).card : ℝ) ≤ x ^ 3 := by
      rw [hx3, Finset.card_univ]
      exact_mod_cast hScard
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun v _ => sq_nonneg _
    have hle : M ^ 2 ≤ x ^ 3 * Q := hcs.trans (mul_le_mul_of_nonneg_right hcard_r hQ0)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hmain := main_ineq G' (free_induce hfree (S : Set (Fin n))) hScard δ hδ1 hS_deg hMpos
  rw [← hx3] at hmain
  exact algebra_contradiction s x M Q η c0 hx1 hη hc0 hM_lb hQ_lb hmain hx_big

end E713EdgeBook

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  E713EdgeBook.edgeBook_upper
