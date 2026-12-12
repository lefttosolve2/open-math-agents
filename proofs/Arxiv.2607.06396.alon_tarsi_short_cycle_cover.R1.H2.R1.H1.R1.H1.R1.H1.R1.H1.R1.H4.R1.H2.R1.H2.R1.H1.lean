import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
-- Credit: @vincentkoc

/-!
Alon–Tarsi short cycle covers for two rings of lengths (5,5), (5,7), and (5,9).
The pinned OMA reduction is due to @sovrana (PR #251193). The finite certificates here use
the cyclic ordering of the two walks and their remaining perfect matching. Fixing one
matching edge gives 24, 120, and 1320 cases. Every row is checked for even incidence
at each vertex, and the certificate covers all edges within the seven-fifths bound.
-/


open SimpleGraph

namespace TwoRingCover

variable {V : Type*} {F : SimpleGraph V} {a b : V} {n : ℕ}

def cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) : Fin n ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) h

theorem range_cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) :
    Set.range (cycleIndex p hp hlen) = p.toSubgraph.verts := by
  ext x
  rw [p.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases he : i = p.length
    · have h0 : 0 < n := by have := hp.three_le_length; omega
      refine ⟨⟨0, h0⟩, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

theorem cycleIndex_step [NeZero n] (p : F.Walk a a) (hp : p.IsCycle)
    (hlen : p.length = n) (i : Fin n) :
    F.Adj (cycleIndex p hp hlen i) (cycleIndex p hp hlen (i+1)) := by
  have hn : 1 < n := by have := hp.three_le_length; omega
  have hv : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
  have hs := p.adj_getVert_succ (i := i.val) (by omega)
  change F.Adj (p.getVert i.val) (p.getVert (i+1 : Fin n).val)
  rw [Fin.val_add, hv]
  by_cases hb : i.val + 1 < n
  · rwa [Nat.mod_eq_of_lt hb]
  · have he : i.val + 1 = p.length := by omega
    rw [he, p.getVert_length] at hs
    simpa [he, ← hlen] using hs

theorem twoCycleEquiv (p : F.Walk a a) (q : F.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length = 5) (lq : q.length = n)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hc : ∀ v, v ∈ p.toSubgraph.verts ∨ v ∈ q.toSubgraph.verts) :
    ∃ e : (Fin 5 ⊕ Fin n) ≃ V,
      (∀ i, e (.inl i) = cycleIndex p hp lp i) ∧
      (∀ i, e (.inr i) = cycleIndex q hq lq i) := by
  let f := Sum.elim (cycleIndex p hp lp) (cycleIndex q hq lq)
  rw [← range_cycleIndex p hp lp, ← range_cycleIndex q hq lq] at hd hc
  have hi : Function.Injective f := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl ((cycleIndex p hp lp).injective h)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, h.symm⟩ ⟨_, rfl⟩)
    · exact congrArg Sum.inr ((cycleIndex q hq lq).injective h)
  have hs : Function.Surjective f := by
    intro x
    rcases hc x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl, fun _ => rfl⟩

def ringAdjacent {m : ℕ} [NeZero m] (i j : Fin m) : Prop := j = i+1 ∨ i = j+1

theorem five_diameter : ∀ i j : Fin 5, i = j ∨ ringAdjacent i j ∨
    ∃ k : Fin 5, ringAdjacent i k ∧ ringAdjacent j k := by
  unfold ringAdjacent
  decide

theorem adjacent_of_ringAdjacent {m : ℕ} [NeZero m] (f : Fin m → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) {i j : Fin m} (h : ringAdjacent i j) :
    F.Adj (f i) (f j) := by
  rcases h with rfl | rfl
  · exact step _
  · exact (step _).symm

theorem five_cycle_mates_outside {G : SimpleGraph V} (mate : V → V) (f : Fin 5 → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) (hFG : F ≤ G)
    (noLoop : ∀ v, mate v ≠ v) (outside : ∀ v, ¬ F.Adj v (mate v))
    (matching : ∀ v, G.Adj v (mate v)) (ht : G.CliqueFree 3) :
    ∀ i j, mate (f i) ≠ f j := by
  classical
  intro i j he
  obtain rfl | hj | ⟨k, hk, hk'⟩ := five_diameter i j
  · exact noLoop _ he
  · exact outside _ (he ▸ adjacent_of_ringAdjacent f step hj)
  · have h := matching (f i)
    rw [he] at h
    exact ht _ (is3Clique_triple_iff.mpr ⟨h, hFG (adjacent_of_ringAdjacent f step hk),
      hFG (adjacent_of_ringAdjacent f step hk')⟩)

theorem anchoredLayout [NeZero n] {G : SimpleGraph V} (mate : V → V)
    (e : (Fin 5 ⊕ Fin n) ≃ V)
    (step₁ : ∀ i, F.Adj (e (.inl i)) (e (.inl (i+1))))
    (step₂ : ∀ i, F.Adj (e (.inr i)) (e (.inr (i+1))))
    (hFG : F ≤ G) (noLoop : ∀ v, mate v ≠ v) (outside : ∀ v, ¬ F.Adj v (mate v))
    (matching : ∀ v, G.Adj v (mate v)) (ht : G.CliqueFree 3) :
    ∃ e' : (Fin 5 ⊕ Fin n) ≃ V, mate (e' (.inl 0)) = e' (.inr 0) ∧
      (∀ i, F.Adj (e' (.inl i)) (e' (.inl (i+1)))) ∧
      (∀ i, F.Adj (e' (.inr i)) (e' (.inr (i+1)))) := by
  obtain ⟨i | j, h⟩ := e.surjective (mate (e (.inl 0)))
  · exact (five_cycle_mates_outside mate _ step₁ hFG noLoop outside matching ht 0 i h.symm).elim
  · let rot := (Equiv.refl (Fin 5)).sumCongr (Equiv.addLeft j)
    refine ⟨rot.trans e, ?_, step₁, ?_⟩
    · change mate (e (.inl 0)) = e (.inr (j+0))
      simpa using h.symm
    · intro i
      change F.Adj (e (.inr (j+i))) (e (.inr (j+(i+1))))
      simpa [add_assoc] using step₂ (j+i)

end TwoRingCover

/-! Transfer the finite two-cycle models to the literal Alon–Tarsi reduction. -/

open Finset SimpleGraph
namespace TwoRingCover

abbrev Vertex (n : ℕ) := Fin 5 ⊕ Fin n

def ringNext {n : ℕ} [NeZero n] : Vertex n → Vertex n :=
  Sum.map (· + 1) (· + 1)

def modelEdges {n : ℕ} [NeZero n] (m : Vertex n → Vertex n) : Finset (Sym2 (Vertex n)) :=
  (univ.image fun i => s(i, ringNext i)) ∪ (univ.image fun i => s(i, m i))

def GoodRows {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ E ∧ ∀ v : V, Even (S.filter (v ∈ ·)).card) ∧
    (∀ x ∈ E, ∃ S ∈ rows, x ∈ S) ∧ 5 * (rows.map Finset.card).sum ≤ 7 * E.card

theorem goodRows_map {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U ≃ V)
    {E : Finset (Sym2 U)} (good : GoodRows E) :
    GoodRows (E.map e.toEmbedding.sym2Map) := by
  classical
  let mapRow := fun (S : Finset (Sym2 U)) => S.map e.toEmbedding.sym2Map
  obtain ⟨rows, valid, cover, budget⟩ := good
  refine ⟨rows.map mapRow, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    refine ⟨Finset.map_subset_map.mpr (valid T hT).1, ?_⟩
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    have hm (z : Sym2 U) : e u ∈ e.toEmbedding.sym2Map z ↔ u ∈ z := by
      change e u ∈ Sym2.map e z ↔ u ∈ z
      simp [Sym2.mem_map]
    simpa [mapRow, Finset.filter_map, hm] using (valid T hT).2 u
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨T,hT,htT⟩ := cover t ht
    exact ⟨mapRow T, List.mem_map.mpr ⟨T,hT,rfl⟩, Finset.mem_map.mpr ⟨t,htT,rfl⟩⟩
  · simpa [mapRow, List.map_map, Function.comp_def] using budget

def ModelCase (n : ℕ) [NeZero n] : Prop :=
  ∀ m : Vertex n → Vertex n, Function.Involutive m →
    (∀ i, m i ≠ i) → (∀ i, m i ≠ ringNext i) → (∀ i, m i ≠ ringNext (ringNext i)) →
    m (.inl 0) = .inr 0 →
    2 * (modelEdges m).card = 3 * (5+n) ∧ GoodRows (modelEdges m)

theorem model_on_host {n : ℕ} [NeZero n] (model : ModelCase n)
    {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    (mate : V → V) (e : Vertex n ≃ V)
    (step : ∀ i, F.Adj (e i) (e (ringNext i)))
    (anchor : mate (e (.inl 0)) = e (.inr 0))
    (inv : Function.Involutive mate) (loop : ∀ v, mate v ≠ v)
    (outside : ∀ v, ¬ F.Adj v (mate v))
    (edge : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (ht : G.CliqueFree 3) (deg : ∀ v, G.degree v = 3) : GoodRows G.edgeFinset := by
  classical
  let m := fun i => e.symm (mate (e i))
  have ev (i) : e (m i) = mate (e i) := e.apply_symm_apply _
  have incl : F ≤ G := by intro u v h; exact (edge _ _).2 (Or.inl h)
  have adj (i) : G.Adj (e i) (e (m i)) := (edge _ _).2 (.inr (ev i).symm)
  have inv' : Function.Involutive m := by intro i; simp [m, inv (e i)]
  have loop' (i) : m i ≠ i := fun h => loop _ ((ev i).symm.trans (congrArg e h))
  have exc (i) : m i ≠ ringNext i := by
    intro h
    exact outside _ ((ev i) ▸ h ▸ step i)
  have tri (i) : m i ≠ ringNext (ringNext i) := by
    intro h
    have ha := adj i
    rw [h] at ha
    exact ht _ (is3Clique_triple_iff.mpr ⟨incl (step i), ha, incl (step (ringNext i))⟩)
  have start : m (.inl 0) = .inr 0 := e.injective ((ev _).trans anchor)
  obtain ⟨card, rows⟩ := model m inv' loop' exc tri start
  have hue : (modelEdges m).map e.toEmbedding.sym2Map ⊆ G.edgeFinset := by
    intro z hz
    obtain ⟨t, ht', rfl⟩ := mem_map.mp hz
    rcases mem_union.mp ht' with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact mem_edgeFinset.mpr (incl (step i) : G.Adj _ _)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact mem_edgeFinset.mpr (adj i)
  have hcard : Fintype.card V = 5+n := by simpa [Vertex] using (Fintype.card_congr e).symm
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp [deg, hcard] at handshake
  have heq := Finset.eq_of_subset_of_card_le hue (by rw [card_map]; omega)
  exact heq ▸ goodRows_map e rows

theorem fromCycles {n : ℕ} [NeZero n] (model : ModelCase n)
    {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (p : F.Walk a a) (q : F.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length = 5) (lq : q.length = n)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hc : ∀ v, v ∈ p.toSubgraph.verts ∨ v ∈ q.toSubgraph.verts)
    (mate : V → V) (inv : Function.Involutive mate) (loop : ∀ v, mate v ≠ v)
    (outside : ∀ v, ¬ F.Adj v (mate v))
    (edge : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (ht : G.CliqueFree 3) (deg : ∀ v, G.degree v = 3) : GoodRows G.edgeFinset := by
  obtain ⟨e, eq₁, eq₂⟩ := twoCycleEquiv p q hp hq lp lq hd hc
  have incl : F ≤ G := by intro u v h; exact (edge _ _).2 (.inl h)
  obtain ⟨e', h, h₁, h₂⟩ := anchoredLayout mate e
    (fun i => by simpa only [eq₁] using cycleIndex_step p hp lp i)
    (fun i => by simpa only [eq₂] using cycleIndex_step q hq lq i)
    incl loop outside (fun v => (edge _ _).2 (.inr rfl)) ht
  exact model_on_host model mate e' (fun i => by cases i; exacts [h₁ _, h₂ _])
    h inv loop outside edge ht deg

theorem host_of_cases (h5 : ModelCase 5) (h7 : ModelCase 7) (h9 : ModelCase 9) :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G F _ mate rs cycles sep covers _ inv loop outside edge tri deg _ _ lens
  cases rs with
  | nil => simp at lens
  | cons p rs =>
    cases rs with
    | nil => simp at lens
    | cons q rest =>
      cases rest with
      | cons r tail => simp at lens
      | nil =>
        have hp := cycles p (by simp)
        have hq := cycles q (by simp)
        have hd := (List.pairwise_cons.mp sep).1 q (by simp)
        have hc (v : V) : v ∈ p.2.toSubgraph.verts ∨ v ∈ q.2.toSubgraph.verts := by
          obtain ⟨r, hr, hv⟩ := covers v
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr hv
        simp at lens
        rcases lens with ⟨lp, lq⟩ | ⟨lp, lq⟩ | ⟨lp, lq⟩
        · exact fromCycles h5 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg
        · exact fromCycles h7 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg
        · exact fromCycles h9 _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg

end TwoRingCover

/-! Exhaustive generation of the anchored matchings, with completeness under the host hypotheses. -/

open Finset
namespace TwoRingCover

variable {n : ℕ} [NeZero n]

def allowedPair (x y : Vertex n) : Bool :=
  decide (x ≠ y ∧ y ≠ ringNext x ∧ y ≠ ringNext (ringNext x) ∧
    x ≠ ringNext y ∧ x ≠ ringNext (ringNext y) ∧ (x ≠ .inl 0 ∨ y = .inr 0))

def vertexList (n : ℕ) : List (Vertex n) :=
  (List.finRange 5).map Sum.inl ++ (List.finRange n).map Sum.inr

theorem vertexList_mem (x : Vertex n) : x ∈ vertexList n := by
  cases x <;> simp [vertexList]

def matchings : ℕ → List (Vertex n) → List (List (Vertex n × Vertex n))
  | 0, xs => if xs.isEmpty then [[]] else []
  | _ + 1, [] => [[]]
  | k + 1, x :: xs =>
    (xs.filter (allowedPair x)).flatMap fun y =>
      (matchings k (xs.filter fun v => decide (v ≠ x ∧ v ≠ y))).map ((x,y) :: ·)

def matchEdges (ps : List (Vertex n × Vertex n)) : Finset (Sym2 (Vertex n)) :=
  (ps.map fun p => s(p.1,p.2)).toFinset

def matchedVertices (m : Vertex n → Vertex n) (xs : List (Vertex n)) : Finset (Sym2 (Vertex n)) :=
  xs.toFinset.image fun x => s(x,m x)

theorem matching_complete (m : Vertex n → Vertex n) (inv : Function.Involutive m)
    (loop : ∀ i, m i ≠ i) (exc : ∀ i, m i ≠ ringNext i)
    (tri : ∀ i, m i ≠ ringNext (ringNext i)) (anchor : m (.inl 0) = .inr 0)
    (k : ℕ) (xs : List (Vertex n)) (len : xs.length ≤ k)
    (closed : ∀ i ∈ xs, m i ∈ xs) :
    ∃ ps ∈ matchings k xs, matchEdges ps = matchedVertices m xs := by
  induction k generalizing xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨[], by simp [matchings], by simp [matchEdges, matchedVertices]⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[], by simp [matchings], by simp [matchEdges, matchedVertices]⟩
    | cons x xs =>
      have hmx : m x ∈ xs := by
        have h := closed x (by simp)
        simpa [loop x] using h
      have ok : allowedPair x (m x) := by
        simp only [allowedPair, decide_eq_true_eq]
        refine ⟨(loop x).symm, exc x, tri x, ?_, ?_, ?_⟩
        · simpa [inv x] using exc (m x)
        · simpa [inv x] using tri (m x)
        · by_cases h : x = .inl 0
          · exact Or.inr (h ▸ anchor)
          · exact Or.inl h
      let rest := xs.filter fun v => decide (v ≠ x ∧ v ≠ m x)
      have in_rest (v) : v ∈ rest ↔ v ∈ xs ∧ v ≠ x ∧ v ≠ m x := by simp [rest]
      have restlen : rest.length ≤ k := by
        have h : rest.length ≤ xs.length := List.length_filter_le _ _
        simp only [List.length_cons] at len
        omega
      have hrest (v) (hv : v ∈ rest) : m v ∈ rest := by
        obtain ⟨hvs, hx, hm⟩ := (in_rest _).mp hv
        have hx' : m v ≠ x := fun h => hm ((inv v).symm.trans (congrArg m h))
        have hm' : m v ≠ m x := fun h => hx (inv.injective h)
        have hc := closed v (List.mem_cons_of_mem _ hvs)
        exact (in_rest _).mpr ⟨(List.mem_cons.mp hc).resolve_left hx', hx', hm'⟩
      obtain ⟨ps,hps,eq⟩ := ih rest restlen hrest
      refine ⟨(x,m x)::ps, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨m x, List.mem_filter.mpr ⟨hmx,ok⟩,
          List.mem_map.mpr ⟨ps,hps,rfl⟩⟩
      · have consEdges : matchEdges ((x,m x)::ps) = insert s(x,m x) (matchEdges ps) := by
          simp [matchEdges]
        rw [consEdges, eq]
        ext z
        simp only [matchedVertices, mem_insert, mem_image, List.mem_toFinset]
        constructor
        · rintro (rfl | ⟨v,hv,rfl⟩)
          · exact ⟨x, by simp, rfl⟩
          · exact ⟨v, List.mem_cons_of_mem _ ((in_rest _).mp hv).1, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          by_cases hx : v = x
          · exact Or.inl (hx ▸ rfl)
          by_cases hm : v = m x
          · exact Or.inl (by simp [hm, inv x, Sym2.eq_swap])
          · exact Or.inr ⟨v, (in_rest v).mpr ⟨(List.mem_cons.mp hv).resolve_left hx,hx,hm⟩, rfl⟩

def caseEdges (ps : List (Vertex n × Vertex n)) : Finset (Sym2 (Vertex n)) :=
  (univ.image fun i : Vertex n => s(i, ringNext i)) ∪ matchEdges ps

def allMatchings (n : ℕ) [NeZero n] :=
  matchings (5+n) (vertexList n)

theorem model_of_census (h : ∀ ps ∈ allMatchings n,
    2 * (caseEdges ps).card = 3 * (5+n) ∧ GoodRows (caseEdges ps)) :
    ModelCase n := by
  intro m inv loop exc tri anchor
  obtain ⟨ps, hp, hm⟩ := matching_complete m inv loop exc tri anchor (5+n) (vertexList n)
    (by simp [vertexList]) (fun i _ => vertexList_mem (m i))
  have full : (vertexList n).toFinset = univ := by ext i; simp [vertexList_mem]
  have he : caseEdges ps = modelEdges m := by
    simp only [caseEdges, hm, matchedVertices, full, modelEdges]
  exact he ▸ h ps hp

end TwoRingCover

/-! A finite certificate gives edge masks in cyclic-edge order followed by matching order. -/

open Finset
namespace TwoRingCover

variable {n : ℕ} [NeZero n]

def edgeList (ps : List (Vertex n × Vertex n)) : List (Sym2 (Vertex n)) :=
  ((vertexList n).map fun i => s(i,ringNext i)) ++ ps.map fun p => s(p.1,p.2)

theorem edgeList_toFinset (ps : List (Vertex n × Vertex n)) :
    (edgeList ps).toFinset = caseEdges ps := by
  ext x
  simp [edgeList, caseEdges, matchEdges, vertexList_mem]

def selectMask {U : Type*} [DecidableEq U] (es : List U) (mask : ℕ) : Finset U :=
  ((es.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst).toFinset

def witnessRows (ps : List (Vertex n × Vertex n)) (w : ℕ) : List (Finset (Sym2 (Vertex n))) :=
  ([0,21,42,63] : List ℕ).map fun shift => selectMask (edgeList ps) ((w >>> shift) % 2097152)

def checkWitness (ps : List (Vertex n × Vertex n)) (w : ℕ) : Bool :=
  let es := (edgeList ps).toFinset
  let rows := witnessRows ps w
  decide (2 * es.card = 3 * (5+n)) &&
    (rows.all fun S => decide (S ⊆ es) &&
      (vertexList n).all fun v => decide (Even (S.filter (v ∈ ·)).card)) &&
    ((edgeList ps).all fun e => rows.any fun S => decide (e ∈ S)) &&
    decide (5*(rows.map Finset.card).sum ≤ 7*es.card)

theorem witness_sound (ps : List (Vertex n × Vertex n)) (w : ℕ) (h : checkWitness ps w) :
    2 * (caseEdges ps).card = 3*(5+n) ∧ GoodRows (caseEdges ps) := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, vertexList_mem, forall_const, edgeList_toFinset] at h
  obtain ⟨⟨⟨size, valid⟩, full⟩, budget⟩ := h
  refine ⟨size, witnessRows ps w, valid, ?_, budget⟩
  intro x hx
  apply full
  rwa [← edgeList_toFinset, List.mem_toFinset] at hx

def scan : List (List (Vertex n × Vertex n)) → List ℕ → Bool
  | [], [] => true
  | ps :: t, w :: u => checkWitness ps w && scan t u
  | _, _ => false

theorem scan_sound (cs : List (List (Vertex n × Vertex n))) (ws : List ℕ) (h : scan cs ws) :
    ∀ ps ∈ cs, 2*(caseEdges ps).card = 3*(5+n) ∧ GoodRows (caseEdges ps) := by
  induction cs generalizing ws with
  | nil => simp
  | cons x t ih =>
    cases ws with
    | nil => simp [scan] at h
    | cons w u =>
      simp only [scan, Bool.and_eq_true] at h
      intro ps hp
      rcases List.mem_cons.mp hp with rfl | hs
      · exact witness_sound _ _ h.1
      · exact ih _ h.2 _ hs

theorem model_of_scan (ws : List ℕ) (h : scan (allMatchings n) ws) : ModelCase n :=
  model_of_census (scan_sound _ _ h)

end TwoRingCover

/-! Checked certificates for the two five-cycles. -/

namespace TwoRingCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def witnesses5 : List ℕ := [50291827447,51164242679,37545343669,51164230395,50895807351,50291827575,50291827447,51164242679,37545343669,38551976629,117505839758798619672607,38551976629,37545343669,117505776642463235047455,37545343669,38551976629,50157609911,50895807415,50895807351,50291827575,50157597627,38551976629,50157609911,50895807415]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem fiveCase : ModelCase 5 := model_of_scan witnesses5 (by decide +kernel)
end TwoRingCover

/-! Checked certificates for cycles of lengths five and seven. -/

namespace TwoRingCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def witnesses7 : List ℕ := [478513565175,476030537207,478513565175,150288460469,476030537207,205514787707,204977965943,475493796727,150288460469,424897801653,476030667639,205514836855,424629366197,475493666551,424897801653,424897931957,475493666551,478513565431,478513565175,476030537207,150288460469,476030536695,428320484021,479587306487,529780567477,150288460469,154516318901,252822318525,424629366197,150288460469,154516318901,428857224053,475493666551,428320353141,478513565431,428857224053,478513565175,150288460469,476030537207,205514787771,150288460469,476030536695,428320484021,479587306487,475359579063,201286978487,201286978487,205514836919,205514836919,479587437495,475359529915,150288460469,154516318901,479587257339,201286978999,201286978999,428320353141,154516318901,201555414455,201555414455,204977965943,475493796727,150288460469,424897801653,476030667639,205514836855,475359399867,150288460469,154516318901,253090753981,475359579063,201286978487,201286978487,205514836919,205514836919,479587437495,475359449015,424897931957,478245130167,154516318901,201286929339,478245130103,154516318901,475493666679,424629366197,475493666551,424897801653,424897931957,424629366197,150288460469,154516318901,428857224053,527566007165,150288460469,154516318901,527565974389,475359449015,424897931957,478245130167,154516318901,478245130103,475493666679,475493666551,478513565431,475493666551,428320353141,478513565431,428857224053,201286978999,201286978999,428320353141,154516318901,201555414455,201555414455,201286929851,478245130103,154516318901,475493666679,478245130103,475493666679]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem sevenCase : ModelCase 7 := model_of_scan witnesses7 (by decide +kernel)
end TwoRingCover

/-! Checked certificates for cycles of lengths five and nine. -/

namespace TwoRingCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def witnesses9 : List ℕ := [
    3004156491511, 3004156491511, 1919476444663, 4100983241719, 4100983241719, 4100984286711, 807281765111, 824260307703, 3005230233335, 3005231278839, 4113129946103, 3005230233335,
    4103131770359, 1921623928311, 2798136571573, 2798136571573, 1919476444663, 4100983241719, 4100983241719, 4100984286711, 601261845173, 824260111099, 2799210313397, 2799211358901,
    4113129946103, 4113129945079, 601261845173, 2799210313397, 4103131770359, 4103130724343, 1921623928311, 1921623731963, 2798136571573, 3013887276919, 2798136571573, 4100447939447,
    4100983241719, 4100983241719, 4100984810359, 3895232277941, 601261845173, 601261845173, 3005230233463, 823991872375, 4113129946103, 1905719651191, 4113129945079, 601261845173,
    3005230233463, 4103131248503, 3897379763637, 1905719651191, 4103130724343, 4103130722295, 823455001463, 823455001463, 3018720160631, 4117424910327, 3894963321781, 3894963321781,
    3894964366773, 601261845173, 3209908825533, 1904645388023, 4100447416055, 1904645385975, 3895233325749, 1904645388023, 3895233325749, 3895232277941, 1904645385975, 601261845173,
    3005230233463, 1700504516021, 3209908825533, 1700505037493, 2799747184053, 1905719129847, 3005230233463, 4103131248503, 2799747184053, 1905719129847, 1921623731707, 1921623928567,
    4117425958647, 823454804859, 4111787769719, 2799210313397, 2799211358901, 822381260151, 4100446371703, 4100446371575, 2799211358901, 1904645909879, 4100447416055, 1904645385975,
    3004157537655, 4112056205047, 4112056204791, 1904645909879, 820233776503, 1904645385975, 4100984810871, 1700504516021, 4100984810871, 1700505037493, 4100983242231, 4100983242231,
    4103132294519, 2799747184053, 1921623928567, 4117425958647, 2799210313397, 3897111850421, 4100446371575, 2799211358901, 4100446894967, 3897380285877, 3897379763893, 3897379763637,
    3897379761589, 3897379763637, 601261845173, 4100983765879, 4100983765879, 4100983242231, 4100983242231, 3898454551221, 2799747184053, 4117424713723, 3013887277943, 4100446894967,
    1904645388023, 1904645911927, 4112056204791, 1904645388023, 815938811255, 807281767799, 4100983765879, 4100983242231, 4100983242231, 3014424148855, 1905719129847, 1905719129847,
    3004156491511, 3004156491511, 1919476444663, 4100983241719, 4100983241719, 4100984286711, 807281765111, 824260307703, 3005230233335, 3005231278839, 4113129946103, 3005230233335,
    4103131770359, 1921623928311, 2798136571573, 2798136571573, 1919476444663, 4100983241719, 4100984286711, 601261845173, 618374605493, 2799210313397, 2799211358901, 4113129945079,
    4113129945079, 601261845173, 2799210313397, 4103131770359, 4103130724343, 4103130724343, 1921623928311, 3911540779701, 2798136571573, 2125362343349, 2798136571573, 1713590742389,
    4100983241719, 1713590742389, 601261845173, 601261845173, 618374605493, 3209908825533, 4113129946103, 4113129945079, 601261845173, 618374605493, 4103131573755, 1715738226037,
    4103130724343, 4103130722295, 1715738226037, 1012496185021, 3207760297405, 4117424910327, 3894963321781, 3894963321781, 3894964366773, 601261845173, 1713591265973, 4100447416055,
    1904645385975, 1713591265973, 1713590742389, 1904645385975, 601261845173, 3907781114805, 3907781114805, 3907781114741, 2799747184053, 4113129945079, 601261845173, 618374605493,
    1921623928567, 2799747184053, 4103130724343, 4103130722295, 618374605493, 1921623928567, 4117425958647, 3912076602805, 3912077126517, 4117424910327, 18240514549968208297721887, 2799210313397,
    2799211358901, 4317943150005, 618374605493, 4100446371575, 2799211358901, 3907244242805, 4100447416055, 1904645385975, 618374605493, 4112056205047, 4112056204791, 3207760296893,
    1904645385975, 3907781114805, 3907781114805, 3907781114741, 4100983242231, 3907781637557, 601261845173, 1717348838261, 1921623928567, 2799747184053, 1716811967349, 1921623928567,
    4117425958647, 1716811967349, 2799210313397, 3897111850421, 4100446371575, 2799211358901, 2798136571573, 4100447219451, 618374605493, 4112056205047, 4112056204791, 2124825079677,
    601261845173, 618374605493, 4100984090107, 4100983242231, 4100983241719, 601261845173, 1717348838261, 3207761341885, 2799747184053, 4113129946103, 3914224086453, 1716811967349,
    18259399408717268078559263, 1715738226037, 1904645388023, 4112056204791, 4112056204791, 1904645388023, 4112057251575, 618374605493, 3912077127029, 4100983242231, 4100983242231, 4100983241719,
    3912077126517, 4113130993399, 1905719129847, 4113129946103, 1905719129847, 1716811967349, 2798136571573, 2798136571573, 1919476444663, 4100983241719, 4100983241719, 4100984286711,
    601261845173, 15520377412666633555542047, 2799210313397, 2799211358901, 4113129946103, 4113129945079, 601261845173, 2799210313397, 4103131770359, 4103130724343, 1921623928311, 3018719964603,
    2798136571573, 2798136571573, 1919476444663, 4100983241719, 4100984286711, 601261845173, 618374605493, 2799210313397, 2799211358901, 4113129945079, 4113129945079, 601261845173,
    2799210313397, 4103131770359, 4103130724343, 4103130724343, 1921623928311, 3911540779701, 3003753838519, 4100313721783, 3003753838519, 1713590742389, 4100983241719, 3895367019893,
    806879112119, 806879112119, 823991872439, 3005096015799, 3005097061303, 4113129945079, 806879112119, 806879112119, 823991872439, 3005096015799, 3005097061303, 4103130724343,
    4103130722295, 4103130722295, 1715738226037, 4117426482103, 4117426482103, 1919208532919, 4117424910327, 4117424910327, 3003753838519, 1904511495611, 4100312480699, 601261845173,
    3003753838519, 1713590742389, 601261845173, 3895365974773, 3895367019893, 601261845173, 601261845173, 618374605493, 618374605493, 3005096015799, 3005096864699, 4113129945079,
    601261845173, 618374605493, 3005096015799, 3005096864699, 4103130724343, 4103130722295, 618374605493, 1921623731707, 4117426285499, 4306601360253, 1921355820475, 4117424910327,
    4100312154039, 2799210313397, 3003754884535, 1904511692215, 3001607400887, 601261845173, 4111787769783, 2799210313397, 3003754884535, 3907244242805, 3001607400887, 601261845173,
    618374605493, 3004023319991, 3004023319991, 3001875836343, 601261845173, 601261845173, 618374605493, 618374605493, 1919476968887, 4100983242231, 3001875836343, 601261845173,
    618374605493, 3898587199349, 3898587199349, 3898587199221, 3004023319991, 4103130722295, 618374605493, 1921624452535, 1921356017079, 1919208533431, 1716811967349, 4117424910327,
    2799210313397, 2799211358901, 3001606355895, 2799210313397, 2799211358901, 2798136571573, 3001606355895, 618374605493, 3897514503541, 3897514503541, 3897513457397, 3897513455349,
    3897513455349, 3014424148919, 4100984090107, 4100983242231, 4100983241719, 601261845173, 3014424148919, 3898587199349, 3898587199349, 3898587199221, 3898588244853, 601261845173,
    1716812491445, 4117424713723, 1716811967349, 4117424713723, 4100312677303, 3001606355895, 1715738226037, 3001606355895, 4112056204791, 3004023322039, 4112057775543, 3004023322039,
    4112057775543, 1713590742389, 3014424148919, 807147550135, 4100983242231, 4100983242231, 4100983241719, 1914913568183, 3014424148919, 807147550135, 806879114679, 806879114679,
    4113129946103, 4113129945079, 806879114679, 806879114679, 3004023322039, 4103130724343, 2798136571573, 3013887276919, 2798136571573, 4100447939447, 4100983241719, 4100983241719,
    4100984810359, 3895232277941, 601261845173, 601261845173, 3005230233463, 823991872375, 4113129946103, 1905719651191, 4113129945079, 601261845173, 3005230233463, 4103131248503,
    3897379763637, 1905719651191, 4103130724343, 4103130722295, 823455001463, 823455001463, 3018720160631, 4117424910327, 2798136571573, 4100311957435, 2798136571573, 1713590742389,
    4100983241719, 1713590742389, 601261845173, 601261845173, 618374605493, 3005095819195, 4113129946103, 4113129945079, 601261845173, 618374605493, 3005095819195, 1715738226037,
    4103130724343, 4103130722295, 1715738226037, 3210177263293, 3208028732861, 4117424910327, 3003753838519, 4100313721783, 3003753838519, 1713590742389, 4100983241719, 3895367019893,
    806879112119, 806879112119, 823991872439, 3005096015799, 3005097061303, 4113129945079, 806879112119, 806879112119, 823991872439, 3005096015799, 3005097061303, 4103130724343,
    4103130722295, 4103130722295, 1715738226037, 4117426482103, 4117426482103, 1919208532919, 4117424910327, 4117424910327, 3003753838519, 3895233325749, 3895233325749, 4100312674231,
    601261845173, 3003753836471, 3003753838519, 1918671138679, 601261845173, 3003753836471, 3895365974773, 4100447416183, 601261845173, 601261845173, 618374605493, 618374605493,
    3005096015799, 2800016665269, 618374605493, 3020866596791, 3005096015799, 4103131770743, 618374605493, 3020866596791, 3912346086069, 4117425434551, 1921355493239, 3912346086069,
    4100312154039, 3003753641915, 3003753641915, 2110799329021, 3001606159291, 601261845173, 4111787769783, 4111787769719, 3003753641915, 1918671138679, 601261845173, 618374605493,
    4100446371703, 18239331461378680540889119, 4100447416183, 601261845173, 601261845173, 618374605493, 618374605493, 2800015619509, 2800016665269, 618374605493, 2800015619509, 4103131770743,
    618374605493, 2110799329021, 1921355493239, 3210177263037, 4100312154039, 3897379763893, 4100312677303, 3897379761589, 3001606355895, 601261845173, 4111787769783, 4111787769719,
    1715738226037, 3001606355895, 601261845173, 618374605493, 4100446371703, 3897514503541, 3897513457397, 3897513455349, 3897513455349, 3014424148919, 618374605493, 2800015619509,
    2800016665269, 3014424148919, 2800015619509, 2800016665269, 618374605493, 3914492521909, 3914491997941, 3914491997941, 4100312677303, 3003753639867, 3001606355895, 15502073617630196916027423,
    1715738226037, 1914376174455, 3001606355895, 1914376173431, 1715738226037, 4100447419255, 4100447219579, 4100447419255, 1914376173431, 1713590742389, 3014424148919, 618374605493,
    3912346086069, 4100984290167, 3912346086069, 4100984290167, 3014424148919, 1905719129975, 806878915515, 1914913045367, 618374605493, 1905719129975, 4103131772791, 3914491997941,
    3894963321781, 3894963321781, 3894964366773, 601261845173, 822381063867, 1904645388023, 4100447416055, 1904645385975, 3895233325749, 1904645388023, 3895233325749, 3895232277941,
    1904645385975, 601261845173, 3005230233463, 1700504516021, 4113130272699, 1700505037493, 2799747184053, 1905719129847, 3005230233463, 4103131248503, 2799747184053, 1905719129847,
    15539262271415693336379423, 1921623928567, 4117425958647, 3020866400187, 3894963321781, 3894963321781, 3894964366773, 601261845173, 1713591265973, 4100447416055, 1904645385975, 1713591265973,
    1713590742389, 1904645385975, 601261845173, 3907781114805, 3907781114805, 3907781114741, 2799747184053, 4113129945079, 601261845173, 618374605493, 1921623928567, 2799747184053,
    4103130724343, 4103130722295, 618374605493, 1921623928567, 4117425958647, 3912076602805, 3912077126517, 4117424910327, 3003753838519, 1904511495867, 4307137706877, 601261845173,
    3003753838519, 1713590742389, 601261845173, 3895365974773, 3895367019893, 601261845173, 601261845173, 618374605493, 618374605493, 3005096015799, 17185430429670072930795551, 4113129945079,
    601261845173, 618374605493, 3005096015799, 4103131574139, 4103130724343, 4103130722295, 618374605493, 1921623731963, 1921355296635, 4307138231165, 1921355296635, 4117424910327,
    3003753838519, 3895233325749, 3895233325749, 4100312674231, 601261845173, 3003753836471, 3003753838519, 1918671138679, 601261845173, 3003753836471, 3895365974773, 4100447416183,
    601261845173, 601261845173, 618374605493, 618374605493, 3005096015799, 2800016665269, 618374605493, 3020866596791, 3005096015799, 4103131770743, 618374605493, 3020866596791,
    3912346086069, 4117425434551, 1921355493239, 3912346086069, 4100312154039, 4100312154039, 4100313722551, 1904511692471, 2799747184053, 4100313722551, 4111787769783, 4111787769783,
    4111787769719, 2799747184053, 1918671138679, 805268500151, 822381260471, 822381260471, 4100446371703, 4100446371575, 4100447416183, 805268500151, 822381260471, 822381260471,
    2800015619509, 3004023320247, 2800015619509, 4103131770743, 4117426482871, 1921355493239, 4100312154039, 4307138227709, 2799747184053, 4100312477627, 4111787769783, 4111787769719,
    2799747184053, 1918670942075, 601261845173, 618374605493, 4100446371703, 4100446371575, 4100447219579, 601261845173, 618374605493, 618374605493, 2800015619509, 2800016665269,
    2800015619509, 3899125115765, 4117424713723, 1717348838261, 4100312154039, 1904511694519, 806342244023, 806342244023, 4111787769783, 4111787769719, 806342244023, 806342244023,
    805268502199, 1914376173431, 618374605493, 4100446371703, 4100446371575, 4100446371575, 805268502199, 1914376173431, 618374605493, 618374605493, 4112057775799, 3004023322295,
    4112056205047, 3004023322295, 1905719129975, 1717348838261, 1905719129975, 4103131772791, 4111787769719, 2799210313397, 2799211358901, 822381260151, 4100446371703, 4100446371575,
    2799211358901, 1904645909879, 4100447416055, 1904645385975, 3004157537655, 4112056205047, 4112056204791, 1904645909879, 820233776503, 1904645385975, 4100984810871, 1700504516021,
    4100984810871, 1700505037493, 4100983242231, 4100983242231, 4103132294519, 2799747184053, 1921623928567, 4117425958647, 4100311957435, 2799210313397, 2799211358901, 4100311957435,
    618374605493, 4100446371575, 2799211358901, 3907244242805, 4100447416055, 1904645385975, 618374605493, 4112056205047, 4112056204791, 3001874595259, 1904645385975, 3907781114805,
    3907781114805, 3907781114741, 4100983242231, 3907781637557, 601261845173, 1717348838261, 1921623928567, 2799747184053, 1716811967349, 1921623928567, 4117425958647, 1716811967349,
    4100312154039, 2799210313397, 3003754884535, 1904511692215, 3001607400887, 601261845173, 4111787769783, 2799210313397, 3003754884535, 3907244242805, 3001607400887, 601261845173,
    618374605493, 3004023319991, 3004023319991, 3001875836343, 601261845173, 601261845173, 618374605493, 618374605493, 1919476968887, 4100983242231, 3001875836343, 601261845173,
    618374605493, 3898587199349, 3898587199349, 3898587199221, 3004023319991, 4103130722295, 618374605493, 1921624452535, 1921356017079, 1919208533431, 1716811967349, 4117424910327,
    4100312154039, 3003754687931, 4100313525947, 2111873070845, 3001606159803, 601261845173, 4111787769783, 4111787769719, 1918671466171, 1918671138679, 601261845173, 618374605493,
    4100446371703, 4100446174971, 4100447416183, 601261845173, 601261845173, 618374605493, 618374605493, 2800015619509, 2800016665269, 618374605493, 2800015619509, 4103131770743,
    618374605493, 2111873070845, 1921355493239, 1013033055677, 4100312154039, 4100312154039, 4100313722551, 1904511692471, 2799747184053, 4100313722551, 4111787769783, 4111787769783,
    4111787769719, 2799747184053, 1918671138679, 805268500151, 822381260471, 822381260471, 4100446371703, 4100446371575, 4100447416183, 805268500151, 822381260471, 822381260471,
    2800015619509, 3004023320247, 2800015619509, 4103131770743, 4117426482871, 1921355493239, 3898454551221, 3001606356407, 4111787769719, 4111787769719, 3001606356407, 1716811967349,
    618374605493, 4100446371703, 4100446371703, 4100446371575, 3898588244853, 601261845173, 618374605493, 3001874791863, 2800016665269, 3001874791863, 3899125115765, 1717348838261,
    3001607204283, 3001606356407, 4111787769719, 3001606356407, 1716811967349, 618374605493, 4100446371703, 4100446371575, 4100446371575, 1716811967349, 16389600293141861684477983, 618374605493,
    3001874791863, 4112056205047, 4112056205047, 3001874791863, 1717348838261, 1717348838261, 2799210313397, 3897111850421, 4100446371575, 2799211358901, 4100446894967, 3897380285877,
    3897379763893, 3897379763637, 3897379761589, 3897379763637, 601261845173, 4100983765879, 4100983765879, 4100983242231, 4100983242231, 3898454551221, 2799747184053, 18222210754931771658207263,
    2799210313397, 3897111850421, 4100446371575, 2799211358901, 2798136571573, 4100446175099, 618374605493, 4112056205047, 4112056204791, 3001874595259, 601261845173, 618374605493,
    3211249956797, 4100983242231, 4100983241719, 601261845173, 1717348838261, 4113130273723, 2799747184053, 4113129946103, 3914224086453, 1716811967349, 2799210313397, 2799211358901,
    3001606355895, 2799210313397, 2799211358901, 2798136571573, 3001606355895, 618374605493, 3897514503541, 3897514503541, 3897513457397, 3897513455349, 3897513455349, 3014424148919,
    2127777869565, 4100983242231, 4100983241719, 601261845173, 3014424148919, 3898587199349, 3898587199349, 3898587199221, 3898588244853, 601261845173, 1716812491445, 4309286104437,
    1716811967349, 16389601302013667845341215, 4100312154039, 3897379763893, 4100312677303, 3897379761589, 3001606355895, 601261845173, 4111787769783, 4111787769719, 1715738226037, 3001606355895,
    601261845173, 618374605493, 4100446371703, 3897514503541, 3897513457397, 3897513455349, 3897513455349, 3014424148919, 618374605493, 2800015619509, 2800016665269, 3014424148919,
    2800015619509, 2800016665269, 618374605493, 3914492521909, 3914491997941, 3914491997941, 4100312154039, 4309285711357, 2799747184053, 2111873592189, 4111787769783, 4111787769719,
    2799747184053, 4111788096955, 601261845173, 618374605493, 4100446371703, 4100446371575, 3210177260989, 601261845173, 618374605493, 618374605493, 2800015619509, 2800016665269,
    2800015619509, 3899125115765, 2111873461109, 1717348838261, 3898454551221, 3001606356407, 4111787769719, 4111787769719, 3001606356407, 1716811967349, 618374605493, 4100446371703,
    4100446371703, 4100446371575, 3898588244853, 601261845173, 618374605493, 3001874791863, 2800016665269, 3001874791863, 3899125115765, 1717348838261, 3001606356407, 3001606356407,
    1914376174455, 4100446371575, 4100446371575, 4100447419255, 803121019575, 815938812599, 3001874791863, 3001875839671, 4112056205047, 3001874791863, 4100984290167, 1914913045367,
    3013887277943, 4100446894967, 1904645388023, 1904645911927, 4112056204791, 1904645388023, 815938811255, 807281767799, 4100983765879, 4100983242231, 4100983242231, 3014424148855,
    1905719129847, 1905719129847, 4100311957435, 1715738226037, 1904645388023, 4112056204791, 4112056204791, 1904645388023, 4112057251575, 618374605493, 3912077127029, 4100983242231,
    4100983242231, 4100983241719, 3912077126517, 4113130993399, 1905719129847, 4113129946103, 1905719129847, 1716811967349, 4100312677303, 3001606355895, 1715738226037, 3001606355895,
    4112056204791, 3004023322039, 4112057775543, 3004023322039, 4112057775543, 1713590742389, 3014424148919, 807147550135, 4100983242231, 4100983242231, 4100983241719, 1914913568183,
    3014424148919, 807147550135, 806879114679, 806879114679, 4113129946103, 4113129945079, 806879114679, 806879114679, 3004023322039, 4103130724343, 4100312677303, 806342047419,
    3001606355895, 3001606159803, 1715738226037, 1914376174455, 3001606355895, 1914376173431, 1715738226037, 4100447419255, 4100446174971, 4100447419255, 1914376173431, 1713590742389,
    3014424148919, 618374605493, 3912346086069, 4100984290167, 3912346086069, 4100984290167, 3014424148919, 1905719129975, 806878918075, 1914913045367, 618374605493, 1905719129975,
    4103131772791, 3914491997941, 4100312154039, 1904511694519, 806342244023, 806342244023, 4111787769783, 4111787769719, 806342244023, 806342244023, 805268502199, 1914376173431,
    618374605493, 4100446371703, 4100446371575, 4100446371575, 805268502199, 1914376173431, 618374605493, 618374605493, 4112057775799, 3004023322295, 4112056205047, 3004023322295,
    1905719129975, 1717348838261, 1905719129975, 4103131772791, 3001606159291, 3001606356407, 4111787769719, 3001606356407, 1716811967349, 618374605493, 4100446371703, 4100446371575,
    4100446371575, 1716811967349, 803120822971, 618374605493, 3001874791863, 4112056205047, 4112056205047, 3001874791863, 1717348838261, 1717348838261, 3001606356407, 3001606356407,
    1914376174455, 4100446371575, 4100446371575, 4100447419255, 803121019575, 815938812599, 3001874791863, 3001875839671, 4112056205047, 3001874791863, 4100984290167, 1914913045367]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem nineCase : ModelCase 9 := model_of_scan witnesses9 (by decide +kernel)
end TwoRingCover

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 :=
  TwoRingCover.host_of_cases TwoRingCover.fiveCase TwoRingCover.sevenCase TwoRingCover.nineCase
