import OMAReductions.R_SnakeInBox_coil_small_dimensions_R2

-- Step SnakeInBox.coil_small_dimensions.R2.H1: hypothesis H1 of reduction SnakeInBox.coil_small_dimensions.R2
-- Credit: @ksepehr
-- H1 := ∀ k : ℕ, k < 9 →     ([0, 0, 4, 6, 8, 14, 26, 48, 96] : List ℕ).getD k 0 ≤ LongestCoilInTheBox k

/-!
Certify the lower bounds by cutting each cycle at the empty vertex.
A generic closing lemma recovers the cycle from the induced path and two
endpoint tests. The witness masks come from the first coil reduction by
@skhakim. The induced path verifier comes from the first snake reduction,
which credits @Deldor14 and @dk8827.
-/

open SimpleGraph Finset symmDiff SnakeInBox

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L46-L51 (via LTS Wiki)
private theorem cube_adj {n : ℕ} (a b : Finset (Fin n)) :
    (SnakeInBox.Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  rw [SnakeInBox.Hypercube, SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L105-L144 (via LTS Wiki)
private lemma realize {V : Type*} [DecidableEq V] (G : SimpleGraph V) (adj : V → V → Bool)
    (ha : ∀ u v, adj u v = true ↔ G.Adj u v) (check : List V → V → Bool)
    (step : ∀ u v zs, check (v::zs) u =
      ((adj u v && zs.all (fun z => z != u && !(adj u z))) && check zs v))
    (xs : List V) (u : V)
    (hc : check xs u = true) :
    ∃ v, ∃ p : G.Walk u v, p.support = u::xs ∧ p.IsPath ∧ p.toSubgraph.IsInduced := by
  induction xs generalizing u with
  | nil =>
    refine ⟨u,.nil,rfl,Walk.IsPath.nil,?_⟩
    intro x hx y hy hxy
    simp only [Walk.mem_verts_toSubgraph,Walk.support_nil,List.mem_singleton] at hx hy
    exact (hxy.ne (hx.trans hy.symm)).elim
  | cons v xs ih =>
    simp only [step,Bool.and_eq_true] at hc
    obtain ⟨w,p,hs,hp,hi⟩ := ih v hc.2
    have huv := (ha u v).mp hc.1.1
    have none (z : V) (hz : z ∈ xs) : z ≠ u ∧ ¬G.Adj u z := by
      have H := List.all_eq_true.mp hc.1.2 z hz
      have H' : z ≠ u ∧ adj u z = false := by simpa using H
      exact ⟨H'.1,fun hadj => Bool.noConfusion (H'.2.symm.trans ((ha u z).mpr hadj))⟩
    refine ⟨w,.cons huv p,by simp [hs],hp.cons ?_,?_⟩
    · rw [hs,List.mem_cons]
      rintro (h|h)
      · exact huv.ne h
      · exact (none _ h).1 rfl
    · intro x hx y hy hxy
      rw [Walk.mem_verts_toSubgraph] at hx hy
      simp only [Walk.support_cons,List.mem_cons] at hx hy
      change (G.subgraphOfAdj huv ⊔ p.toSubgraph).Adj x y
      have unique (z : V) (hz : z ∈ p.support) (hadj : G.Adj u z) : z = v := by
        rw [hs,List.mem_cons] at hz
        exact hz.elim id fun h => ((none _ h).2 hadj).elim
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy.ne rfl).elim
      · rw [unique _ hy hxy]
        exact Or.inl (subgraphOfAdj_adj_self huv)
      · rw [unique _ hx hxy.symm]
        exact Or.inl (subgraphOfAdj_adj_self huv).symm
      · exact Or.inr (hi (p.mem_verts_toSubgraph.mpr hx) (p.mem_verts_toSubgraph.mpr hy) hxy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L93-L102 (via LTS Wiki)
private lemma coil_bddAbove (n : ℕ) :
    BddAbove {k | ∃ S : Subgraph (Hypercube n), IsCoilInGraphOfLength (Hypercube n) S k} := by
  refine ⟨2 ^ n, ?_⟩
  rintro k ⟨S, _, u, P, hCyc, _, rfl⟩
  have h1 : P.support.tail.length ≤ Fintype.card (Finset (Fin n)) :=
    hCyc.support_nodup.length_le_card
  have h2 : P.support.tail.length = P.length := by
    rw [List.length_tail, Walk.length_support]; omega
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  omega

/-- Closing a chordless path through a new vertex whose only neighbors on
the path are its endpoints gives a chordless cycle. -/
private lemma closePath {V : Type*} {G : SimpleGraph V} {a b z : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    (len : 0 < p.length) (za : G.Adj z a) (zb : G.Adj z b)
    (fresh : z ∉ p.support)
    (ends : ∀ x ∈ p.support, G.Adj z x → x = a ∨ x = b) :
    ∃ q : G.Walk z z, q.IsCycle ∧ q.toSubgraph.IsInduced ∧ q.length = p.length + 2 := by
  let q : G.Walk z z := .cons za (p.concat zb.symm)
  have ql : q.length = p.length + 2 := by simp [q, Walk.length_concat]
  refine ⟨q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, ?_, ql⟩
  · rw [Walk.isPath_def, Walk.support_tail_of_not_nil q (by simp [q])]
    rw [show q.support = z :: (p.concat zb.symm).support from rfl, List.tail_cons]
    exact (hp.concat fresh zb.symm).support_nodup
  · have vertices (x : V) : x ∈ q.toSubgraph.verts ↔ x = z ∨ x ∈ p.support := by
      rw [Walk.mem_verts_toSubgraph]
      simp [q, Walk.support_concat, or_comm]
    have edges : q.toSubgraph =
        G.subgraphOfAdj za ⊔ (p.toSubgraph ⊔ G.subgraphOfAdj zb.symm) := by
      unfold q
      rw [Walk.toSubgraph, Walk.concat_eq_append, Walk.toSubgraph_append,
        Walk.toSubgraph_cons_nil_eq_subgraphOfAdj]
    have incident (x : V) (h : x ∈ p.support) (e : G.Adj z x) :
        q.toSubgraph.Adj z x := by
      rw [edges, Subgraph.sup_adj, Subgraph.sup_adj]
      rcases ends x h e with rfl | rfl
      · exact Or.inl (subgraphOfAdj_adj_self za)
      · exact Or.inr (Or.inr (subgraphOfAdj_adj_self zb.symm).symm)
    intro x hx y hy hxy
    rw [vertices] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy.ne rfl).elim
    · exact incident y hy hxy
    · exact (incident x hx hxy.symm).symm
    · rw [edges, Subgraph.sup_adj, Subgraph.sup_adj]
      exact Or.inr (Or.inl (hi (p.mem_verts_toSubgraph.mpr hx) (p.mem_verts_toSubgraph.mpr hy) hxy))

/-- Delete the empty set from the certificate. The surviving path must be
induced, with singleton endpoints and all interior vertices of size ≥ 2. -/
private lemma coilFromPath (n : ℕ) (a b : Finset (Fin n)) (xs : List (Finset (Fin n))) :
    let adj (x y : Finset (Fin n)) := decide ((x ∆ y).card = 1)
    let check : List (Finset (Fin n)) → Finset (Fin n) → Bool := List.rec (fun _ => true)
      (fun v zs prev u => (adj u v && zs.all (fun z => z != u && !(adj u z))) && prev v)
    a.card = 1 ∧ b.card = 1 ∧ xs.all (fun x => decide (2 ≤ x.card)) = true ∧
    check (xs ++ [b]) a = true → xs.length + 3 ≤ LongestCoilInTheBox n := by
  intro adj check cert
  obtain ⟨ha,hb,hc,hd⟩ := cert
  obtain ⟨v,p,hs,hp,hi⟩ := realize (Hypercube n) adj
    (fun x y => by simp [adj,cube_adj]) check (fun _ _ _ => rfl) (xs ++ [b]) a hd
  have hv : v = b := by
    have hh : p.support.getLast? = some v := by
      rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]
    rw [hs, ← List.cons_append, List.getLast?_concat] at hh
    simpa using hh.symm
  subst v
  have plen := congrArg List.length hs
  simp only [Walk.length_support, List.length_cons, List.length_append, List.length_nil] at plen
  have bound (x : Finset (Fin n)) (hx : x ∈ xs) : 2 ≤ x.card :=
    of_decide_eq_true (List.all_eq_true.mp hc x hx)
  have empty (x : Finset (Fin n)) : ∅ ∆ x = x := bot_symmDiff _
  have za : (Hypercube n).Adj ∅ a := (cube_adj _ _).mpr (by simpa [empty] using ha)
  have zb : (Hypercube n).Adj ∅ b := (cube_adj _ _).mpr (by simpa [empty] using hb)
  have fresh : ∅ ∉ p.support := by
    rw [hs]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact za.ne h
    · simpa using bound _ h
    · exact zb.ne h
  have ends : ∀ x ∈ p.support, (Hypercube n).Adj ∅ x → x = a ∨ x = b := by
    intro x hx he
    rw [hs] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · exact Or.inl h
    · have h1 : x.card = 1 := by simpa only [empty] using (cube_adj _ _).mp he
      exact (by have := bound x h; omega)
    · exact Or.inr h
  obtain ⟨q,hq,hind,hlen⟩ := closePath p hp hi (by omega) za zb fresh ends
  apply le_csSup (coil_bddAbove n)
  exact ⟨q.toSubgraph,hind,∅,q,hq,rfl,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L895-L896 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle2 : 4 ≤ LongestCoilInTheBox 2 :=
  coilFromPath 2 {0} {1}
    [{0,1}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L898-L899 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle3 : 6 ≤ LongestCoilInTheBox 3 :=
  coilFromPath 3 {0} {2}
    [{0,1}, {0,1,2}, {1,2}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L901-L902 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle4 : 8 ≤ LongestCoilInTheBox 4 :=
  coilFromPath 4 {0} {3}
    [{0,1}, {0,1,2}, {0,1,2,3}, {1,2,3}, {2,3}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L904-L908 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle5 : 14 ≤ LongestCoilInTheBox 5 :=
  coilFromPath 5 {0} {1}
    [{0,3}, {0,3,4}, {0,1,3,4}, {0,1,2,3,4}, {0,1,2,4}, {0,2,4}, {2,4},
     {2,3,4}, {2,3}, {1,2,3}, {1,3}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L910-L915 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle6 : 26 ≤ LongestCoilInTheBox 6 :=
  coilFromPath 6 {0} {1}
    [{0,3}, {0,2,3}, {0,2,3,5}, {0,2,5}, {2,5}, {2,4,5}, {2,4},
     {2,3,4}, {3,4}, {3,4,5}, {0,3,4,5}, {0,4,5}, {0,1,4,5}, {0,1,5},
     {0,1,3,5}, {1,3,5}, {1,2,3,5}, {1,2,3,4,5}, {0,1,2,3,4,5}, {0,1,2,3,4}, {0,1,2,4},
     {0,1,2}, {1,2}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L917-L924 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle7 : 48 ≤ LongestCoilInTheBox 7 :=
  coilFromPath 7 {0} {2}
    [{0,6}, {0,3,6}, {3,6}, {3,5,6}, {3,5}, {1,3,5}, {1,3},
     {0,1,3}, {0,1,2,3}, {0,2,3}, {0,2,3,5}, {0,2,3,5,6}, {0,1,2,3,5,6}, {0,1,3,5,6},
     {0,1,5,6}, {0,1,5}, {0,1,2,5}, {0,1,2,4,5}, {0,1,2,3,4,5}, {0,1,3,4,5}, {0,3,4,5},
     {0,3,4}, {3,4}, {2,3,4}, {2,3,4,5}, {2,3,4,5,6}, {1,2,3,4,5,6}, {1,3,4,5,6},
     {1,3,4,6}, {0,1,3,4,6}, {0,1,2,3,4,6}, {0,2,3,4,6}, {0,2,4,6}, {0,2,4,5,6}, {0,4,5,6},
     {4,5,6}, {4,5}, {1,4,5}, {1,4}, {1,2,4}, {1,2,4,6}, {1,2,6},
     {1,2,5,6}, {2,5,6}, {2,5}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.coil_small_dimensions.R1.lean#L926-L935 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma cycle8 : 96 ≤ LongestCoilInTheBox 8 :=
  coilFromPath 8 {5} {2}
    [{0,5}, {0,1,5}, {0,1,2,5}, {0,1,2,3,5}, {1,2,3,5}, {1,3,5}, {1,3,4,5},
     {3,4,5}, {0,3,4,5}, {0,2,3,4,5}, {0,2,4,5}, {2,4,5}, {1,2,4,5}, {1,2,4},
     {1,2,4,6}, {2,4,6}, {0,2,4,6}, {0,2,3,4,6}, {0,3,4,6}, {3,4,6}, {3,6},
     {1,3,6}, {1,2,3,6}, {0,1,2,3,6}, {0,1,2,6}, {0,1,6}, {0,6}, {0,6,7},
     {0,3,6,7}, {0,2,3,6,7}, {2,3,6,7}, {2,6,7}, {1,2,6,7}, {1,6,7}, {1,4,6,7},
     {1,3,4,6,7}, {0,1,3,4,6,7}, {0,1,2,3,4,6,7}, {0,1,2,4,6,7}, {0,1,2,4,5,6,7}, {0,1,2,5,6,7}, {0,1,2,3,5,6,7},
     {1,2,3,5,6,7}, {1,3,5,6,7}, {3,5,6,7}, {3,4,5,6,7}, {2,3,4,5,6,7}, {2,3,4,5,6}, {1,2,3,4,5,6},
     {0,1,2,3,4,5,6}, {0,1,3,4,5,6}, {0,1,3,5,6}, {0,3,5,6}, {0,2,3,5,6}, {0,2,5,6}, {2,5,6},
     {1,2,5,6}, {1,5,6}, {1,4,5,6}, {4,5,6}, {0,4,5,6}, {0,4,5,6,7}, {0,4,5,7},
     {4,5,7}, {1,4,5,7}, {1,5,7}, {1,2,5,7}, {2,5,7}, {2,3,5,7}, {0,2,3,5,7},
     {0,3,5,7}, {0,1,3,5,7}, {0,1,3,4,5,7}, {0,1,2,3,4,5,7}, {1,2,3,4,5,7}, {1,2,3,4,7}, {1,2,3,7},
     {1,3,7}, {3,7}, {3,4,7}, {0,3,4,7}, {0,2,3,4,7}, {0,2,4,7}, {0,2,7},
     {0,1,2,7}, {0,1,7}, {0,1,4,7}, {0,1,4}, {0,1,3,4}, {0,1,3}, {0,3},
     {0,2,3}, {2,3}] (by decide +kernel)

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R2.H1 := by
  intro k hk
  interval_cases k
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact cycle2
  · exact cycle3
  · exact cycle4
  · exact cycle5
  · exact cycle6
  · exact cycle7
  · exact cycle8
