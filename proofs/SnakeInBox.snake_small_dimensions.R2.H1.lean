import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2

-- Step SnakeInBox.snake_small_dimensions.R2.H1: hypothesis H1 of reduction SnakeInBox.snake_small_dimensions.R2
-- Credit: @ksepehr
-- H1 := ∀ k : ℕ, k < 9 →     ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0 ≤ LongestSnakeInTheBox k

/-!
Combine the separate dimension witnesses from the first decomposition under
the uniform lower-bound statement in the second. Only the induced-path
certificates are needed here. The transition data are due to Davies, Potter
and Carlson (https://minortriad.com/snake/). The original R1 development
credits @Deldor14 for walk realization and @dk8827 for induced paths.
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L147-L161 (via LTS Wiki)
private lemma lower (n : ℕ) (xs : List (Finset (Fin n))) :
    let adj (a b : Finset (Fin n)) := decide ((a ∆ b).card = 1)
    let check : List (Finset (Fin n)) → Finset (Fin n) → Bool := List.rec (fun _ => true)
      (fun v zs prev u => (adj u v && zs.all (fun z => z != u && !(adj u z))) && prev v)
    check xs ∅ = true → xs.length ≤ LongestSnakeInTheBox n := by
  intro adj check cert
  obtain ⟨v,p,hs,hp,hi⟩ := realize (Hypercube n) adj
    (fun x y => by simp [adj,cube_adj]) check (fun _ _ _ => rfl) xs ∅ cert
  have hlen := congrArg List.length hs
  rw [Walk.length_support, List.length_cons] at hlen
  apply le_csSup (s := {k | ∃ S, IsSnakeInGraphOfLength (Hypercube n) S k})
  · refine ⟨Fintype.card (Finset (Fin n)),?_⟩
    rintro k ⟨S,_,a,b,q,hq,_,rfl⟩
    exact hq.length_lt.le
  · exact ⟨p.toSubgraph,hi,∅,v,p,hp,rfl,Nat.succ.inj hlen⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L163-L166 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low1 : 1 ≤ LongestSnakeInTheBox 1 :=
  lower 1 [{0}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L173-L176 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low2 : 2 ≤ LongestSnakeInTheBox 2 :=
  lower 2 [{0}, {0,1}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L183-L186 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low3 : 4 ≤ LongestSnakeInTheBox 3 :=
  lower 3 [{0}, {0,1}, {0,1,2}, {1,2}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L193-L196 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low4 : 7 ≤ LongestSnakeInTheBox 4 :=
  lower 4 [{0}, {0,1}, {0,1,2}, {1,2}, {1,2,3}, {2,3}, {0,2,3}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L203-L206 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low5 : 13 ≤ LongestSnakeInTheBox 5 :=
  lower 5 [{0}, {0,1}, {0,1,2}, {0,1,2,3}, {1,2,3}, {1,3}, {1,3,4}, {1,4}, {1,2,4}, {2,4}, {2,3,4}, {0,2,3,4}, {0,3,4}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L213-L216 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low6 : 26 ≤ LongestSnakeInTheBox 6 :=
  lower 6 [{0}, {0,1}, {0,1,2}, {0,1,2,3}, {0,2,3}, {2,3}, {2,3,4}, {2,4}, {0,2,4}, {0,2,4,5}, {0,2,5}, {2,5}, {1,2,5}, {1,2,3,5}, {1,2,3,4,5}, {0,1,2,3,4,5}, {0,1,3,4,5}, {0,1,3,5}, {0,3,5}, {3,5}, {3,4,5}, {4,5}, {1,4,5}, {1,4}, {1,3,4}, {1,3}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L218-L221 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low7 : 50 ≤ LongestSnakeInTheBox 7 :=
  lower 7 [{0}, {0,1}, {0,1,2}, {1,2}, {1,2,3}, {2,3}, {0,2,3}, {0,2,3,4}, {0,3,4}, {0,1,3,4}, {1,3,4}, {1,4}, {1,4,5}, {0,1,4,5}, {0,4,5}, {0,2,4,5}, {0,2,5}, {2,5}, {2,5,6}, {2,6}, {0,2,6}, {0,2,4,6}, {0,4,6}, {4,6}, {3,4,6}, {3,6}, {0,3,6}, {0,1,3,6}, {0,1,2,3,6}, {0,1,2,3,4,6}, {1,2,3,4,6}, {1,2,4,6}, {1,2,4,5,6}, {0,1,2,4,5,6}, {0,1,2,5,6}, {0,1,5,6}, {1,5,6}, {1,3,5,6}, {1,3,4,5,6}, {0,1,3,4,5,6}, {0,3,4,5,6}, {0,2,3,4,5,6}, {2,3,4,5,6}, {2,3,4,5}, {3,4,5}, {3,5}, {0,3,5}, {0,1,3,5}, {0,1,2,3,5}, {0,1,2,3,4,5}] (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/SnakeInBox.snake_small_dimensions.R1.lean#L223-L226 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma low8 : 98 ≤ LongestSnakeInTheBox 8 :=
  lower 8 [{0}, {0,1}, {0,1,2}, {0,1,2,3}, {0,2,3}, {2,3}, {2,3,4}, {1,2,3,4}, {1,2,3,4,5}, {1,2,3,5}, {1,2,5}, {2,5}, {2,4,5}, {2,4,5,6}, {2,3,4,5,6}, {2,3,5,6}, {0,2,3,5,6}, {0,1,2,3,5,6}, {0,1,2,5,6}, {0,1,2,4,5,6}, {0,1,2,4,5}, {0,1,2,4,5,7}, {0,1,2,5,7}, {0,1,2,3,5,7}, {0,2,3,5,7}, {2,3,5,7}, {2,3,4,5,7}, {3,4,5,7}, {3,4,5}, {3,5}, {0,3,5}, {0,1,3,5}, {0,1,3,4,5}, {0,1,3,4,5,7}, {0,1,3,4,7}, {0,3,4,7}, {0,3,7}, {3,7}, {1,3,7}, {1,3,6,7}, {1,6,7}, {6,7}, {0,6,7}, {0,4,6,7}, {0,1,4,6,7}, {0,1,4,5,6,7}, {0,1,5,6,7}, {0,1,3,5,6,7}, {0,3,5,6,7}, {0,3,4,5,6,7}, {0,2,3,4,5,6,7}, {0,2,4,5,6,7}, {0,2,5,6,7}, {2,5,6,7}, {1,2,5,6,7}, {1,2,3,5,6,7}, {1,2,3,4,5,6,7}, {1,3,4,5,6,7}, {1,3,4,5,6}, {1,3,5,6}, {1,5,6}, {5,6}, {0,5,6}, {0,4,5,6}, {0,4,5}, {0,4,5,7}, {0,5,7}, {5,7}, {1,5,7}, {1,4,5,7}, {1,4,5}, {1,4}, {1,4,6}, {4,6}, {3,4,6}, {3,6}, {0,3,6}, {0,1,3,6}, {0,1,3,4,6}, {0,1,2,3,4,6}, {0,1,2,3,4,6,7}, {0,1,2,3,6,7}, {0,2,3,6,7}, {2,3,6,7}, {2,3,4,6,7}, {2,4,6,7}, {1,2,4,6,7}, {1,2,4,7}, {1,2,7}, {2,7}, {0,2,7}, {0,2,4,7}, {0,2,4}, {0,2,4,6}, {0,2,6}, {2,6}, {1,2,6}, {1,2,3,6}] (by decide +kernel)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R2.H1 := by
  intro k hk
  interval_cases k
  · exact Nat.zero_le _
  · exact low1
  · exact low2
  · exact low3
  · exact low4
  · exact low5
  · exact low6
  · exact low7
  · exact low8
