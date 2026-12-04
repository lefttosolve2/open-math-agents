import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Facial boundary walks after a bipartizing edge deletion

For a finite bipartite graph with n vertices and m edges, 3n ≤ 2m+1 is enough.
If a family of periodic nonbacktracking walks accounts for every dart once and
has at least m-n members (equivalently, m ≤ n+q), then either there is a simple
4- or 8-cycle, or every boundary is a simple hexagon and n=2q, 2m=3n.

For at most two degree-two exceptions on one shore with all other degrees at least
three, the density is automatic, so odd order forces a short cycle outright.

For the one-apex Erdős–Gyárfás step, deleting an edge gives this density for
free. H1 retains graphs without such a bipartite deletion and boundary family.
H2 only retains the equality case, with total original degree excess exactly two.
Ordinary cellular face walks supply the data when directed boundary traversals
cover the darts bijectively. No topological realization is assumed or required.
-/
-- Credit: @qtyan0721

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R2
open SimpleGraph Finset
open scoped Classical

/-- No bipartizing edge deletion admits the specified face data at nonnegative Euler characteristic. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ x, 3 ≤ G.degree x) → 4 ≤ G.degree r →
    (∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) →
    (¬ ∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      ∃ (q : ℕ) (len : Fin q → ℕ) (v : Fin q → ℕ → V),
        (∀ f, 0 < len f) ∧ (∀ f i, v f (i+len f) = v f i) ∧
        (∀ f i, v f i ≠ v f (i+2)) ∧
        ∃ step : ∀ f i, J.Adj (v f i) (v f (i+1)),
          Function.Bijective (fun z : Σ f, Fin (len f) =>
            (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : J.Dart)) ∧
          J.edgeFinset.card ≤ Fintype.card V + q) →
    ∃ (k : ℕ) (x : V) (w : G.Walk x x), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k

/-- The remaining deletion is a bipartite dart cover by simple hexagons. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ x, 3 ≤ G.degree x) → 4 ≤ G.degree r →
    (∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) →
    (∑ x, G.degree x = 3*Fintype.card V+2) →
    (∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      ∃ (q : ℕ) (v : Fin q → ℕ → V), Fintype.card V = 2*q ∧
        (∀ f i, v f (i+6) = v f i) ∧
        (∀ f, Function.Injective (fun i : Fin 6 => v f i.val)) ∧
        ∃ step : ∀ f i, J.Adj (v f i) (v f (i+1)),
          Function.Bijective (fun z : Σ _f : Fin q, Fin 6 =>
            (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : J.Dart))) →
    ∃ (k : ℕ) (x : V) (w : G.Walk x x), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k

/-- The parity of an interval between two visits to the same vertex in a bipartite graph. -/
theorem return_even {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (v : ℕ → V) (step : ∀ i, H.Adj (v i) (v (i+1))) {i k : ℕ}
    (close : v (i+k) = v i) : Even k := by
  have trace (n : ℕ) : ∃ p : H.Walk (v i) (v (i+n)), p.length = n := by
    induction n with
    | zero => exact ⟨.nil,rfl⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨p.concat (step (i+n)),by simp [hp]⟩
  obtain ⟨p,hp⟩ := trace k
  have even := SimpleGraph.two_colorable_iff_forall_loop_even.mp bip _ (p.copy rfl close)
  simpa [hp] using even

/-- Read a closed interval of a walk whose vertices before the closing step are distinct. -/
theorem cycle_of_segment {V : Type*} {H : SimpleGraph V} (v : ℕ → V)
    (step : ∀ i, H.Adj (v i) (v (i+1))) {start n : ℕ}
    (close : v (start+(n+3)) = v start)
    (unique : ∀ i j, i < n+3 → j < n+3 → v (start+i) = v (start+j) → i = j) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ w.length = n+3 := by
  let f (i : Fin (n+3)) := v (start+i.val)
  have next (i : Fin (n+3)) : H.Adj (f i) (f (i+1)) := by
    change H.Adj (v (start+i.val)) (v (start+(i+1).val))
    rw [Fin.val_add_one]
    split_ifs with last
    · subst i
      simpa only [Fin.val_last, Nat.add_zero, Nat.add_assoc, close] using (step (start+(n+2)))
    · exact step (start+i.val)
  apply (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
  refine ⟨⟨⟨f, ?_⟩, fun a b h => Fin.ext (unique _ _ a.isLt b.isLt h)⟩⟩
  intro i j hij
  rcases SimpleGraph.cycleGraph_adj.mp hij with h | h
  · have e : i = j+1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact e ▸ (next j).symm
  · have e : j = i+1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact e ▸ next i

/-- No immediate reversal is needed across the closing vertex for this lemma. -/
theorem four_of_return {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (v : ℕ → V) (step : ∀ i, H.Adj (v i) (v (i+1))) (turn : ∀ i, v i ≠ v (i+2))
    {start : ℕ} (close : v (start+4) = v start) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ w.length = 4 := by
  apply cycle_of_segment (n := 1) v step close
  intro i j hi hj same
  wlog hle : i ≤ j generalizing i j
  · exact (this j i hj hi same.symm (by omega)).symm
  have eqn : start+i+(j-i) = start+j := by omega
  have par := return_even bip v step (i := start+i) (k := j-i) (by simpa [eqn] using same.symm)
  obtain ⟨t,ht⟩ := par
  by_contra diff
  have sep : start+j = start+i+2 := by omega
  exact turn _ (sep ▸ same)

/-- An eight-step periodic nonbacktracking walk in a bipartite graph forces
a four-cycle or an eight-cycle even when its vertices are allowed to repeat. -/
theorem four_or_eight_of_period {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (v : ℕ → V) (step : ∀ i, H.Adj (v i) (v (i+1))) (turn : ∀ i, v i ≠ v (i+2))
    (period : ∀ i, v (i+8) = v i) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  by_cases four : ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ w.length = 4
  · obtain ⟨x,w,hc,hl⟩ := four
    exact ⟨x,w,hc,Or.inl hl⟩
  have unique (i j : ℕ) (hi : i < 8) (hj : j < 8) (same : v i = v j) : i = j := by
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi same.symm (by omega)).symm
    have par := return_even bip v step (i := i) (k := j-i) (by simpa [Nat.add_sub_of_le hle] using same.symm)
    obtain ⟨t,ht⟩ := par
    rcases (show j = i ∨ j = i+2 ∨ j = i+4 ∨ j = i+6 by omega) with h | h | h | h
    · exact h.symm
    · exact (turn i (h ▸ same)).elim
    · exact (four (four_of_return bip v step turn (start := i) (h ▸ same.symm))).elim
    · have wrap : v (j+2) = v i := by rw [show j+2=i+8 by omega,period]
      exact (turn j (same.symm.trans wrap.symm)).elim
  obtain ⟨x,w,hc,hl⟩ := cycle_of_segment (start := 0) (n := 5) v step (period 0)
    (by simpa using unique)
  exact ⟨x,w,hc,Or.inr hl⟩

/-- Count the lengths of boundary walks by pairing their steps with the darts of the graph. -/
theorem length_sum_of_dart_cover {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] (len : F → ℕ) (v : F → ℕ → V)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : H.Dart))) :
    ∑ f, len f = 2 * H.edgeFinset.card := by
  have eqn := Fintype.card_congr (Equiv.ofBijective _ cover)
  simpa only [Fintype.card_sigma, Fintype.card_fin, H.dart_card_eq_twice_card_edges] using eqn

/-- A bipartite counterexample at this density has Euler characteristic zero and only
six-step facial boundaries. The hypothesis on the length sum follows from any dart cover. -/
theorem short_or_hexagonal {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] (bip : H.IsBipartite)
    (len : F → ℕ) (v : F → ℕ → V) (pos : ∀ f, 0 < len f)
    (period : ∀ f i, v f (i+len f) = v f i)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1))) (turn : ∀ f i, v f i ≠ v f (i+2))
    (inc : ∑ f, len f = 2*H.edgeFinset.card)
    (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F)
    (dense : 3*Fintype.card V ≤ 2*H.edgeFinset.card+1) :
    (∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) ∨
      (H.edgeFinset.card = Fintype.card V + Fintype.card F ∧
       2*H.edgeFinset.card = 3*Fintype.card V ∧ ∀ f, len f = 6) := by
  classical
  by_cases found : ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · exact Or.inl found
  have gap (f : F) : len f = 6 ∨ 10 ≤ len f := by
    have parity := return_even bip (v f) (step f) (i := 0) (k := len f) (period f 0)
    obtain ⟨a,ha⟩ := parity
    have two : len f ≠ 2 := by
      intro h
      exact turn f 0 (by simpa only [h] using (period f 0).symm)
    have four : len f ≠ 4 := by
      intro h
      obtain ⟨x,w,hc,hl⟩ := four_of_return bip (v f) (step f) (turn f)
        (start := 0) (by simpa only [h] using period f 0)
      exact found ⟨x,w,hc,Or.inl hl⟩
    have eight : len f ≠ 8 := by
      intro h
      exact found (four_or_eight_of_period bip (v f) (step f) (turn f)
        (by simpa only [h] using period f))
    have hp := pos f
    omega
  have minlen (f : F) : 6 ≤ len f := by have h := gap f; omega
  have sumExcess : (∑ f, (len f-6)) + Fintype.card F * 6 = 2 * H.edgeFinset.card := by
    calc
      _ = (∑ f, (len f-6)) + ∑ _f : F, 6 := by simp
      _ = ∑ f, ((len f-6)+6) := Finset.sum_add_distrib.symm
      _ = ∑ f, len f := Finset.sum_congr rfl (fun f _ => Nat.sub_add_cancel (minlen f))
      _ = _ := inc
  have allSix (f : F) : len f = 6 := by
    rcases gap f with h | h
    · exact h
    · have one := Finset.single_le_sum (f := fun i : F => len i-6)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ f)
      omega
  have eqn : Fintype.card F * 6 = 2*H.edgeFinset.card := by
    simpa only [allSix, Finset.sum_const, Finset.card_univ, smul_eq_mul] using inc
  exact Or.inr ⟨by omega, by omega, allSix⟩

/-- Six-step periodic boundaries are simple in a bipartite graph, provided there is no
immediate reversal. Only distances two and four can occur between equal distinct positions. -/
theorem six_is_simple {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (v : ℕ → V) (step : ∀ i, H.Adj (v i) (v (i+1))) (turn : ∀ i, v i ≠ v (i+2))
    (period : ∀ i, v (i+6) = v i) : Function.Injective (fun i : Fin 6 => v i.val) := by
  intro i j same
  wlog hle : i.val ≤ j.val generalizing i j
  · exact (@this j i same.symm (by omega)).symm
  have parity := return_even bip v step (i := i.val) (k := j.val-i.val)
    (by simpa [Nat.add_sub_of_le hle] using same.symm)
  obtain ⟨t,ht⟩ := parity
  apply Fin.ext
  rcases (show j.val = i.val ∨ j.val = i.val+2 ∨ j.val = i.val+4 by omega) with h | h | h
  · exact h.symm
  · exact (turn i.val (by simpa only [h] using same)).elim
  · have wrap : v (j.val+2) = v i.val := by rw [show j.val+2=i.val+6 by omega,period]
    exact (turn j.val (same.symm.trans wrap.symm)).elim

/-- Removing one actual edge changes the edge count by exactly one. -/
theorem card_delete_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).edgeFinset.card+1 = G.edgeFinset.card := by
  classical
  have mem : s(a,b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ab
  have setEq : (G.deleteEdges {s(a,b)}).edgeFinset = G.edgeFinset.erase s(a,b) := by
    ext e
    simp [edgeSet_deleteEdges, and_comm]
  rw [setEq, Finset.card_erase_add_one mem]

/-- A missing edge costs two incidences. A degree-four vertex pays for one of them. -/
theorem density_after_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b r : V} (ab : G.Adj a b)
    (lo : ∀ x, 3 ≤ G.degree x) (hi : 4 ≤ G.degree r) :
    3 * Fintype.card V ≤ 2 * (G.deleteEdges {s(a,b)}).edgeFinset.card + 1 := by
  have strict : (∑ _x : V, (3 : ℕ)) < ∑ x, G.degree x :=
    Finset.sum_lt_sum (fun x _ => lo x) ⟨r, Finset.mem_univ r, hi⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at strict
  have hd := card_delete_edge G ab
  omega

/-- Replacing a finite enumeration of the edges preserves their number. -/
theorem edge_card_irrel {V : Type*} (J : SimpleGraph V) (a b : Fintype J.edgeSet) :
    (@SimpleGraph.edgeFinset V J a).card = (@SimpleGraph.edgeFinset V J b).card := by
  rw [Subsingleton.elim a b]


/-- If all possible degree-two vertices lie on one shore and there are at most two,
the face-count density holds automatically. The bipartition may initially omit isolates. -/
theorem density_two_marks {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R D : Finset V} (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x) :
    3 * Fintype.card V ≤ 2 * H.edgeFinset.card + 1 := by
  classical
  have spanning : L ∪ R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    have support : x ∈ H.support := by
      by_contra absent
      have zero := (H.degree_eq_zero_iff_notMem_support x).mpr absent
      have low := lo x
      omega
    exact Finset.mem_union.mpr (SimpleGraph.isBipartiteWith_support_subset bip support)
  have sizes : L.card + R.card = Fintype.card V := by
    simp only [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp bip.disjoint), spanning,
      Finset.card_univ]
  have left : (∑ _x ∈ L, 3) ≤ ∑ x ∈ L, (H.degree x + (if x ∈ D then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ D
    · simpa [hx] using (show 3 ≤ H.degree x + 1 by have := lo x; omega)
    · simpa [hx] using ordinary x hx
  have right : (∑ _x ∈ R, 3) ≤ ∑ x ∈ R, H.degree x := by
    apply Finset.sum_le_sum
    intro x hx
    exact ordinary x (fun h => Set.disjoint_left.mp bip.disjoint (onLeft h) hx)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr onLeft, SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip] at left
  rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip] at right
  simp only [Finset.sum_const, smul_eq_mul] at left right
  norm_cast at left
  by_cases h : L.card ≤ R.card <;> omega

/-- Direct marked-graph consequence at arbitrary odd order. No density assumption or
simplicity of individual boundary walks is needed. -/
theorem marked_odd_short {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L R D : Finset V}
    (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    (odd : Odd (Fintype.card V)) (len : F → ℕ) (v : F → ℕ → V)
    (pos : ∀ f, 0 < len f) (period : ∀ f i, v f (i+len f) = v f i)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1))) (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : H.Dart)))
    (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  rcases short_or_hexagonal H bip.isBipartite len v pos period step turn
    (length_sum_of_dart_cover H len v step cover) euler
    (density_two_marks H bip onLeft few lo ordinary) with found | ⟨_,eqn,_⟩
  · exact found
  · obtain ⟨k,hk⟩ := odd
    omega


theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1 := by
  classical
  intro neg hex V G _ _ r lo hi col
  by_cases cover : ∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      ∃ (q : ℕ) (len : Fin q → ℕ) (v : Fin q → ℕ → V),
        (∀ f, 0 < len f) ∧ (∀ f i, v f (i+len f) = v f i) ∧
        (∀ f i, v f i ≠ v f (i+2)) ∧
        ∃ step : ∀ f i, J.Adj (v f i) (v f (i+1)),
          Function.Bijective (fun z : Σ f, Fin (len f) =>
            (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : J.Dart)) ∧
          J.edgeFinset.card ≤ Fintype.card V + q
  · obtain ⟨a,b,J,ab,rfl,bip,q,len,v,pos,period,turn,step,darts,euler⟩ := cover
    let J := G.deleteEdges {s(a,b)}
    have inc := length_sum_of_dart_cover J len v step darts
    have dense := density_after_deletion G ab lo hi
    have euler' : J.edgeFinset.card ≤ Fintype.card V + Fintype.card (Fin q) := by
      rw [Fintype.card_fin]
      exact (edge_card_irrel J _ _).le.trans euler
    rcases short_or_hexagonal J bip len v pos period step turn inc euler' dense with found | rigid
    · obtain ⟨x,w,cycle,h | h⟩ := found
      · exact ⟨2,x,w.mapLe (G.deleteEdges_le _),by decide,cycle.mapLe _,by simpa using h⟩
      · exact ⟨3,x,w.mapLe (G.deleteEdges_le _),by decide,cycle.mapLe _,by simpa using h⟩
    · obtain ⟨ec,handshake,hsix⟩ := rigid
      have del : J.edgeFinset.card+1 = G.edgeFinset.card := card_delete_edge G ab
      have degsum := G.sum_degrees_eq_twice_card_edges
      refine hex V G r lo hi col (by omega) ?_
      have fixed : len = (fun _ => 6) := funext hsix
      subst len
      simp only [Fintype.card_fin] at ec
      exact ⟨a,b,J,ab,rfl,bip,q,v,by omega,period,
        fun f => six_is_simple bip (v f) (step f) (turn f) (period f),step,darts⟩
  · exact neg V G r lo hi col cover

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R2
