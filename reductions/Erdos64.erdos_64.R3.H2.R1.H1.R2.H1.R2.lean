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
three, the density is automatic. A genuine degree-two vertex forces a short cycle at
any order. A hexagonal cover splices to a nonbacktracking eight-step walk at a
degree-two vertex with cubic neighbors, and the opposite shore is cubic at equality.

The local assertion can fail with just one cubic neighbor: three internally disjoint
three-edge paths between two vertices give three hexagonal faces. Every cycle consists
of two of the paths and has length six.

For the one-apex Erdős–Gyárfás step, deleting an edge gives this density for
free. H1 retains graphs without such a bipartite deletion and boundary family.
In the hexagonal equality case H2 only retains deletions where every degree-two
vertex has a neighbor of degree at least four. If the original graph is nonbipartite,
the graph after deletion is cubic.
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

/-- In the remaining hexagonal case, a nonbipartite host yields a cubic deletion. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ x, 3 ≤ G.degree x) → 4 ≤ G.degree r →
    (∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) →
    (∑ x, G.degree x = 3*Fintype.card V+2) →
    (∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      (G.IsBipartite ∨ ∀ x, J.degree x = 3) ∧
      (∀ u, J.degree u = 2 → ∃ y, J.Adj u y ∧ 4 ≤ J.degree y) ∧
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


/-- Separate lower bounds for the degree sum on each shore, including the allowance
for one missing incidence at each marked vertex. -/
theorem marked_shore_bounds {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R D : Finset V} (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x) :
    L.card + R.card = Fintype.card V ∧ 3*L.card ≤ H.edgeFinset.card + D.card ∧
      3*R.card ≤ H.edgeFinset.card := by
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
  exact ⟨sizes, by omega, by omega⟩

/-- If all possible degree-two vertices lie on one shore and there are at most two,
the face-count density holds automatically. The bipartition may initially omit isolates. -/
theorem density_two_marks {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R D : Finset V} (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x) :
    3 * Fintype.card V ≤ 2 * H.edgeFinset.card + 1 := by
  obtain ⟨sizes,left,right⟩ := marked_shore_bounds H bip onLeft lo ordinary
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


/-- A nonbacktracking hexagonal dart cover induces injective transitions between the
neighbors of each vertex. A face can be read starting at any specified directed edge. -/
theorem hex_turn_chart {V F : Type*} (H : SimpleGraph V) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1)))
    (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart))) :
    ∃ next : V → V → V,
      (∀ a b, H.Adj a b → H.Adj b (next a b)) ∧
      (∀ a b, H.Adj a b → next a b ≠ a) ∧
      (∀ a b c, H.Adj a b → H.Adj c b → next a b = next c b → a = c) ∧
      ∀ a b, H.Adj a b → ∃ w : Fin 6 → V, w 0 = a ∧ w 1 = b ∧
        (∀ i, H.Adj (w i) (w (i+1))) ∧ (∀ i, next (w i) (w (i+1)) = w (i+1+1)) := by
  classical
  let d (z : Σ _f : F, Fin 6) : H.Dart := ⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩
  let e := Equiv.ofBijective d cover
  let shift : Equiv.Perm (Σ _f : F, Fin 6) :=
    Equiv.sigmaCongrRight (fun _ => Equiv.addRight (1 : Fin 6))
  let s := e.symm.trans (shift.trans e)
  have follows (f : F) (i : Fin 6) : s (d ⟨f,i⟩) = d ⟨f,i+1⟩ := by
    change e (shift (e.symm (e ⟨f,i⟩))) = _
    rw [e.symm_apply_apply]
    rfl
  have link (h : H.Dart) : (s h).fst = h.snd := by
    obtain ⟨⟨f,i⟩, rfl⟩ := cover.2 h
    exact congrArg (fun z : H.Dart => z.fst) (follows f i)
  have nonback (h : H.Dart) : (s h).snd ≠ h.fst := by
    obtain ⟨⟨f,i⟩, rfl⟩ := cover.2 h
    change (s (d ⟨f,i⟩)).snd ≠ p f i
    rw [follows]
    exact (turn f i).symm
  let next (a b : V) := if h : H.Adj a b then (s ⟨(a,b),h⟩).snd else a
  have follows' (f : F) (i : Fin 6) : next (p f i) (p f (i+1)) = p f (i+1+1) := by
    simpa only [next, dif_pos (step f i)] using congrArg (fun z : H.Dart => z.snd) (follows f i)
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro a b ab
    let h : H.Dart := ⟨(a,b),ab⟩
    have h' := (s h).adj
    rw [link] at h'
    simpa only [next, dif_pos ab] using h'
  · intro a b ab
    simpa only [next, dif_pos ab] using nonback (⟨(a,b),ab⟩ : H.Dart)
  · intro a b c ab cb same
    let u : H.Dart := ⟨(a,b),ab⟩
    let t : H.Dart := ⟨(c,b),cb⟩
    have h₁ : (s u).fst = (s t).fst := (link u).trans (link t).symm
    have h₂ : (s u).snd = (s t).snd := by
      simpa only [next, dif_pos ab, dif_pos cb] using same
    exact congrArg (fun z : H.Dart => z.fst) (s.injective (SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂)))
  · intro a b ab
    obtain ⟨⟨f,i⟩, hi⟩ := cover.2 (⟨(a,b),ab⟩ : H.Dart)
    refine ⟨fun k => p f (i+k), ?_, ?_, ?_, ?_⟩
    · simpa only [add_zero] using congrArg (fun z : H.Dart => z.fst) hi
    · exact congrArg (fun z : H.Dart => z.snd) hi
    · intro k
      simpa only [← add_assoc] using step f (i+k)
    · intro k
      simpa only [← add_assoc] using follows' f (i+k)

/-- At valency two a nonbacktracking transition is an involution. At valency three an
injective nonbacktracking transition has no orbit of length two. -/
theorem small_turn_order {A : Type*} [Fintype A] (f : A → A) (inj : Function.Injective f)
    (nofix : ∀ x, f x ≠ x) (x : A) :
    (Fintype.card A = 2 → f (f x) = x) ∧ (Fintype.card A = 3 → f (f x) ≠ x) := by
  constructor
  · intro h
    let e := Fintype.equivFinOfCardEq h
    let g (i : Fin 2) := e (f (e.symm i))
    have nf (i) : g i ≠ i := by
      intro eqn
      apply nofix (e.symm i)
      exact e.injective (eqn.trans (e.apply_symm_apply i).symm)
    have finite : ∀ (t : Fin 2 → Fin 2), (∀ i, t i ≠ i) → ∀ i, t (t i) = i := by decide
    have eqn := finite g nf (e x)
    apply e.injective
    simpa only [g, e.symm_apply_apply] using eqn
  · intro h
    let e := Fintype.equivFinOfCardEq h
    let g (i : Fin 3) := e (f (e.symm i))
    have nf (i) : g i ≠ i := by
      intro eqn
      apply nofix (e.symm i)
      exact e.injective (eqn.trans (e.apply_symm_apply i).symm)
    have gi : Function.Injective g := e.injective.comp (inj.comp e.symm.injective)
    have finite : ∀ (t : Fin 3 → Fin 3), Function.Injective t → (∀ i, t i ≠ i) →
        ∀ i, t (t i) ≠ i := by decide
    intro eqn
    exact finite g gi nf (e x) (by simp only [g, e.symm_apply_apply, eqn])

/-- The two possibilities for a turn, stated directly in the vertex type. -/
theorem neighbor_turn_order {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (next : V → V → V) (edge : ∀ a b, H.Adj a b → H.Adj b (next a b))
    (nofix : ∀ a b, H.Adj a b → next a b ≠ a)
    (inj : ∀ a b c, H.Adj a b → H.Adj c b → next a b = next c b → a = c)
    {a b : V} (ab : H.Adj a b) :
    (H.degree b = 2 → next (next a b) b = a) ∧
    (H.degree b = 3 → next (next a b) b ≠ a) := by
  let t (x : H.neighborSet b) : H.neighborSet b := ⟨next x.val b, edge x.val b x.property.symm⟩
  have ti : Function.Injective t := fun x y h =>
    Subtype.ext (inj _ b _ x.property.symm y.property.symm (congrArg Subtype.val h))
  have nf (x) : t x ≠ x := fun h => nofix _ b x.property.symm (congrArg Subtype.val h)
  have low := small_turn_order t ti nf (⟨a,ab.symm⟩ : H.neighborSet b)
  rw [H.card_neighborSet_eq_degree] at low
  exact ⟨fun h => congrArg Subtype.val (low.1 h), fun h e => low.2 h (Subtype.ext e)⟩

/-- Two hexagons traversing a two-edge segment in opposite directions leave an
eight-step closed walk. The two seam conditions prevent immediate reversals. -/
theorem splice_hexagons {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (a b : Fin 6 → V) (sa : ∀ i, H.Adj (a i) (a (i+1))) (sb : ∀ i, H.Adj (b i) (b (i+1)))
    (ta : ∀ i, a i ≠ a (i+2)) (tb : ∀ i, b i ≠ b (i+2))
    (bx : b 2 = a 0) (by' : b 0 = a 2) (xseam : a 5 ≠ b 3) (yseam : b 5 ≠ a 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  let c : Fin 8 → V := ![a 0, b 3, b 4, b 5, a 2, a 3, a 4, a 5]
  have adj (i : Fin 8) : H.Adj (c i) (c (i+1)) := by
    fin_cases i
    · change H.Adj (a 0) (b 3)
      rw [← bx]
      exact sb 2
    · exact sb 3
    · exact sb 4
    · change H.Adj (b 5) (a 2)
      rw [← by']
      exact sb 5
    · exact sa 2
    · exact sa 3
    · exact sa 4
    · exact sa 5
  have turns (i : Fin 8) : c i ≠ c (i+2) := by
    fin_cases i
    · change a 0 ≠ b 4
      rw [← bx]
      exact tb 2
    · exact tb 3
    · change b 4 ≠ a 2
      rw [← by']
      exact tb 4
    · exact yseam
    · exact ta 2
    · exact ta 3
    · exact ta 4
    · exact xseam
  let ix (i : ℕ) : Fin 8 := ⟨i%8, Nat.mod_lt _ (by decide)⟩
  have shift (i k : ℕ) (hk : k<8) : ix (i+k) = ix i + ⟨k,hk⟩ := by
    apply Fin.ext
    change (i+k)%8=(i%8+k)%8
    omega
  apply four_or_eight_of_period bip (fun i => c (ix i))
  · intro i
    rw [shift i 1 (by decide)]
    exact adj (ix i)
  · intro i
    rw [shift i 2 (by decide)]
    exact turns (ix i)
  · intro i
    exact congrArg c (Fin.ext (by change (i+8)%8=i%8; omega))

/-- In any bipartite hexagonal dart cover, a degree-two vertex whose two neighbors
are cubic forces a simple cycle of length four or eight. No Euler condition is needed. -/
theorem hex_short_at_two {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1))) (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart)))
    (u : V) (two : H.degree u = 2) (three : ∀ y, H.Adj u y → H.degree y = 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  obtain ⟨next,edge,nofix,inj,face⟩ := hex_turn_chart H p step turn cover
  obtain ⟨x,hux⟩ := (H.degree_pos_iff_exists_adj u).mp (by omega)
  obtain ⟨a,ax,au,sa,ra⟩ := face x u hux.symm
  have uy : H.Adj u (a 2) := au ▸ (show H.Adj (a 1) (a 2) from sa 1)
  obtain ⟨b,by',bu,sb,rb⟩ := face (a 2) u uy.symm
  have b1 : b 1 = a 1 := bu.trans au.symm
  have two' : H.degree (a 1) = 2 := au ▸ two
  have first : next (a 0) (a 1) = a 2 := ra 0
  have second : next (a 2) (a 1) = b 2 := by
    simpa only [by', b1] using (show next (b 0) (b 1) = b 2 from rb 0)
  have bx : b 2 = a 0 := by
    have h := (neighbor_turn_order H next edge nofix inj (show H.Adj (a 0) (a 1) from sa 0)).1 two'
    simpa only [first,second] using h
  have xdeg : H.degree (a 0) = 3 := ax ▸ three x hux
  have ydeg : H.degree (a 2) = 3 := three _ uy
  have xseam : a 5 ≠ b 3 := by
    have h := (neighbor_turn_order H next edge nofix inj (show H.Adj (a 5) (a 0) from sa 5)).2 xdeg
    have h₁ : next (a 5) (a 0) = a 1 := ra 5
    have h₂ : next (a 1) (a 0) = b 3 := by
      simpa only [b1,bx] using (show next (b 1) (b 2) = b 3 from rb 1)
    rw [h₁,h₂] at h
    exact h.symm
  have yseam : b 5 ≠ a 3 := by
    have sby : H.Adj (b 5) (a 2) := by' ▸ (show H.Adj (b 5) (b 0) from sb 5)
    have h := (neighbor_turn_order H next edge nofix inj sby).2 ydeg
    have h₁ : next (b 5) (a 2) = a 1 := by
      simpa only [by',b1] using (show next (b 5) (b 0) = b 1 from rb 5)
    have h₂ : next (a 1) (a 2) = a 3 := ra 1
    rw [h₁,h₂] at h
    exact h.symm
  apply splice_hexagons bip a b sa sb _ _ bx by' xseam yseam
  · intro i
    have t := nofix _ _ (sa i)
    rw [ra] at t
    simpa only [add_assoc, show (1+1 : Fin 6) = 2 from rfl] using t.symm
  · intro i
    have t := nofix _ _ (sb i)
    rw [rb] at t
    simpa only [add_assoc, show (1+1 : Fin 6) = 2 from rfl] using t.symm

/-- Natural-number-indexed boundary data as used by the reduction also supplies the
cyclic hexagon coordinates for the local obstruction. -/
theorem hex_short_at_two_periodic {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (v : F → ℕ → V) (period : ∀ f i, v f (i+6) = v f i)
    (turn : ∀ f i, v f i ≠ v f (i+2)) (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)),step z.1 z.2.val⟩ : H.Dart)))
    (u : V) (two : H.degree u = 2) (three : ∀ y, H.Adj u y → H.degree y = 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  let p (f : F) (i : Fin 6) := v f i.val
  have norm (f : F) (i : ℕ) : v f (i % 6) = v f i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 6
      · rw [Nat.mod_eq_of_lt hi]
      · rw [show i%6=(i-6)%6 by omega, ih (i-6) (by omega)]
        have k := period f (i-6)
        rw [show i-6+6=i by omega] at k
        exact k.symm
  have more (f : F) (i k : Fin 6) : p f (i+k) = v f (i.val+k.val) := norm f (i.val+k.val)
  have edges (f : F) (i : Fin 6) : H.Adj (p f i) (p f (i+1)) := by
    rw [more]
    exact step f i.val
  have nb (f : F) (i : Fin 6) : p f i ≠ p f (i+1+1) := by
    rw [add_assoc, more]
    exact turn f i.val
  apply hex_short_at_two H bip p edges nb _ u two three
  convert cover using 1
  funext z
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (more z.1 z.2 1)

/-- In the equality case the shores have equal size and every vertex of the
unmarked shore has degree three. -/
theorem opposite_shore_cubic {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R D : Finset V} (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    {q : ℕ} (vertices : Fintype.card V = 2*q) (edges : H.edgeFinset.card = 3*q) :
    L.card = q ∧ R.card = q ∧ ∀ y ∈ R, H.degree y = 3 := by
  obtain ⟨sizes,left,right⟩ := marked_shore_bounds H bip onLeft lo ordinary
  have right_size : R.card = q := by omega
  refine ⟨by omega, right_size, ?_⟩
  have lower (x) (hx : x ∈ R) : 3 ≤ H.degree x :=
    ordinary x (fun h => Set.disjoint_left.mp bip.disjoint (onLeft h) hx)
  intro y hy
  by_contra ne
  have strict : (∑ _x ∈ R, (3 : ℕ)) < ∑ x ∈ R, H.degree x :=
    Finset.sum_lt_sum lower ⟨y,hy,by have := lower y hy; omega⟩
  rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip] at strict
  simp only [Finset.sum_const, smul_eq_mul] at strict
  omega

/-- At any order, same-shore degree defects force C4 or C8: the only remaining
graphs are cubic and all their boundary walks have length six. -/
theorem marked_short_or_cubic {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L R D : Finset V}
    (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    (len : F → ℕ) (v : F → ℕ → V) (pos : ∀ f, 0 < len f)
    (period : ∀ f i, v f (i+len f) = v f i) (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : H.Dart)))
    (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F) :
    (∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) ∨
      ((∀ x, H.degree x = 3) ∧ ∀ f, len f = 6) := by
  rcases short_or_hexagonal H bip.isBipartite len v pos period step turn
      (length_sum_of_dart_cover H len v step cover) euler
      (density_two_marks H bip onLeft few lo ordinary) with found | ⟨ec,eqn,six⟩
  · exact Or.inl found
  by_cases defect : ∃ u, H.degree u = 2
  · obtain ⟨u,hu⟩ := defect
    have marked : u ∈ D := by
      by_contra h
      have := ordinary u h
      omega
    obtain ⟨_,_,cubic⟩ := opposite_shore_cubic H bip onLeft few lo ordinary
      (q := Fintype.card F) (by omega) (by omega)
    have fixed : len = fun _ => 6 := funext six
    subst len
    exact Or.inl (hex_short_at_two_periodic H bip.isBipartite v period turn step cover u hu
      (fun y uy => cubic y (bip.mem_of_mem_adj (onLeft marked) uy)))
  · refine Or.inr ⟨?_,six⟩
    have lower (x : V) : 3 ≤ H.degree x := by
      have h := lo x
      have n : H.degree x ≠ 2 := fun e => defect ⟨x,e⟩
      omega
    intro u
    by_contra ne
    have strict : (∑ _x : V, (3 : ℕ)) < ∑ x, H.degree x :=
      Finset.sum_lt_sum (fun x _ => lower x) ⟨u, Finset.mem_univ u, by have := lower u; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      H.sum_degrees_eq_twice_card_edges] at strict
    omega

/-- Only endpoints lose degree under the deletion of one edge. A new degree-two
vertex has no new degree-two neighbor, since the two endpoints are no longer adjacent. -/
theorem single_deletion_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (lo : ∀ x, 3 ≤ G.degree x) :
    let J := G.deleteEdges {s(a,b)}
    (∀ x, 2 ≤ J.degree x) ∧ (∀ x, x ≠ a → x ≠ b → 3 ≤ J.degree x) ∧
      (∀ u y, J.degree u = 2 → J.Adj u y → 3 ≤ J.degree y) := by
  classical
  let J := G.deleteEdges {s(a,b)}
  have end_degree {x y : V} (xy : G.Adj x y) :
      (G.deleteEdges {s(x,y)}).degree x + 1 = G.degree x := by
    have neighbors : (G.deleteEdges {s(x,y)}).neighborFinset x = (G.neighborFinset x).erase y := by
      ext z
      simp [SimpleGraph.deleteEdges_adj, xy.ne, and_comm]
    change ((G.deleteEdges {s(x,y)}).neighborFinset x).card + 1 = _
    rw [neighbors]
    exact Finset.card_erase_add_one ((G.mem_neighborFinset x y).mpr xy)
  have da : J.degree a + 1 = G.degree a := end_degree ab
  have db : J.degree b + 1 = G.degree b := by
    change (G.deleteEdges {s(a,b)}).degree b + 1 = G.degree b
    rw [show s(a,b) = s(b,a) from Sym2.eq_swap]
    exact end_degree ab.symm
  have other (x) (ha : x ≠ a) (hb : x ≠ b) : 3 ≤ J.degree x := by
    have neighbors : J.neighborFinset x = G.neighborFinset x := by
      ext z
      simp [J,SimpleGraph.deleteEdges_adj,ha,hb]
    change 3 ≤ (J.neighborFinset x).card
    rw [neighbors]
    exact lo x
  have missing : ¬J.Adj a b := by simp [J]
  refine ⟨?_,other,?_⟩
  · intro x
    by_cases ha : x = a
    · subst x; have h := lo a; change 2 ≤ J.degree a; omega
    by_cases hb : x = b
    · subst x; have h := lo b; change 2 ≤ J.degree b; omega
    exact (by omega : 2 ≤ 3).trans (other x ha hb)
  · intro u y hu uy
    change J.degree u = 2 at hu
    change J.Adj u y at uy
    have ends : u = a ∨ u = b := by
      by_contra! neither
      have h := other u neither.1 neither.2
      omega
    rcases ends with rfl | rfl
    · exact other y uy.ne.symm (fun h => missing (h ▸ uy))
    · exact other y (fun h => missing (h ▸ uy.symm)) uy.ne.symm

/-- In a nonbipartite graph made bipartite by a single edge deletion, the endpoints
of that edge belong to the same shore of a bipartition of the remaining graph. -/
theorem single_deletion_shores {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a b : V) (bip : (G.deleteEdges {s(a,b)}).IsBipartite) :
    G.IsBipartite ∨ ∃ L R : Finset V, (G.deleteEdges {s(a,b)}).IsBipartiteWith L R ∧ a ∈ L ∧ b ∈ L := by
  classical
  obtain ⟨color⟩ := bip
  by_cases same : color a = color b
  · right
    let L := Finset.univ.filter (fun v => color v = color a)
    let R := Finset.univ.filter (fun v => color v ≠ color a)
    refine ⟨L,R,⟨?_,?_⟩,by simp [L],by simp [L,same]⟩
    · apply Set.disjoint_left.mpr
      intro z hz hr
      simpa [L,R] using And.intro hz hr
    · intro u v uv
      have diff := color.valid uv
      have colors : ∀ i j k : Fin 2, i ≠ j → i = k ∧ j ≠ k ∨ i ≠ k ∧ j = k := by decide
      simpa only [L,R,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] using
        colors (color u) (color v) (color a) diff
  · left
    refine ⟨SimpleGraph.Coloring.mk (fun v => color v) ?_⟩
    intro u v uv
    by_cases pair : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact same
      · exact fun h => same h.symm
    · exact color.valid (SimpleGraph.deleteEdges_adj.mpr ⟨uv,by simpa using pair⟩)

/-- An existing short cycle of a subgraph is already a power-of-two cycle of the host. -/
theorem dyadic_of_short_subgraph {V : Type*} {J G : SimpleGraph V} (le : J ≤ G)
    (found : ∃ x, ∃ w : J.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) :
    ∃ (k : ℕ) (x : V) (w : G.Walk x x), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k := by
  obtain ⟨x,w,cycle,h | h⟩ := found
  · exact ⟨2,x,w.mapLe le,by decide,cycle.mapLe le,by simpa using h⟩
  · exact ⟨3,x,w.mapLe le,by decide,cycle.mapLe le,by simpa using h⟩

/-- Degree does not depend on the finite enumeration used for the neighbors. -/
theorem degree_irrel {V : Type*} (J : SimpleGraph V) (x : V) (a b : Fintype (J.neighborSet x)) :
    @SimpleGraph.degree V J x a = @SimpleGraph.degree V J x b := by
  rw [Subsingleton.elim a b]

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
    by_cases found : ∃ x, ∃ w : J.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
    · exact dyadic_of_short_subgraph (G.deleteEdges_le _) found
    obtain ⟨ec,handshake,hsix⟩ :=
      (short_or_hexagonal J bip len v pos period step turn inc euler' dense).resolve_left found
    have del : J.edgeFinset.card+1 = G.edgeFinset.card := card_delete_edge G ab
    have degsum := G.sum_degrees_eq_twice_card_edges
    have fixed : len = (fun _ => 6) := funext hsix
    subst len
    obtain ⟨mindeg,ordinary,neighbor⟩ := single_deletion_degrees G ab lo
    have high_neighbor (u : V) (hu : J.degree u = 2) : ∃ y, J.Adj u y ∧ 4 ≤ J.degree y := by
      by_contra! absent
      apply found
      apply hex_short_at_two_periodic J bip v period turn step darts u hu
      intro y uy
      have low : 3 ≤ J.degree y := (neighbor u y hu uy).trans_eq (degree_irrel J y _ _)
      have high : J.degree y < 4 := absent y uy
      omega
    have kind : G.IsBipartite ∨ ∀ x, J.degree x = 3 := by
      rcases single_deletion_shores G a b bip with colored | ⟨L,R,parts,al,bl⟩
      · exact Or.inl colored
      · let D : Finset V := {a,b}
        have onLeft : D ⊆ L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact al
          · exact (Finset.mem_singleton.mp hx) ▸ bl
        have few : D.card ≤ 2 := by simp [D,ab.ne]
        have lower (x : V) (hx : x ∉ D) : 3 ≤ J.degree x := by
          have ends : x ≠ a ∧ x ≠ b := by simpa [D] using hx
          exact ordinary x ends.1 ends.2
        have rigidity := marked_short_or_cubic J parts onLeft few mindeg lower (fun _ => 6)
          v pos period step turn darts euler'
        exact Or.inr ((rigidity.resolve_left found).1)
    simp only [Fintype.card_fin] at ec
    refine hex V G r lo hi col (by omega) ⟨a,b,J,ab,rfl,bip,?_,?_,q,v,by omega,
      period,fun f => six_is_simple bip (v f) (step f) (turn f) (period f),step,darts⟩
    · rcases kind with h | h
      · exact Or.inl h
      · exact Or.inr (fun x => (degree_irrel J x _ _).trans (h x))
    · intro u hu
      obtain ⟨y,uy,hy⟩ := high_neighbor u ((degree_irrel J u _ _).trans hu)
      exact ⟨y,uy,hy.trans_eq (degree_irrel J y _ _)⟩
  · exact neg V G r lo hi col cover

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R2
