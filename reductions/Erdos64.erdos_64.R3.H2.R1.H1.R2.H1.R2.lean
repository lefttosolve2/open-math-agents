import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Nat.Periodic

/-!
# Facial boundary walks after a bipartizing edge deletion

For a finite bipartite graph with n vertices and m edges, 3n ≤ 2m+1 is enough.
If a family of periodic nonbacktracking walks accounts for every dart once and
has at least m-n members (equivalently, m ≤ n+q), then either there is a simple
4- or 8-cycle, or every boundary is a simple hexagon and n=2q, 2m=3n.

For at most two degree-two exceptions on one shore with all other degrees at least
three, a nonempty graph under the same cover assumptions contains a simple cycle of
length 4, 8, or 16 at any order. A genuine degree-two vertex already forces a 4- or
8-cycle. In the cubic hexagonal case, develop five incident hexagons; their locally
injective image forces a 16-cycle or a shorter dyadic cycle.

The local assertion can fail with just one cubic neighbor: three internally disjoint
three-edge paths between two vertices give three hexagonal faces. Every cycle consists
of two of the paths and has length six.

For the one-apex Erdős–Gyárfás step, deleting an edge gives this density for
free. H1 retains graphs outside the bounded or low Euler-deficit deletion cases.
With any set D of possible degree-two vertices (on either shore) in the
hexagonal, average-degree-three case, more than 16|D| vertices suffice for a
4-, 8-, or 16-cycle. Eight permutations of the darts track the eight required
cubic vertices. At most 6|D| darts start at a noncubic vertex.

For mixed face lengths and m ≤ n+f+k, absence of C4, C8 and C16 forces
n ≤ 31k+16|D|. This also gives all orders at Euler characteristic at least minus
two for nonempty bipartite maps of minimum degree three after applying H2.
For a single deletion |D| ≤ 2. H2 is the bounded result through order
65, a direct specialization of the previously merged marked65 theorem (#137667).
Ordinary cellular face walks supply the data when directed boundary traversals
cover the darts bijectively. No topological realization is assumed or required.
-/
-- Credit: @qtyan0721

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R2
open SimpleGraph Finset
open scoped Classical

/-- Neither a small bipartizing deletion nor a large deletion with sufficiently small
Euler deficit is available in the residual branch. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ x, 3 ≤ G.degree x) → 4 ≤ G.degree r →
    (∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) →
    (¬ ∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      (Fintype.card V ≤ 65 ∨ ∃ (q : ℕ) (len : Fin q → ℕ) (v : Fin q → ℕ → V),
        (∀ f, 0 < len f) ∧ (∀ f i, v f (i+len f) = v f i) ∧
        (∀ f i, v f i ≠ v f (i+2)) ∧
        ∃ step : ∀ f i, J.Adj (v f i) (v f (i+1)),
          Function.Bijective (fun z : Σ f, Fin (len f) =>
            (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : J.Dart)) ∧
          ∃ k : ℕ, J.edgeFinset.card ≤ Fintype.card V + q + k ∧
          31*k+32 < Fintype.card V)) →
    ∃ (k : ℕ) (x : V) (w : G.Walk x x), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k

/-- The remaining bounded input has already been proved for up to 65 vertices by
Erdos64MarkedBounds.marked65 in the merged proof of Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2. -/
def H2 : Prop :=
  ∀ (V : Type) (J : SimpleGraph V) [Fintype V] [DecidableRel J.Adj] (a b : V),
    Fintype.card V ≤ 65 → J.IsBipartite → 2 ≤ J.degree a → 2 ≤ J.degree b →
    (∀ x, x ≠ a → x ≠ b → 3 ≤ J.degree x) →
    cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J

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

/-- In a bipartite graph without a square or octagon, a cyclically nonbacktracking
positive-period walk has period six or at least ten. -/
theorem boundary_length_gap {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (v : ℕ → V) (l : ℕ) (pos : 0 < l) (period : ∀ i, v (i+l) = v i)
    (step : ∀ i, H.Adj (v i) (v (i+1))) (turn : ∀ i, v i ≠ v (i+2))
    (none : ¬ ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) :
    l = 6 ∨ 10 ≤ l := by
  obtain ⟨k,hk⟩ := return_even bip v step (i := 0) (k := l) (period 0)
  have two : l ≠ 2 := by
    rintro rfl
    exact turn 0 (period 0).symm
  have four : l ≠ 4 := by
    rintro rfl
    obtain ⟨x,w,hc,hl⟩ := four_of_return bip v step turn (start := 0) (period 0)
    exact none ⟨x,w,hc,Or.inl hl⟩
  have eight : l ≠ 8 := by
    rintro rfl
    exact none (four_or_eight_of_period bip v step turn period)
  omega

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
  have gap (f : F) : len f = 6 ∨ 10 ≤ len f :=
    boundary_length_gap bip (v f) (len f) (pos f) (period f) (step f) (turn f) found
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
theorem hex_turn_chart_coherent {V F : Type*} (H : SimpleGraph V) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1)))
    (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart))) :
    ∃ next : V → V → V,
      (∀ a b, H.Adj a b → H.Adj b (next a b)) ∧
      (∀ a b, H.Adj a b → next a b ≠ a) ∧
      (∀ a b c, H.Adj a b → H.Adj c b → next a b = next c b → a = c) ∧
      (∀ f i, next (p f i) (p f (i+1)) = p f (i+1+1)) ∧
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
  refine ⟨next, ?_, ?_, ?_, follows', ?_⟩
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
  obtain ⟨next,edge,nofix,inj,_,face⟩ := hex_turn_chart_coherent H p step turn cover
  exact ⟨next,edge,nofix,inj,face⟩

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

/-- Convert natural-number indexed periodic hexagonal boundaries to cyclic coordinates. -/
theorem cyclic_hexagon_data {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : F → ℕ → V) (period : ∀ f i, v f (i+6) = v f i)
    (turn : ∀ f i, v f i ≠ v f (i+2)) (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)),step z.1 z.2.val⟩ : H.Dart)))
    : ∃ p : F → Fin 6 → V, ∃ edges : ∀ f i, H.Adj (p f i) (p f (i+1)),
      (∀ f i, p f i ≠ p f (i+1+1)) ∧ Function.Bijective (fun z : Σ _f : F, Fin 6 =>
        (⟨(p z.1 z.2, p z.1 (z.2+1)),edges z.1 z.2⟩ : H.Dart)) := by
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
  refine ⟨p,edges,nb,?_⟩
  convert cover using 1
  funext z
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (more z.1 z.2 1)

/-- Natural-number-indexed boundary data as used by the reduction also supplies the
cyclic hexagon coordinates for the local obstruction. -/
theorem hex_short_at_two_periodic {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (v : F → ℕ → V) (period : ∀ f i, v f (i+6) = v f i)
    (turn : ∀ f i, v f i ≠ v f (i+2)) (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)),step z.1 z.2.val⟩ : H.Dart)))
    (u : V) (two : H.degree u = 2) (three : ∀ y, H.Adj u y → H.degree y = 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  obtain ⟨p,edges,nb,darts⟩ := cyclic_hexagon_data H v period turn step cover
  exact hex_short_at_two H bip p edges nb darts u two three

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

/-- The cyclic permutation of the neighbors of a cubic vertex has order three. -/
theorem cubic_turn_cube {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (next : V → V → V) (edge : ∀ a b, H.Adj a b → H.Adj b (next a b))
    (nofix : ∀ a b, H.Adj a b → next a b ≠ a)
    (inj : ∀ a b c, H.Adj a b → H.Adj c b → next a b = next c b → a = c)
    {a b : V} (ab : H.Adj a b) (three : H.degree b = 3) :
    next (next (next a b) b) b = a := by
  let t (x : H.neighborSet b) : H.neighborSet b := ⟨next x.val b, edge _ _ x.property.symm⟩
  have ti : Function.Injective t := fun x y h =>
    Subtype.ext (inj _ b _ x.property.symm y.property.symm (congrArg Subtype.val h))
  have nf (x) : t x ≠ x := fun h => nofix _ _ x.property.symm (congrArg Subtype.val h)
  let e := Fintype.equivFinOfCardEq ((H.card_neighborSet_eq_degree b).trans three)
  let g (i : Fin 3) := e (t (e.symm i))
  have gi : Function.Injective g := e.injective.comp (ti.comp e.symm.injective)
  have gn (i) : g i ≠ i := fun h => nf _ (e.injective (h.trans (e.apply_symm_apply i).symm))
  have facts : ∀ h : Fin 3 → Fin 3, Function.Injective h → (∀ i, h i ≠ i) →
      ∀ i, h (h (h i)) = i := by decide
  let x : H.neighborSet b := ⟨a,ab.symm⟩
  have res := facts g gi gn (e x)
  simp only [g, e.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at res
  exact congrArg Subtype.val res

/-- Four successive edges returning to their start force a square if the two
pairs of opposite vertices of the walk are distinct. -/
theorem square_of_four_edges {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (ab : H.Adj a b) (bc : H.Adj b c) (cd : H.Adj c d) (da : H.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ w.length = 4 := by
  let v : Fin 4 → V := ![a,b,c,d]
  have edges (i : Fin 4) : H.Adj (v i) (v (i+1)) := by
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact da
  have distinct : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact fun _ => rfl | exact fun h => (ab.ne h).elim | exact fun h => (ab.ne h.symm).elim
            | exact fun h => (bc.ne h).elim | exact fun h => (bc.ne h.symm).elim
            | exact fun h => (cd.ne h).elim | exact fun h => (cd.ne h.symm).elim
            | exact fun h => (da.ne h).elim | exact fun h => (da.ne h.symm).elim
            | exact fun h => (ac h).elim | exact fun h => (ac h.symm).elim
            | exact fun h => (bd h).elim | exact fun h => (bd h.symm).elim
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 4)).mp
  refine ⟨⟨⟨v, ?_⟩,distinct⟩⟩
  intro i j h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have he : i = j+1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact he ▸ (edges j).symm
  · have he : j = i+1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact he ▸ edges i

/-- Close an eight-edge path at a seam where its two incident edges differ. -/
theorem short_of_octagonal_path {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (p : Fin 9 → V) (adj : ∀ i : Fin 8, H.Adj (p i.castSucc) (p i.succ))
    (turn : ∀ i : Fin 7, p i.castSucc.castSucc ≠ p i.succ.succ)
    (close : p 8 = p 0) (seam : p 7 ≠ p 1) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  let v (i : Fin 8) := p i.castSucc
  have edge (i : Fin 8) : H.Adj (v i) (v (i+1)) := by
    fin_cases i <;> first | exact adj 0 | exact adj 1 | exact adj 2 | exact adj 3
                          | exact adj 4 | exact adj 5 | exact adj 6
                          | (change H.Adj (p 7) (p 0); rw [← close]; exact adj 7)
  have nonback (i : Fin 8) : v i ≠ v (i+2) := by
    fin_cases i <;> first | exact turn 0 | exact turn 1 | exact turn 2 | exact turn 3
                          | exact turn 4 | exact turn 5 | (change p 6 ≠ p 0; rw [← close]; exact turn 6) | exact seam
  let ix (i : ℕ) : Fin 8 := ⟨i%8, Nat.mod_lt _ (by decide)⟩
  have shift (i k : ℕ) (hk : k<8) : ix (i+k) = ix i + ⟨k,hk⟩ := by
    apply Fin.ext
    change (i+k)%8=(i%8+k)%8
    omega
  apply four_or_eight_of_period bip (fun i => v (ix i))
  · intro i
    rw [shift i 1 (by decide)]
    exact edge (ix i)
  · intro i
    rw [shift i 2 (by decide)]
    exact nonback (ix i)
  · intro i
    exact congrArg v (Fin.ext (by change (i+8)%8=i%8; omega))

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
/-- A locally injective copy of this five-hexagon patch, allowing distant vertices
to be identified, forces a square, octagon, or 16-cycle in a bipartite host.
The 19 indices name vertices in the patch, not necessarily distinct host vertices. -/
theorem five_hexagons_short {V : Type*} {H : SimpleGraph V} (bip : H.IsBipartite)
    (p : Fin 19 → V) :
    let star : Fin 19 → List (Fin 19) := ![[2, 5], [2, 7], [0, 1], [5, 9], [5, 7, 11], [0, 3, 4], [7, 13], [1, 4, 6], [9, 11, 15], [3, 8], [11, 13, 17], [4, 8, 10], [13, 18], [6, 10, 12], [15, 17], [8, 14], [17, 18], [10, 14, 16], [12, 16]]
    (∀ b, ∀ a ∈ star b, H.Adj (p b) (p a)) →
    (∀ b, ∀ a ∈ star b, ∀ c ∈ star b, a ≠ c → p a ≠ p c) →
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  intro star edge distinct
  by_cases short : ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨x,w,h,h4 | h8⟩ := short
    · exact ⟨x,w,h,Or.inl h4⟩
    · exact ⟨x,w,h,Or.inr (Or.inl h8)⟩
  have sym (a b : Fin 19) : a ∈ star b → b ∈ star a := by revert a b; decide
  let two (u v : Fin 19) := u ≠ v ∧ ∃ b ∈ star u, v ∈ star b
  let four (u v : Fin 19) := ∃ a ∈ star u, ∃ b ∈ star a, ∃ c ∈ star b,
    v ∈ star c ∧ u ≠ b ∧ a ≠ c
  have two_ne {u v} (h : two u v) : p u ≠ p v := by
    obtain ⟨ne,b,bu,vb⟩ := h
    exact distinct b u (sym _ _ bu) v vb ne
  have four_ne {u v} (h : four u v) : p u ≠ p v := by
    obtain ⟨a,au,b,ba,c,cb,vc,ub,ac⟩ := h
    intro eqn
    obtain ⟨x,w,cycle,len⟩ := square_of_four_edges (edge u a au) (edge a b ba)
      (edge b c cb) (eqn.symm ▸ edge c v vc)
      (distinct a u (sym _ _ au) b ba ub) (distinct b a (sym _ _ ba) c cb ac)
    exact short ⟨x,w,cycle,Or.inl len⟩
  -- The two rows of each certificate have the same first edge and different last edges.
  let oct : Fin 9 → Fin 2 → Fin 9 → Fin 19 := ![
      ![![0, 5, 3, 9, 8, 11, 10, 13, 12], ![0, 5, 4, 11, 10, 17, 16, 18, 12]],
      ![![0, 2, 1, 7, 4, 11, 10, 17, 16], ![0, 2, 1, 7, 6, 13, 12, 18, 16]],
      ![![2, 0, 5, 4, 7, 6, 13, 12, 18], ![2, 0, 5, 4, 11, 10, 17, 16, 18]],
      ![![2, 0, 5, 3, 9, 8, 11, 10, 17], ![2, 0, 5, 3, 9, 8, 15, 14, 17]],
      ![![1, 7, 4, 11, 8, 15, 14, 17, 16], ![1, 7, 4, 11, 10, 13, 12, 18, 16]],
      ![![12, 13, 6, 7, 1, 2, 0, 5, 3], ![12, 13, 6, 7, 4, 11, 8, 9, 3]],
      ![![18, 12, 13, 6, 7, 4, 5, 3, 9], ![18, 12, 13, 6, 7, 4, 11, 8, 9]],
      ![![18, 12, 13, 6, 7, 1, 2, 0, 5], ![18, 12, 13, 10, 11, 8, 9, 3, 5]],
      ![![16, 18, 12, 13, 6, 7, 4, 5, 3], ![16, 18, 12, 13, 10, 11, 8, 9, 3]]]
  have valid : ∀ t s, (∀ i : Fin 8, oct t s i.succ ∈ star (oct t s i.castSucc)) ∧
      (∀ i : Fin 7, oct t s i.castSucc.castSucc ≠ oct t s i.succ.succ) := by decide
  have common : ∀ t, oct t 1 0 = oct t 0 0 ∧ oct t 1 1 = oct t 0 1 ∧
      oct t 1 8 = oct t 0 8 ∧ oct t 1 7 ≠ oct t 0 7 := by decide
  have long_ne (t : Fin 9) : p (oct t 0 0) ≠ p (oct t 0 8) := by
    intro collision
    obtain ⟨start,first,last,ends⟩ := common t
    have use_path (s : Fin 2) (closed : p (oct t s 8) = p (oct t s 0))
        (join : p (oct t s 7) ≠ p (oct t s 1)) : False := by
      apply short
      apply short_of_octagonal_path bip (fun i => p (oct t s i)) _ _ closed join
      · intro i
        exact edge _ _ ((valid t s).1 i)
      · intro i
        exact distinct (oct t s i.succ.castSucc) _ (sym _ _ ((valid t s).1 i.castSucc)) _
          ((valid t s).1 i.succ) ((valid t s).2 i)
    by_cases join : p (oct t 0 7) ≠ p (oct t 0 1)
    · exact use_path 0 collision.symm join
    · have both := distinct (oct t 0 8) (oct t 1 7)
          (last ▸ sym _ _ ((valid t 1).1 7)) (oct t 0 7) (sym _ _ ((valid t 0).1 7)) ends
      apply use_path 1 (by simpa only [last,start] using collision.symm)
      rw [first]
      exact fun h => both (h.trans (not_ne_iff.mp join).symm)
  let c : Fin 16 → Fin 19 := ![0, 2, 1, 7, 6, 13, 12, 18, 16, 17, 10, 11, 8, 9, 3, 5]
  have around : ∀ i, c (i+1) ∈ star (c i) := by decide
  have classify : ∀ i j : Fin 16, i.val < j.val → i.val % 2 = j.val % 2 →
      two (c i) (c j) ∨ four (c i) (c j) ∨
      ∃ t, oct t 0 0 = c i ∧ oct t 0 8 = c j := by
    dsimp only [two, four]
    decide
  let ix (i : ℕ) : Fin 16 := ⟨i%16, Nat.mod_lt _ (by decide)⟩
  let v (i : ℕ) := p (c (ix i))
  have step (i) : H.Adj (v i) (v (i+1))  := by
    have shift : ix (i+1) = ix i + 1 := Fin.ext (by change (i+1)%16=(i%16+1)%16; omega)
    change H.Adj (p (c (ix i))) (p (c (ix (i+1))))
    rw [shift]
    exact edge _ _ (around (ix i))
  have unique (i j : ℕ) (hi : i < 16) (hj : j < 16) (h : v i = v j) : i = j := by
    wlog le : i ≤ j generalizing i j
    · exact (this j i hj hi h.symm (by omega)).symm
    by_contra diff
    have parity := return_even bip v step (i := i) (k := j-i) (by simpa [Nat.add_sub_of_le le] using h.symm)
    obtain ⟨k,hk⟩ := parity
    have li : (ix i).val = i := Nat.mod_eq_of_lt hi
    have lj : (ix j).val = j := Nat.mod_eq_of_lt hj
    rcases classify (ix i) (ix j) (by omega) (by omega) with h2 | h4 | ⟨t,ha,hb⟩
    · exact two_ne h2 h
    · exact four_ne h4 h
    · apply long_ne t
      rw [ha,hb]
      exact h
  obtain ⟨x,w,cy,len⟩ := cycle_of_segment (n := 13) (start := 0) v step rfl (by simpa using unique)
  exact ⟨x,w,cy,Or.inr (Or.inr len)⟩

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
/-- Only eight vertices of this five-face development must have degree three:
five consecutive central vertices and three exterior vertices. Only the four exterior
faces on the chosen consecutive sides are required to close after six steps. -/
theorem dyadic_of_four_sides {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (next : V → V → V)
    (edge : ∀ x y, H.Adj x y → H.Adj y (next x y))
    (nofix : ∀ x y, H.Adj x y → next x y ≠ x)
    (inj : ∀ x y z, H.Adj x y → H.Adj z y → next x y = next z y → x = z)
    (a : Fin 6 → V) (b : Fin 6 → Fin 6 → V)
    (sa : ∀ i, H.Adj (a i) (a (i+1))) (ra : ∀ i, next (a i) (a (i+1)) = a (i+1+1))
    (b0 : ∀ i, b i 0 = a (i+1)) (b1 : ∀ i, b i 1 = a i)
    (sb : ∀ (i : Fin 6), i.val < 4 → ∀ k, H.Adj (b i k) (b i (k+1)))
    (rb : ∀ (i : Fin 6), i.val < 4 → ∀ k, next (b i k) (b i (k+1)) = b i (k+1+1))
    (centers : ∀ i : Fin 5, H.degree (a i.castSucc) = 3)
    (outer : ∀ i : Fin 3, H.degree (b (i.castSucc.castSucc.castSucc) 5) = 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  -- The exterior faces on two successive sides of the central face agree
  -- on their common neighbor because rotating three times fixes the incoming edge.
  have glue (i : Fin 6) (hi : i.val < 3) (hc : H.degree (a (i+1)) = 3) : b (i+1) 2 = b i 5 := by
    have hj : (i+1).val < 4 := by omega
    have first : next (b i 5) (a (i+1)) = a i := by
      simpa only [show (5+1 : Fin 6) = 0 from rfl, show (0+1 : Fin 6) = 1 from rfl,b0,b1] using rb i (by omega) 5
    have third : next (a (i+1+1)) (a (i+1)) = b (i+1) 2 := by
      simpa only [show (0+1 : Fin 6) = 1 from rfl, show (1+1 : Fin 6) = 2 from rfl,b0,b1] using rb (i+1) hj 0
    have ed : H.Adj (b i 5) (a (i+1)) := by
      simpa only [show (5+1 : Fin 6) = 0 from rfl,b0] using sb i (by omega) 5
    have h := cubic_turn_cube H next edge nofix inj ed hc
    rwa [first,ra i,third] at h
  let tile : Fin 5 → Fin 6 → Fin 19 := ![![13, 10, 11, 4, 7, 6], ![10, 13, 12, 18, 16, 17], ![11, 10, 17, 14, 15, 8], ![4, 11, 8, 9, 3, 5], ![7, 4, 5, 0, 2, 1]]
  let faceAt : Fin 5 → Fin 6 → V := ![a, b 0, b 1, b 2, b 3]
  let node : Fin 19 → V := ![b 3 3, b 3 5, b 3 4, b 2 4, a 3, b 2 5, a 5, a 4, b 1 5, b 2 3, a 1, a 2, b 0 2, a 0, b 1 3, b 1 4, b 0 4, b 0 5, b 0 3]
  have read_node (f : Fin 5) (i : Fin 6) : node (tile f i) = faceAt f i := by
    fin_cases f <;> fin_cases i <;>
      first | rfl | exact (b0 0).symm | exact (b0 1).symm | exact (b0 2).symm
            | exact (b0 3).symm | exact (b1 0).symm | exact (b1 1).symm
            | exact (b1 2).symm | exact (b1 3).symm | exact (glue 0 (by decide) (centers 1)).symm
            | exact (glue 1 (by decide) (centers 2)).symm | exact (glue 2 (by decide) (centers 3)).symm
  have tile_edge (f i) : H.Adj (node (tile f i)) (node (tile f (i+1))) := by
    rw [read_node,read_node]
    fin_cases f <;> first | exact sa i | exact sb 0 (by decide) i | exact sb 1 (by decide) i | exact sb 2 (by decide) i | exact sb 3 (by decide) i
  have tile_turn (f i) : next (node (tile f i)) (node (tile f (i+1))) = node (tile f (i+1+1)) := by
    rw [read_node,read_node,read_node]
    fin_cases f <;> first | exact ra i | exact rb 0 (by decide) i | exact rb 1 (by decide) i | exact rb 2 (by decide) i | exact rb 3 (by decide) i
  let star : Fin 19 → List (Fin 19) := ![[2, 5], [2, 7], [0, 1], [5, 9], [5, 7, 11], [0, 3, 4], [7, 13], [1, 4, 6], [9, 11, 15], [3, 8], [11, 13, 17], [4, 8, 10], [13, 18], [6, 10, 12], [15, 17], [8, 14], [17, 18], [10, 14, 16], [12, 16]]
  let E (v w : Fin 19) := ∃ f i, tile f i = v ∧ tile f (i+1) = w
  let R (v w z : Fin 19) := ∃ f i, tile f i = v ∧ tile f (i+1) = w ∧ tile f (i+1+1) = z
  have on_edge : ∀ j, ∀ k ∈ star j, E j k ∨ E k j := by decide
  let needed : List (Fin 19) := [13,10,11,4,7,17,8,5]
  have on_turn : ∀ j, ∀ k ∈ star j, ∀ l ∈ star j, k ≠ l →
      R k j l ∨ R l j k ∨ (j ∈ needed ∧ ∃ m ∈ star j, (R k j m ∧ R m j l) ∨ (R l j m ∧ R m j k)) := by decide
  have directed {j k} (h : E j k) : H.Adj (node j) (node k) := by
    obtain ⟨f,i,rfl,rfl⟩ := h
    exact tile_edge f i
  have neighbor (j) (k) (h : k ∈ star j) : H.Adj (node j) (node k) := by
    rcases on_edge j k h with e | e
    · exact directed e
    · exact (directed e).symm
  have rotate {k j l} (h : R k j l) : next (node k) (node j) = node l := by
    obtain ⟨f,i,rfl,rfl,rfl⟩ := h
    exact tile_turn f i
  have one {k j l} (kj : k ∈ star j) (h : R k j l) : node k ≠ node l := by
    have n := nofix _ _ (neighbor _ _ kj).symm
    rw [rotate h] at n
    exact n.symm
  have cubic_at (j) (hj : j ∈ needed) : H.degree (node j) = 3 := by
    simp only [needed, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact centers 0 | exact centers 1 | exact centers 2 | exact centers 3
            | exact centers 4 | exact outer 0 | exact outer 1 | exact outer 2
  have two {k j m l} (hj : j ∈ needed) (kj : k ∈ star j) (h : R k j m) (g : R m j l) : node k ≠ node l := by
    have n := (neighbor_turn_order H next edge nofix inj (neighbor _ _ kj).symm).2 (cubic_at j hj)
    rw [rotate h,rotate g] at n
    exact n.symm
  apply five_hexagons_short bip node neighbor
  intro j k kj l lj kl
  rcases on_turn j k kj l lj kl with h | h | ⟨hj,m,_,⟨h,g⟩ | ⟨h,g⟩⟩
  · exact one kj h
  · exact (one lj h).symm
  · exact two hj kj h g
  · exact (two hj lj h g).symm


/-- Only eight vertices of this five-face development must have degree three:
five consecutive central vertices and the three exterior vertices at their shared sides. -/
theorem dyadic_of_hex_fan {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (next : V → V → V)
    (edge : ∀ x y, H.Adj x y → H.Adj y (next x y))
    (nofix : ∀ x y, H.Adj x y → next x y ≠ x)
    (inj : ∀ x y z, H.Adj x y → H.Adj z y → next x y = next z y → x = z)
    (a : Fin 6 → V) (b : Fin 6 → Fin 6 → V)
    (sa : ∀ i, H.Adj (a i) (a (i+1))) (ra : ∀ i, next (a i) (a (i+1)) = a (i+1+1))
    (b0 : ∀ i, b i 0 = a (i+1)) (b1 : ∀ i, b i 1 = a i)
    (sb : ∀ i k, H.Adj (b i k) (b i (k+1)))
    (rb : ∀ i k, next (b i k) (b i (k+1)) = b i (k+1+1))
    (centers : ∀ i : Fin 5, H.degree (a i.castSucc) = 3)
    (outer : ∀ i : Fin 3, H.degree (b (i.castSucc.castSucc.castSucc) 5) = 3) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  exact dyadic_of_four_sides H bip next edge nofix inj a b sa ra b0 b1
    (fun i _ => sb i) (fun i _ => rb i) centers outer

/-- A nonempty finite cubic bipartite graph with an oriented hexagonal dart
cover contains a simple cycle of length 4, 8, or 16. -/
theorem cubic_hexagons_force {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) (cubic : ∀ x, H.degree x = 3) (bip : H.IsBipartite) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1))) (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart))) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  obtain ⟨next,edge,nofix,inj,face⟩ := hex_turn_chart H p step turn cover
  obtain ⟨x,hx⟩ := (H.degree_pos_iff_exists_adj u).mp (by rw [cubic]; decide)
  obtain ⟨a,_,_,sa,ra⟩ := face u x hx
  choose b b0 b1 sb rb using (fun i : Fin 6 => face (a (i+1)) (a i) (sa i).symm)
  exact dyadic_of_hex_fan H bip next edge nofix inj a b sa ra b0 b1 sb rb (fun _ => cubic _) (fun _ => cubic _)

/-- A union bound for translates of a set of forbidden positions. -/
theorem avoid_by_permutations {A I : Type*} [Fintype A] [Fintype I]
    (bad : Finset A) (move : I → Equiv.Perm A) (room : Fintype.card I * bad.card < Fintype.card A) :
    ∃ a, ∀ i, move i a ∉ bad := by
  classical
  by_contra! hits
  let caught (i : I) := bad.map (move i).symm.toEmbedding
  have sub : (univ : Finset A) ⊆ univ.biUnion caught := by
    intro a _
    obtain ⟨i,hi⟩ := hits a
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨move i a,hi,(move i).symm_apply_apply a⟩⟩
  have bound := (card_le_card sub).trans card_biUnion_le
  simp only [caught,card_map,card_univ,sum_const,smul_eq_mul] at bound
  omega

/-- At average degree three, at most six darts with noncubic initial vertex
per marked vertex suffice if only marked vertices can have degree two. -/
theorem exceptional_darts_bound {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : Finset V) (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    (total : 2*H.edgeFinset.card = 3*Fintype.card V) :
    ∃ B : Finset H.Dart, (∀ e, e ∈ B ↔ H.degree e.fst ≠ 3) ∧ B.card ≤ 6*D.card := by
  classical
  let S : Finset V := univ.filter (fun x => H.degree x ≠ 3)
  have others : ∑ x ∈ Sᶜ, H.degree x = Sᶜ.card*3 := by
    calc
      _ = ∑ _x ∈ Sᶜ, (3 : ℕ) := sum_congr rfl (fun x hx => by simpa [S] using hx)
      _ = _ := by simp
  have balance : ∑ x ∈ S, H.degree x = 3*S.card := by
    have h := sum_add_sum_compl S (fun x => H.degree x)
    rw [others,H.sum_degrees_eq_twice_card_edges,total] at h
    have size := card_add_card_compl S
    omega
  have extra : (∑ x ∈ S, if x ∈ D then (2 : ℕ) else 0) ≤ 2*D.card := by
    rw [← sum_filter]
    have sub : S.filter (· ∈ D) ⊆ D := fun _ h => (mem_filter.mp h).2
    have size := card_le_card sub
    simp only [sum_const,smul_eq_mul]
    omega
  have costs : (∑ _x ∈ S, (4 : ℕ)) ≤ ∑ x ∈ S, (H.degree x + if x ∈ D then 2 else 0) := by
    apply sum_le_sum
    intro x hx
    have ne : H.degree x ≠ 3 := (mem_filter.mp hx).2
    by_cases h : x ∈ D
    · simp only [if_pos h]
      have := lo x
      omega
    · simp only [if_neg h,add_zero]
      have := ordinary x h
      omega
  simp only [sum_const,smul_eq_mul,sum_add_distrib,balance] at costs
  let fiber (x : V) := univ.filter (fun e : H.Dart => e.fst = x)
  refine ⟨S.biUnion fiber,?_,?_⟩
  · intro e
    simp [S,fiber]
  · have bound : (S.biUnion fiber).card ≤ ∑ x ∈ S, H.degree x := by
      simpa only [fiber,H.dart_fst_fiber_card_eq_degree] using
        (card_biUnion_le (s := S) (t := fiber))
    omega

/-- If eight translates of the darts at noncubic vertices cannot cover all the
darts, the hexagonal cover contains a locally cubic five-face patch. -/
theorem hexagons_avoiding_defects {V F : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (bip : H.IsBipartite) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1))) (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart)))
    (B : Finset H.Dart) (bad : ∀ e, e ∈ B ↔ H.degree e.fst ≠ 3)
    (room : 8*B.card < Fintype.card H.Dart) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  classical
  obtain ⟨next,edge,nofix,inj,rotate,_⟩ := hex_turn_chart_coherent H p step turn cover
  let d (z : Σ _f : F, Fin 6) : H.Dart := ⟨(p z.1 z.2, p z.1 (z.2+1)),step z.1 z.2⟩
  let e := Equiv.ofBijective d cover
  let shift (i : Fin 6) : Equiv.Perm H.Dart := e.symm.trans
    ((Equiv.sigmaCongrRight (fun _ : F => Equiv.addRight i)).trans e)
  let rev : Equiv.Perm H.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  let move : Fin 5 ⊕ Fin 3 → Equiv.Perm H.Dart
    | .inl k => shift k.castSucc
    | .inr k => ((shift k.castSucc.castSucc.castSucc).trans rev).trans (shift 5)
  obtain ⟨root,good⟩ := avoid_by_permutations B move (by simpa using room)
  let vertex (h : H.Dart) (i : Fin 6) := (shift i h).fst
  have coords (h i) : vertex h i = p (e.symm h).1 ((e.symm h).2+i) := rfl
  have second (h i) : (shift i h).snd = vertex h (i+1) := by
    change p (e.symm h).1 (((e.symm h).2+i)+1) = p (e.symm h).1 ((e.symm h).2+(i+1))
    rw [add_assoc]
  have at_zero (h : H.Dart) : vertex h 0 = h.fst := by
    rw [coords,add_zero]
    exact congrArg (fun k : H.Dart => k.fst) (e.apply_symm_apply h)
  have at_one (h : H.Dart) : vertex h 1 = h.snd := by
    rw [coords]
    exact congrArg (fun k : H.Dart => k.snd) (e.apply_symm_apply h)
  have goes (h i) : H.Adj (vertex h i) (vertex h (i+1)) := by
    simp only [coords,← add_assoc]
    exact step _ _
  have turns (h i) : next (vertex h i) (vertex h (i+1)) = vertex h (i+1+1) := by
    simp only [coords,← add_assoc]
    exact rotate _ _
  let a := vertex root
  let b (i : Fin 6) := vertex (shift i root).symm
  apply dyadic_of_hex_fan H bip next edge nofix inj a b (goes _) (turns _)
  · intro i
    exact (at_zero _).trans (second _ _)
  · intro i
    exact at_one _
  · exact fun i => goes _
  · exact fun i => turns _
  · intro i
    exact not_ne_iff.mp (fun ne => good (.inl i) ((bad _).2 ne))
  · intro i
    exact not_ne_iff.mp (fun ne => good (.inr i) ((bad _).2 ne))

/-- With average degree three and a hexagonal dart cover, all orders above
sixteen times the number of permitted degree-two vertices force C4, C8, or C16.
The marked vertices may lie on different shores. -/
theorem hexagonal_marked_bound {V F : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (p : F → Fin 6 → V)
    (step : ∀ f i, H.Adj (p f i) (p f (i+1))) (turn : ∀ f i, p f i ≠ p f (i+1+1))
    (cover : Function.Bijective (fun z : Σ _f : F, Fin 6 =>
      (⟨(p z.1 z.2, p z.1 (z.2+1)), step z.1 z.2⟩ : H.Dart)))
    (D : Finset V) (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    (total : 2*H.edgeFinset.card = 3*Fintype.card V) (size : 16*D.card < Fintype.card V) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  obtain ⟨B,bad,bound⟩ := exceptional_darts_bound H D lo ordinary total
  apply hexagons_avoiding_defects H bip p step turn cover B bad
  rw [H.dart_card_eq_twice_card_edges,total]
  omega

/-- With up to two same-shore exceptions to degree three and nonnegative Euler count,
a nonempty bipartite graph with this boundary data always has a dyadic cycle of length at most 16. -/
theorem marked_shore_dyadic {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L R D : Finset V}
    (u : V) (bip : H.IsBipartiteWith L R) (onLeft : D ⊆ L) (few : D.card ≤ 2)
    (lo : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x, x ∉ D → 3 ≤ H.degree x)
    (len : F → ℕ) (v : F → ℕ → V) (pos : ∀ f, 0 < len f)
    (period : ∀ f i, v f (i+len f) = v f i) (step : ∀ f i, H.Adj (v f i) (v f (i+1)))
    (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : H.Dart)))
    (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  rcases marked_short_or_cubic H bip onLeft few lo ordinary len v pos period step turn cover euler
      with ⟨x,w,h,h4 | h8⟩ | ⟨cubic,six⟩
  · exact ⟨x,w,h,Or.inl h4⟩
  · exact ⟨x,w,h,Or.inr (Or.inl h8)⟩
  · have fixed : len = fun _ => 6 := funext six
    subst len
    obtain ⟨p,edges,nb,darts⟩ := cyclic_hexagon_data H v period turn step cover
    exact cubic_hexagons_force H u cubic bip.isBipartite p edges nb darts

/-- Count inverse images for two families of forbidden positions. -/
theorem avoid_two_families {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (B C : Finset A) (s : I → Equiv.Perm A) (t : J → Equiv.Perm A)
    (room : Fintype.card I * B.card + Fintype.card J * C.card < Fintype.card A) :
    ∃ a, (∀ i, s i a ∉ B) ∧ ∀ j, t j a ∉ C := by
  classical
  let X := univ.biUnion (fun i => B.map (s i).symm.toEmbedding)
  let Y := univ.biUnion (fun j => C.map (t j).symm.toEmbedding)
  have nx : X.card ≤ Fintype.card I * B.card := by
    simpa [X] using (card_biUnion_le (s := (univ : Finset I)) (t := fun i => B.map (s i).symm.toEmbedding))
  have ny : Y.card ≤ Fintype.card J * C.card := by
    simpa [Y] using (card_biUnion_le (s := (univ : Finset J)) (t := fun j => C.map (t j).symm.toEmbedding))
  have ne : X ∪ Y ≠ univ := by
    intro eq
    have c := card_union_le X Y
    rw [eq,card_univ] at c
    omega
  obtain ⟨a,ha⟩ : ∃ a, a ∉ X ∪ Y := by
    by_contra! h
    exact ne (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨a,fun i h => ?_,fun j h => ?_⟩
  · apply ha
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨s i a,h,(s i).symm_apply_apply a⟩⟩)
  · apply ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_map.mpr ⟨t j a,h,(t j).symm_apply_apply a⟩⟩)

/-- In the face permutation, only five six-step returns and eight cubic vertices
are needed. Edges and distant vertices of the local development may coincide. -/
theorem short_of_mixed_orbits {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (s : Equiv.Perm H.Dart)
    (link : ∀ d, (s d).fst = d.snd) (turn : ∀ d, (s d).snd ≠ d.fst)
    (B C : Finset H.Dart) (faces : ∀ d ∉ B, (s^6) d = d)
    (verts : ∀ d ∉ C, H.degree d.fst = 3)
    (room : 5*B.card + 8*C.card < Fintype.card H.Dart) :
    ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  classical
  let rev : Equiv.Perm H.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  let side (i : ℕ) := (s^i).trans rev
  let faceMove : Unit ⊕ Fin 4 → Equiv.Perm H.Dart
    | .inl _ => Equiv.refl _
    | .inr i => side i.val
  let vertexMove : Fin 5 ⊕ Fin 3 → Equiv.Perm H.Dart
    | .inl i => s^i.val
    | .inr i => (side i.val).trans (s^5)
  obtain ⟨root,goodF,goodV⟩ := avoid_two_families B C faceMove vertexMove (by simpa using room)
  let next (a b : V) := if h : H.Adj a b then (s ⟨(a,b),h⟩).snd else a
  have edge (a b : V) (ab : H.Adj a b) : H.Adj b (next a b) := by
    let d : H.Dart := ⟨(a,b),ab⟩
    have h := (s d).adj
    rw [link] at h
    simpa only [next,dif_pos ab] using h
  have nofix (a b : V) (ab : H.Adj a b) : next a b ≠ a := by
    simpa only [next,dif_pos ab] using turn (⟨(a,b), ab⟩ : H.Dart)
  have inj (a b c : V) (ab : H.Adj a b) (cb : H.Adj c b) (eq : next a b = next c b) : a = c := by
    let u : H.Dart := ⟨(a,b),ab⟩
    let v : H.Dart := ⟨(c,b),cb⟩
    have x : (s u).fst = (s v).fst := (link u).trans (link v).symm
    have y : (s u).snd = (s v).snd := by simpa only [next,dif_pos ab,dif_pos cb] using eq
    exact congrArg (fun d : H.Dart => d.fst) (s.injective (Dart.ext _ _ (Prod.ext x y)))
  let atD (d : H.Dart) (i : Fin 6) := (s^i.val) d
  let vertex (d : H.Dart) (i : Fin 6) := (atD d i).fst
  have shift (d : H.Dart) (closed : (s^6) d = d) (i : Fin 6) :
      atD d (i+1) = s (atD d i) := by
    fin_cases i <;> simp_all only [atD, pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply] <;> rfl
  have second (d : H.Dart) (h : (s^6) d = d) (i : Fin 6) : vertex d (i+1) = (atD d i).snd :=
    (congrArg (fun t : H.Dart => t.fst) (shift d h i)).trans (link _)
  have goes (d : H.Dart) (h : (s^6) d = d) (i : Fin 6) : H.Adj (vertex d i) (vertex d (i+1)) := by
    rw [second d h i]; exact (atD d i).adj
  have rotates (d : H.Dart) (h : (s^6) d = d) (i : Fin 6) :
      next (vertex d i) (vertex d (i+1)) = vertex d (i+1+1) := by
    rw [second d h (i+1),second d h i,shift d h i]
    change (if g : H.Adj (atD d i).fst (atD d i).snd then (s ⟨_,g⟩).snd else _) = _
    rw [dif_pos (atD d i).adj]
  have center : (s^6) root = root := faces _ (goodF (.inl ()))
  have outer (i : Fin 6) (hi : i.val < 4) : (s^6) (side i.val root) = side i.val root :=
    faces _ (goodF (.inr ⟨i.val,hi⟩))
  apply dyadic_of_four_sides H bip next edge nofix inj (vertex root) (fun i => vertex (side i.val root))
    (goes _ center) (rotates _ center)
  · intro i
    exact (second root center i).symm
  · intro i
    change (s (side i.val root)).fst = _
    exact link _
  · exact fun i hi => goes _ (outer i hi)
  · exact fun i hi => rotates _ (outer i hi)
  · exact fun i => verts _ (goodV (.inl i))
  · exact fun i => verts _ (goodV (.inr i))

open Fin.NatCast in
theorem mixed_face_permutation {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] (len : F → ℕ) (v : F → ℕ → V)
    (pos : ∀ f, 0 < len f) (period : ∀ f i, v f (i+len f) = v f i)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1))) (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : H.Dart)))
    (gap : ∀ f, len f = 6 ∨ 10 ≤ len f) :
    ∃ (s : Equiv.Perm H.Dart) (B : Finset H.Dart),
      (∀ d, (s d).fst = d.snd) ∧ (∀ d, (s d).snd ≠ d.fst) ∧
      (∀ d ∉ B, (s^6) d = d) ∧ 2*B.card + 30*Fintype.card F ≤ 10*H.edgeFinset.card ∧
      6*Fintype.card F ≤ 2*H.edgeFinset.card := by
  classical
  let (f : F) : NeZero (len f) := ⟨(pos f).ne'⟩
  let d (z : Σ f, Fin (len f)) : H.Dart := ⟨(v z.1 z.2.val,v z.1 (z.2.val+1)),step z.1 z.2.val⟩
  let e := Equiv.ofBijective d cover
  let shift : Equiv.Perm (Σ f, Fin (len f)) := Equiv.sigmaCongrRight (fun f => Equiv.addRight (1 : Fin (len f)))
  let s := e.symm.trans (shift.trans e)
  have follows (f : F) (i : Fin (len f)) : s (d ⟨f,i⟩) = d ⟨f,i+1⟩ := by
    change e (shift (e.symm (e ⟨f,i⟩))) = _
    rw [e.symm_apply_apply]
    rfl
  have norm (f : F) (i : Fin (len f)) (t : ℕ) :
      v f ((i+1 : Fin (len f)).val+t) = v f (i.val+1+t) := by
    have per : Function.Periodic (fun x => v f (x+t)) (len f) :=
      fun x => by simpa only [Nat.add_right_comm] using period f (x+t)
    have shiftVal : (i+1 : Fin (len f)) = ((i.val+1 : ℕ) : Fin (len f)) := by simp
    rw [shiftVal,Fin.val_natCast]
    exact per.map_mod_nat _
  have powers (f : F) (i : Fin (len f)) (n : ℕ) :
      (s^n) (d ⟨f,i⟩) = d ⟨f,i+(n : Fin (len f))⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih,follows,Nat.cast_succ,add_assoc]
  let badF := univ.filter (fun f => len f ≠ 6)
  let fiber (f : F) := univ.image (fun i : Fin (len f) => d ⟨f,i⟩)
  let B := badF.biUnion fiber
  refine ⟨s,B,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨⟨f,i⟩,rfl⟩ := cover.2 h
    change (s (d ⟨f,i⟩)).fst = _
    rw [follows]
    exact norm f i 0
  · intro h
    obtain ⟨⟨f,i⟩,rfl⟩ := cover.2 h
    change (s (d ⟨f,i⟩)).snd ≠ _
    rw [follows]
    exact fun eq => turn f i.val ((norm f i 1).symm.trans eq).symm
  · intro h outside
    obtain ⟨⟨f,i⟩,rfl⟩ := cover.2 h
    have six : len f = 6 := by
      by_contra ne
      exact outside (mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,ne⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    have zero : (6 : Fin (len f)) = 0 := by
      apply Fin.ext
      change 6 % len f = 0
      rw [six]
    change (s^6) (d ⟨f,i⟩) = d ⟨f,i⟩
    simpa only [show ((6 : ℕ) : Fin (len f)) = 0 from zero,add_zero] using powers f i 6
  · have bound : B.card ≤ ∑ f ∈ badF, len f := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro f _
      simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := (univ : Finset (Fin (len f)))) (f := fun i => d ⟨f,i⟩))
    have cost (f : F) : 2*(if len f ≠ 6 then len f else 0) + 30 ≤ 5*len f := by
      rcases gap f with h | h <;> split_ifs <;> omega
    have total := sum_le_sum (s := (univ : Finset F)) (fun f _ => cost f)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at total
    rw [← sum_filter] at total
    have inc := length_sum_of_dart_cover H len v step cover
    change B.card ≤ ∑ f ∈ univ.filter (fun f => len f ≠ 6), len f at bound
    omega
  · have sum := sum_le_sum (s := (univ : Finset F)) (f := fun _ => 6) (g := len)
      (fun f _ => by rcases gap f with e | e <;> omega)
    have inc := length_sum_of_dart_cover H len v step cover
    simp only [sum_const,card_univ,smul_eq_mul] at sum
    omega

theorem mixed_vertex_count {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : Finset V) (low : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x ∉ D, 3 ≤ H.degree x) :
    ∃ C : Finset H.Dart, (∀ e ∉ C, H.degree e.fst = 3) ∧
      C.card + 12*Fintype.card V ≤ 8*H.edgeFinset.card + 6*D.card := by
  classical
  let S := univ.filter (fun x => H.degree x ≠ 3)
  let fiber (x : V) := univ.filter (fun e : H.Dart => e.fst = x)
  let C := S.biUnion fiber
  have bound : C.card ≤ ∑ x ∈ S, H.degree x := by
    simpa only [C,fiber,H.dart_fst_fiber_card_eq_degree] using (card_biUnion_le (s := S) (t := fiber))
  refine ⟨C,?_,?_⟩
  · intro e h
    by_contra ne
    exact h (mem_biUnion.mpr ⟨e.fst,mem_filter.mpr ⟨mem_univ _,ne⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  · have cost (x : V) : (if H.degree x ≠ 3 then H.degree x else 0) + 12 ≤
        4*H.degree x + (if x ∈ D then 6 else 0) := by
      have := low x
      by_cases hx : x ∈ D
      · split_ifs <;> omega
      · have := ordinary x hx
        split_ifs <;> omega
    have sum := sum_le_sum (s := (univ : Finset V)) (fun x _ => cost x)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at sum
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at sum
    rw [H.sum_degrees_eq_twice_card_edges] at sum
    change C.card ≤ ∑ x ∈ univ.filter (fun x => H.degree x ≠ 3), H.degree x at bound
    omega

/-- Write n, m, f for the vertex, edge and boundary counts. With m ≤ n+f+k,
absence of short dyadic cycles forces n ≤ 31k+16|D|. At average degree three
the second inequality improves 31 to 25. Boundary lengths can vary. -/
theorem mixed_euler_bound {V F : Type*} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] (bip : H.IsBipartite)
    (len : F → ℕ) (v : F → ℕ → V) (pos : ∀ f, 0 < len f)
    (period : ∀ f i, v f (i+len f) = v f i)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1))) (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val,v z.1 (z.2.val+1)),step z.1 z.2.val⟩ : H.Dart)))
    (D : Finset V) (low : ∀ x, 2 ≤ H.degree x) (ordinary : ∀ x ∉ D, 3 ≤ H.degree x)
    (k : ℕ) (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F + k) :
    (∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16)) ∨
      (Fintype.card V ≤ 31*k+16*D.card ∧
       7*Fintype.card V ≤ 25*k+4*H.edgeFinset.card+16*D.card) := by
  classical
  by_cases found : ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧
      (w.length = 4 ∨ w.length = 8 ∨ w.length = 16)
  · exact Or.inl found
  have none : ¬ ∃ x, ∃ w : H.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
    rintro ⟨x,w,cy,h | h⟩
    · exact found ⟨x,w,cy,Or.inl h⟩
    · exact found ⟨x,w,cy,Or.inr (Or.inl h)⟩
  have gap := fun f => boundary_length_gap bip (v f) (len f) (pos f) (period f) (step f) (turn f) none
  obtain ⟨s,B,link,back,six,long,total⟩ := mixed_face_permutation H len v pos period step turn cover gap
  obtain ⟨C,cubic,irregular⟩ := mixed_vertex_count H D low ordinary
  have coverBound : 2*H.edgeFinset.card ≤ 5*B.card+8*C.card := by
    by_contra! room
    rw [← H.dart_card_eq_twice_card_edges] at room
    exact found (short_of_mixed_orbits H bip s link back B C six cubic room)
  right
  constructor <;> omega

/-- A nonempty bipartite map of minimum degree three with Euler characteristic at
least minus two contains C4, C8, C16 or C32 at every order. H2 is the already
checked bounded result. The combinatorial hypothesis is the oriented dart cover. -/
theorem bipartite_euler_minus_two (bounded : H2) {V F : Type} [Fintype V] [Fintype F]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) (bip : H.IsBipartite)
    (degrees : ∀ x, 3 ≤ H.degree x) (len : F → ℕ) (v : F → ℕ → V)
    (pos : ∀ f, 0 < len f) (period : ∀ f i, v f (i+len f) = v f i)
    (step : ∀ f i, H.Adj (v f i) (v f (i+1))) (turn : ∀ f i, v f i ≠ v f (i+2))
    (cover : Function.Bijective (fun z : Σ f, Fin (len f) =>
      (⟨(v z.1 z.2.val,v z.1 (z.2.val+1)),step z.1 z.2.val⟩ : H.Dart)))
    (euler : H.edgeFinset.card ≤ Fintype.card V + Fintype.card F + 2) :
    cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H ∨ cycleGraph 16 ⊑ H ∨ cycleGraph 32 ⊑ H := by
  have low (x : V) : 2 ≤ H.degree x := (by decide : 2 ≤ 3).trans (degrees x)
  by_cases small : Fintype.card V ≤ 65
  · exact bounded V H u u small bip (low _) (low _) (fun x _ _ => degrees x)
  rcases mixed_euler_bound H bip len v pos period step turn cover ∅ low
      (fun x _ => degrees x) 2 euler with ⟨x,w,cy,h | h | h⟩ | ⟨n,_⟩
  · exact Or.inl ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨x,w,cy,h⟩)
  · exact Or.inr (Or.inl ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨x,w,cy,h⟩))
  · exact Or.inr (Or.inr (Or.inl ((cycleGraph_isContained_iff (by decide : 2 < 16)).mpr ⟨x,w,cy,h⟩)))
  · simp only [card_empty,Nat.mul_zero,Nat.add_zero] at n
    omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1 := by
  classical
  intro neg bounded V G _ _ r lo hi col
  by_cases cover : ∃ (a b : V) (J : SimpleGraph V), G.Adj a b ∧ J = G.deleteEdges {s(a,b)} ∧ J.IsBipartite ∧
      (Fintype.card V ≤ 65 ∨ ∃ (q : ℕ) (len : Fin q → ℕ) (v : Fin q → ℕ → V),
        (∀ f, 0 < len f) ∧ (∀ f i, v f (i+len f) = v f i) ∧
        (∀ f i, v f i ≠ v f (i+2)) ∧
        ∃ step : ∀ f i, J.Adj (v f i) (v f (i+1)),
          Function.Bijective (fun z : Σ f, Fin (len f) =>
            (⟨(v z.1 z.2.val, v z.1 (z.2.val+1)), step z.1 z.2.val⟩ : J.Dart)) ∧
          ∃ k : ℕ, J.edgeFinset.card ≤ Fintype.card V + q + k ∧
          31*k+32 < Fintype.card V)
  · obtain ⟨a,b,J,ab,rfl,bip,route⟩ := cover
    let J := G.deleteEdges {s(a,b)}
    obtain ⟨mindeg,ordinary,_⟩ := single_deletion_degrees G ab lo
    have lift {n k : ℕ} (big : 2 < n) (exp : 2 ≤ k) (pow : n = 2^k) (h : cycleGraph n ⊑ J) :
        ∃ (l : ℕ) (x : V) (w : G.Walk x x), 2 ≤ l ∧ w.IsCycle ∧ w.length = 2^l := by
      obtain ⟨x,w,cy,len⟩ := (SimpleGraph.cycleGraph_isContained_iff big).mp h
      exact ⟨k,x,w.mapLe (G.deleteEdges_le _),exp,cy.mapLe _,by simpa using len.trans pow⟩
    rcases route with small | ⟨q,len,v,pos,period,turn,step,darts,k,euler,room⟩
    · rcases bounded V J a b small bip (mindeg _) (mindeg _) ordinary with h | h | h | h
      · exact lift (k := 2) (by decide) (by decide) rfl h
      · exact lift (k := 3) (by decide) (by decide) rfl h
      · exact lift (k := 4) (by decide) (by decide) rfl h
      · exact lift (k := 5) (by decide) (by decide) rfl h
    · let D : Finset V := {a,b}
      have few : D.card ≤ 2 := by simp [D,ab.ne]
      have lower (x : V) (hx : x ∉ D) : 3 ≤ J.degree x := by
        have ends : x ≠ a ∧ x ≠ b := by simpa [D] using hx
        exact ordinary x ends.1 ends.2
      have budget : J.edgeFinset.card ≤ Fintype.card V + Fintype.card (Fin q) + k := by
        rw [Fintype.card_fin]
        exact (edge_card_irrel J _ _).le.trans euler
      rcases mixed_euler_bound J bip len v pos period step turn darts D mindeg lower k budget with
          ⟨x,w,cy,h4 | h8 | h16⟩ | ⟨n,_⟩
      · exact dyadic_of_short_subgraph (G.deleteEdges_le _) ⟨x,w,cy,Or.inl h4⟩
      · exact dyadic_of_short_subgraph (G.deleteEdges_le _) ⟨x,w,cy,Or.inr h8⟩
      · exact ⟨4,x,w.mapLe (G.deleteEdges_le _),by decide,cy.mapLe _,by simpa using h16⟩
      · omega
  · exact neg V G r lo hi col cover

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R2
