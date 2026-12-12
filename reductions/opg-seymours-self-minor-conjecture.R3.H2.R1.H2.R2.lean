import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R2
-- Credit: @nikcron

/-!
# Branching graphs with finite blocks

Theorem bounded_block_model is unconditional. A connected locally
finite infinite graph admits a contracting self-minor if its blocks
are finite and have uniformly bounded feedback vertex number. One
can prescribe a finite set of vertices to remain in their own branches.
The bound is per block, even when infinitely many disjoint cycles occur.

Theorem modular_block_model also allows dense blocks. After deleting
a bounded number of vertices per block, require only a fixed bound on
the modular width of each remaining block. In particular these may
be cliques or complete multipartite graphs of arbitrary size.
The convention here includes a single edge as a nontrivial block.

For the reduction, a single infinite connected region with finite
boundary and only finite blocks suffices, given four-colour finite graph
minor comparison. The rest of the graph stays fixed. There is no bound on the sizes of the
blocks, the number of ends, the number of disjoint rays, or the number
of branches at successive cut vertices.

For a side separated by one entrance, peel off all the infinite
branches beyond its first cut vertices. What remains is a finite
piece. Mark each vertex by two bits, adjacency to the entrance and
the existence of an infinite branch beyond it. Group all the branches
at one cut vertex together. This gives independent recursive choices
for different exits using a fixed palette even at unbounded degrees.

An increasing-pair argument finds a side in which every piece can
be matched inside every smaller side. Move the initial piece strictly
inward, then send its children independently down the selected exits.
Contract the intervening gaps onto the corresponding entrance branches.
For any one vertex the recursion terminates by distance, although the
decomposition tree is infinite.

Theorem from_blocks transfers labelled comparison from finite
2-connected graphs to every graph in a hereditary class. Its core is
a minimal bad sequence argument. Every rooted fibre of a root block is
a smaller predecessor and can itself serve as a label on that block.
This gives forest comparison starting from edges, and apex_step lets
us put back exceptional vertices. The finite graphs left in H1 are 2-connected.
In the i-th graph, every deletion of at most i vertices must leave a
block of modular width greater than i. The H2 graphs have an infinite
2-connected induced subgraph in every infinite connected region with
finite boundary.

The remaining finite comparison is a special case of Robertson and Seymour,
Graph Minors XXIII, Theorem 1.7.
https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf
The shift idea for trees is related to Pott, The self-minor conjecture
for infinite trees.
https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm351.pdf
-/

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R2
open OMA.R_opg_seymours_self_minor_conjecture_R3 (closer_neighbor)
variable {V : Type} {G : SimpleGraph V}

/-! ## Separations of order one

A side S with entrance a does not contain a, and the only vertex outside
S that a vertex of S can see is a. Several components can use the same
entrance. We always move them together.
-/

theorem entrance_on_walk {S : Set V} {a x y : V}
    (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a)
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) : a ∈ p.support := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v w e p ih =>
    rw [Walk.support_cons]
    rcases gate u hx v e with hv | rfl
    · exact List.mem_cons_of_mem _ (ih hv hy)
    exact List.mem_cons_of_mem _ p.start_mem_support

theorem entrance_dist (conn : G.Connected) {S : Set V} {a x y : V}
    (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a)
    (hx : x ∈ S) (hy : y ∉ S) : G.dist x y = G.dist x a + G.dist a y := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
  obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp (entrance_on_walk gate p hx hy)
  rw [Walk.length_append] at hp
  exact le_antisymm conn.dist_triangle ((Nat.add_le_add (dist_le q) (dist_le r)).trans hp.le)

/-- Removing one or more subtrees from a side leaves its entrance
connected to every retained vertex, provided the subtrees can only be
entered through their own attachment vertex. -/
theorem connected_trim (conn : G.Connected) {a : V} {S T : Set V}
    (ha : a ∉ S) (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a)
    (ts : T ⊆ S)
    (cut : ∀ x ∈ S, x ∉ T → ∃ D ⊆ S, x ∈ D ∧ Disjoint D T ∧
      ∃ b ∉ D, ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = b) :
    (G.induce (insert a T)).Connected := by
  let L := G.induce (insert a T)
  let r : ↥(insert a T) := ⟨a,Or.inl rfl⟩
  suffices reach : ∀ (v : V) (hv : v ∈ insert a T), L.Reachable ⟨v,hv⟩ r by
    exact (L.connected_iff_exists_forall_reachable.mpr ⟨r,fun x => (reach x x.property).symm⟩)
  intro v hv
  induction h : G.dist v a using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases eq : v = a
    · subst v
      exact Reachable.rfl
    have vt : v ∈ T := (show v = a ∨ v ∈ T from hv).resolve_left eq
    obtain ⟨w,e,short⟩ := closer_neighbor G conn eq
    have hw : w ∈ insert a T := by
      rcases gate v (ts vt) w e with ws | wa
      · right
        by_contra wn
        obtain ⟨D,ds,wd,dt,b,bn,bd⟩ := cut w ws wn
        have vb : v = b := (bd w wd v e.symm).resolve_left
          (fun vd => Set.disjoint_left.mp dt vd vt)
        have dw := entrance_dist conn bd wd (show a ∉ D from fun m => ha (ds m))
        rw [← vb] at dw
        omega
      exact Or.inl wa
    exact (show L.Adj ⟨v,hv⟩ ⟨w,hw⟩ from e).reachable.trans
      (ih (G.dist w a) (by omega) w hw rfl)

/-- The set of vertices skipped on the way from a to the entrance
of a smaller side can be absorbed into the branch for a. -/
theorem connector (conn : G.Connected) {a b : V} {S D : Set V}
    (ha : a ∉ S) (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a)
    (ds : D ⊆ S) (bn : b ∉ D)
    (bd : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = b) :
    (G.induce (insert a (S \ D))).Connected := by
  refine connected_trim conn ha gate sdiff_subset ?_
  intro x xs xn
  exact ⟨D,ds,Classical.byContradiction fun h => xn ⟨xs,h⟩,
    Set.disjoint_left.mpr fun _ d h => h.2 d,b,bn,bd⟩

/-- Thin out any preordered family of regions to one below which
every required comparison is possible in every subregion. We only
need the increasing-pair property for a sequence, even without
transitivity of the comparison. -/
theorem recurrent {I : Type} [Nonempty I] (R : I → I → Prop)
    (good : WellQuasiOrdered R) (A : I → Set V) :
    ∃ top : I, ∀ i j, A i ⊆ A top → A j ⊆ A top → ∃ k, A k ⊆ A j ∧ R i k := by
  classical
  by_contra! h
  choose x y hx hy bad using h
  let f : ℕ → I := Nat.rec (Classical.arbitrary I) (fun _ z => y z)
  have dec : Antitone (A ∘ f) := antitone_nat_of_succ_le fun n => hy (f n)
  obtain ⟨m,n,lt,e⟩ := good (x ∘ f)
  exact bad (f m) (x (f n)) ((hx (f n)).trans (dec (show m+1 ≤ n from lt))) e

/-! ## Recursive assembly

Each state compares two rooted sides. All choices of later states
are made before the recursion. The distance from a vertex to the current
entrance decreases at each descent, so every final branch is built in
finitely many steps. There is no bound on the number of children.
-/

theorem build_branches {I : Type} (X P : I → Set V) (E : I → I → Prop)
    (M : I → V → Set V) (d : I → V → ℕ)
    (dec : ∀ i j, E i j → ∀ u ∈ X j, d j u < d i u)
    (off : ∀ i j, E i j → Disjoint (P i) (X j))
    (sep : ∀ i j k, E i j → E i k → j ≠ k → Disjoint (X j) (X k)) :
    ∃ B : I → V → Set V, (∀ i u, u ∈ P i → B i u = M i u) ∧
      ∀ i j, E i j → ∀ u ∈ X j, B i u = B j u := by
  classical
  let W := measure (fun p : I × V => d p.1 p.2)
  let step (p : I × V) (f : ∀ q, W.rel q p → Set V) : Set V :=
    if h : ∃ j, E p.1 j ∧ p.2 ∈ X j then
      f (h.choose,p.2) (dec _ _ h.choose_spec.1 _ h.choose_spec.2)
    else M p.1 p.2
  let B (i : I) (u : V) := W.wf.fix (C := fun _ => Set V) step (i,u)
  have unfoldB (i u) : B i u = if h : ∃ j, E i j ∧ u ∈ X j then
      B h.choose u else M i u :=
    W.wf.fix_eq (C := fun _ => Set V) step (i,u)
  refine ⟨B,?_,?_⟩
  · intro i u hu
    have none : ¬∃ j, E i j ∧ u ∈ X j := by
      rintro ⟨j,e,h⟩
      exact Set.disjoint_left.mp (off _ _ e) hu h
    rw [unfoldB,dif_neg none]
  · intro i j e u hu
    have has : ∃ k, E i k ∧ u ∈ X k := ⟨j,e,hu⟩
    have eq : has.choose = j := by
      by_contra ne
      exact Set.disjoint_left.mp (sep _ _ _ has.choose_spec.1 e ne) has.choose_spec.2 hu
    rw [unfoldB,dif_pos has,eq]

/-- Every branch of a child state lives entirely in the region reserved
for it, and meets the prescribed host entrance when required. -/
theorem assemble {I : Type} (conn : G.Connected) (X Y P : I → Set V) (a b : I → V)
    (E : I → I → Prop) (M : I → V → Set V)
    (outside : ∀ i, a i ∉ X i)
    (gate : ∀ i, ∀ u ∈ X i, ∀ v, G.Adj u v → v ∈ X i ∨ v = a i)
    (piece : ∀ i, P i ⊆ X i)
    (cover : ∀ i, ∀ x ∈ X i, x ∉ P i → ∃ j, E i j ∧ x ∈ X j)
    (edge : ∀ i j, E i j → X j ⊆ X i ∧ Y j ⊆ Y i ∧ a j ∈ P i ∧
      b j ∈ M i (a j) ∧ Disjoint (P i) (X j) ∧ ∀ u ∈ P i, Disjoint (M i u) (Y j))
    (fork : ∀ i j k, E i j → E i k → j ≠ k → Disjoint (X j) (X k) ∧ Disjoint (Y j) (Y k))
    (loc : ∀ i, ∀ x ∈ P i, M i x ⊆ Y i ∧ (G.induce (M i x)).Connected)
    (dis : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M i x) (M i y))
    (adj : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ z ∈ M i x, ∃ w ∈ M i y, G.Adj z w)
    (root : ∀ i, ∀ x ∈ P i, G.Adj x (a i) → ∃ z ∈ M i x, G.Adj z (b i)) :
    ∃ B : I → V → Set V,
      (∀ i, ∀ x ∈ X i, B i x ⊆ Y i ∧ (G.induce (B i x)).Connected) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (B i x) (B i y)) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ z ∈ B i x, ∃ w ∈ B i y, G.Adj z w) ∧
      (∀ i, ∀ x ∈ X i, G.Adj x (a i) → ∃ z ∈ B i x, G.Adj z (b i)) := by
  classical
  let d (i : I) (x : V) := G.dist x (a i)
  have dec (i j) (h : E i j) (x) (hx : x ∈ X j) : d j x < d i x := by
    obtain ⟨sub,_,m,_⟩ := edge i j h
    have ne : a j ≠ a i := fun e => outside i (e ▸ piece i m)
    have gt := conn.pos_dist_of_ne ne
    unfold d
    rw [entrance_dist conn (gate j) hx (show a i ∉ X j from fun y => outside i (sub y))]
    exact Nat.lt_add_of_pos_right gt
  obtain ⟨B,onP,onC⟩ := build_branches X P E M d dec
    (fun i j e => (edge i j e).2.2.2.2.1)
    (fun i j k e f ne => (fork i j k e f ne).1)
  have inside (i) (x) (hx : x ∈ X i) : B i x ⊆ Y i ∧ (G.induce (B i x)).Connected := by
    induction hd : d i x using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases xp : x ∈ P i
      · rw [onP i x xp]
        exact loc i x xp
      obtain ⟨j,e,hj⟩ := cover i x hx xp
      rw [onC i j e x hj]
      obtain ⟨sub,c⟩ := ih (d j x) ((dec i j e x hj).trans_eq hd) j hj rfl
      exact ⟨sub.trans (edge i j e).2.1,c⟩
  have contact (i) (x) (hx : x ∈ X i) (e : G.Adj x (a i)) : ∃ z ∈ B i x, G.Adj z (b i) := by
    have xp : x ∈ P i := by
      by_contra no
      obtain ⟨j,h,hj⟩ := cover i x hx no
      rcases gate j x hj _ e with m | eq
      · exact outside i ((edge i j h).1 m)
      exact outside i (eq.symm ▸ piece i (edge i j h).2.2.1)
    rw [onP i x xp]
    exact root i x xp e
  have separate (i) (x) (xp : x ∈ P i) (y) (hy : y ∈ X i) (ne : x ≠ y) :
      Disjoint (B i x) (B i y) := by
    rw [onP i x xp]
    by_cases yp : y ∈ P i
    · rw [onP i y yp]
      exact dis i x xp y yp ne
    obtain ⟨j,e,hj⟩ := cover i y hy yp
    rw [onC i j e y hj]
    exact ((edge i j e).2.2.2.2.2 x xp).mono_right (inside j y hj).1
  have child_edge (i j) (e : E i j) (x) (hx : x ∈ X j) (y) (hy : y ∉ X j)
      (xy : G.Adj x y) : ∃ z ∈ B i x, ∃ w ∈ B i y, G.Adj z w := by
    have eq := (gate j x hx y xy).resolve_left hy
    subst y
    rw [onC i j e x hx,onP i _ (edge i j e).2.2.1]
    obtain ⟨z,hz,h⟩ := contact j x hx xy
    exact ⟨z,hz,b j,(edge i j e).2.2.2.1,h⟩
  refine ⟨B,inside,?_,?_,contact⟩
  · intro i x hx y hy ne
    induction hd : d i x using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases xp : x ∈ P i
      · exact separate i x xp y hy ne
      by_cases yp : y ∈ P i
      · exact (separate i y yp x hx ne.symm).symm
      obtain ⟨j,e,hj⟩ := cover i x hx xp
      obtain ⟨k,f,hk⟩ := cover i y hy yp
      rw [onC i j e x hj,onC i k f y hk]
      by_cases eq : j = k
      · subst k
        exact ih (d j x) ((dec i j e x hj).trans_eq hd) j hj hk rfl
      exact (fork i j k e f eq).2.mono (inside j x hj).1 (inside k y hk).1
  · intro i x hx y hy xy
    induction hd : d i x using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases xp : x ∈ P i
      · by_cases yp : y ∈ P i
        · rw [onP i x xp,onP i y yp]
          exact adj i x xp y yp xy
        obtain ⟨j,e,hj⟩ := cover i y hy yp
        have xn := Set.disjoint_left.mp (edge i j e).2.2.2.2.1 xp
        obtain ⟨v,hv,u,hu,vu⟩ := child_edge i j e y hj x xn xy.symm
        exact ⟨u,hu,v,hv,vu.symm⟩
      obtain ⟨j,e,hj⟩ := cover i x hx xp
      by_cases h : y ∈ X j
      · rw [onC i j e x hj,onC i j e y h]
        exact ih (d j x) ((dec i j e x hj).trans_eq hd) j hj h rfl
      exact child_edge i j e x hj y h xy

/-- Move the whole side into a strictly deeper side. The exterior
stays fixed except at the entrance, where we contract the gap. -/
theorem finish_side (conn : G.Connected) {a b : V} {X Y : Set V} {B : V → Set V}
    (outside : a ∉ X) (gate : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ X ∨ v = a)
    (sub : Y ⊆ X) (bt : b ∈ X) (bn : b ∉ Y)
    (g : ∀ u ∈ Y, ∀ v, G.Adj u v → v ∈ Y ∨ v = b)
    (loc : ∀ x ∈ X, B x ⊆ Y ∧ (G.induce (B x)).Connected)
    (dis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x) (B y))
    (adj : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w)
    (root : ∀ x ∈ X, G.Adj x a → ∃ z ∈ B x, G.Adj z b) :
    ∃ C, IsSelfMinorModel G C ∧ (∃ x, (C x).Nontrivial) ∧ ∀ x ∉ X, x ∈ C x := by
  classical
  let C (x : V) := if x ∈ X then B x else if x = a then insert a (X \ Y) else {x}
  have same (x) (hx : x ∈ X) : C x = B x := if_pos hx
  have special : C a = insert a (X \ Y) := by simp [C,outside]
  have regular (x) (hx : x ∉ X) (ne : x ≠ a) : C x = {x} := by simp [C,hx,ne]
  have fixed (x) (hx : x ∉ X) : x ∈ C x := by
    by_cases h : x = a
    · subst x
      rw [special]
      exact Or.inl rfl
    rw [regular x hx h]
    rfl
  have used (x) (hx : x ∉ X) {z} (hz : z ∈ C x) : z = x ∨ x = a ∧ z ∈ X \ Y := by
    by_cases h : x = a
    · subst x
      rw [special] at hz
      exact Or.imp_right (fun k => ⟨rfl,k⟩) hz
    rw [regular x hx h] at hz
    exact .inl hz
  have mixed (x) (hx : x ∈ X) (y) (hy : y ∉ X) : Disjoint (C x) (C y) := by
    rw [same x hx]
    apply Set.disjoint_left.mpr
    intro z zx zy
    have m := (loc x hx).1 zx
    rcases used y hy zy with rfl|⟨_,_,n⟩
    · exact hy (sub m)
    exact n m
  have bsp : b ∈ C a := special.symm ▸ (show b ∈ insert a (X \ Y) from Or.inr ⟨bt,bn⟩)
  have link (x) (hx : x ∈ X) (y) (hy : y ∉ X) (e : G.Adj x y) :
      ∃ z ∈ C x, ∃ w ∈ C y, G.Adj z w := by
    have eq := (gate x hx y e).resolve_left hy
    subst y
    rw [same x hx]
    obtain ⟨z,hz,h⟩ := root x hx e
    exact ⟨z,hz,b,bsp,h⟩
  refine ⟨C,⟨?_,?_,?_⟩,⟨a,a,fixed a outside,b,bsp,fun e => outside (e ▸ bt)⟩,fixed⟩
  · intro x
    by_cases hx : x ∈ X
    · rw [same x hx]
      exact (loc x hx).2
    by_cases h : x = a
    · subst x
      rw [special]
      exact connector conn outside gate sub bn g
    rw [regular x hx h]
    exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · rw [same x hx,same y hy]
      exact dis x hx y hy ne
    · exact mixed x hx y hy
    · exact (mixed y hy x hx).symm
    apply Set.disjoint_left.mpr
    intro z zx zy
    rcases used x hx zx with eq|⟨ha,h,_⟩ <;> rcases used y hy zy with eq'|⟨hb,k,_⟩
    · exact ne (eq.symm.trans eq')
    · exact hx (eq ▸ k)
    · exact hy (eq' ▸ h)
    exact ne (ha.trans hb.symm)
  · intro x y e
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · rw [same x hx,same y hy]
      exact adj x hx y hy e
    · exact link x hx y hy e
    · obtain ⟨v,hv,u,hu,vu⟩ := link y hy x hx e.symm
      exact ⟨u,hu,v,hv,vu.symm⟩
    exact ⟨x,fixed x hx,y,fixed y hy,e⟩

/-! ## Moving a tree of pieces

The two labels are adjacency to the entrance and the presence of a
child side. We only need preservation in the forward direction. Children
at the same vertex are grouped, so there is no arity bound and no
ordering on the children. The pieces themselves need not be connected.
-/

set_option maxHeartbeats 3200000 in
theorem tree_model {I : Type} [Nonempty I] (conn : G.Connected)
    (a : I → V) (X P : I → Set V) (D : I → V → Set V)
    (outside : ∀ i, a i ∉ X i)
    (gate : ∀ i, ∀ u ∈ X i, ∀ v, G.Adj u v → v ∈ X i ∨ v = a i)
    (ps : ∀ i, P i ⊆ X i)
    (hasChild : ∀ i, ∃ x ∈ P i, (D i x).Nonempty)
    (inside : ∀ i, ∀ x ∈ P i, D i x ⊆ X i ∧ Disjoint (P i) (D i x))
    (split : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (D i x) (D i y))
    (cover : ∀ i, ∀ x ∈ X i, x ∉ P i → ∃ y ∈ P i, x ∈ D i y)
    (child : ∀ i, ∀ x ∈ P i, (D i x).Nonempty → ∃ j, a j = x ∧ X j = D i x)
    (good : WellQuasiOrdered fun i j => ∃ M : V → Set V,
      (∀ x ∈ P i, M x ⊆ P j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ P i, ∃ z ∈ M x, (G.Adj x (a i) → G.Adj z (a j)) ∧
        ((D i x).Nonempty → (D j z).Nonempty)) :
    ∃ i : I, ∃ B, IsSelfMinorModel G B ∧ (∃ x, (B x).Nontrivial) ∧ ∀ x ∉ X i, x ∈ B x := by
  classical
  let R (i j : I) := ∃ M : V → Set V,
      (∀ x ∈ P i, M x ⊆ P j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ P i, ∃ z ∈ M x, (G.Adj x (a i) → G.Adj z (a j)) ∧
        ((D i x).Nonempty → (D j z).Nonempty)
  let A (i) := insert (a i) (X i)
  have lower (i) : ∃ j, A j ⊆ X i := by
    obtain ⟨x,hx,num⟩ := hasChild i
    obtain ⟨j,hj,h⟩ := child i x hx num
    exact ⟨j,by rw [show A j = insert x (D i x) by simp [A,hj,h]]
                exact insert_subset (ps i hx) (inside i x hx).1⟩
  have up (i) : X i ⊆ A i := subset_insert _ _
  obtain ⟨t,recur⟩ := recurrent R good A
  have deep (i j) (hi : A i ⊆ A t) (hj : A j ⊆ A t) : ∃ k, A k ⊆ X j ∧ R i k := by
    obtain ⟨h,hh⟩ := lower j
    obtain ⟨k,sub,r⟩ := recur i h hi (hh.trans ((up j).trans hj))
    exact ⟨k,sub.trans hh,r⟩
  let J := {p : I × I // A p.1 ⊆ A t ∧ A p.2 ⊆ A t ∧ R p.1 p.2}
  let l (s : J) := s.val.1
  let r (s : J) := s.val.2
  obtain ⟨start,st,mt⟩ := deep t t Subset.rfl Subset.rfl
  let s₀ : J := ⟨(t,start),Subset.rfl,st.trans (up t),mt⟩
  let : Nonempty J := ⟨s₀⟩
  choose M loc dis adj mark using fun s : J => (show R (l s) (r s) from s.property.2.2)
  choose! f hf hr hd using mark
  have fp (s : J) (x) (hx : x ∈ P (l s)) : f s x ∈ P (r s) := (loc s x hx).1 (hf s x hx)
  have diff (s : J) (x) (hx : x ∈ P (l s)) (y) (hy : y ∈ P (l s)) (n : x ≠ y) :
      f s x ≠ f s y := fun e => Set.disjoint_left.mp (dis s x hx y hy n)
        (hf s x hx) (e.symm ▸ hf s y hy)
  have advance (s : J) (x) (hx : x ∈ P (l s)) (act : (D (l s) x).Nonempty) :
      ∃ q : J, a (l q) = x ∧ X (l q) = D (l s) x ∧ A (r q) ⊆ D (r s) (f s x) := by
    obtain ⟨i,ai,xi⟩ := child (l s) x hx act
    obtain ⟨j,aj,xj⟩ := child (r s) _ (fp s x hx) (hd s x hx act)
    have si : A i ⊆ A t := by
      have sub : A i ⊆ X (l s) := by
        unfold A
        rw [ai,xi]
        exact insert_subset (ps _ hx) (inside _ _ hx).1
      exact sub.trans ((up _).trans s.property.1)
    have sj : A j ⊆ A t := by
      have sub : A j ⊆ X (r s) := by
        unfold A
        rw [aj,xj]
        exact insert_subset (ps _ (fp s x hx)) (inside _ _ (fp s x hx)).1
      exact sub.trans ((up _).trans s.property.2.1)
    obtain ⟨k,sub,hit⟩ := deep i j si sj
    exact ⟨⟨(i,k),si,sub.trans ((up j).trans sj),hit⟩,ai,xi,xj ▸ sub⟩
  choose! next an xn sn using advance
  let E (s q : J) := ∃ x ∈ P (l s), (D (l s) x).Nonempty ∧ next s x = q
  let T (s : J) (x) := D (r s) (f s x)
  let W (s : J) (x) := X (r (next s x))
  let B (s : J) (x) := M s x ∪ {z | z ∈ T s x ∧ z ∉ W s x ∧ (D (l s) x).Nonempty}
  have msub (s x) : M s x ⊆ B s x := subset_union_left
  have tw (s : J) (x) (hx : x ∈ P (l s)) (act : (D (l s) x).Nonempty) :
      W s x ⊆ T s x := (up _).trans (sn s x hx act)
  have td (s : J) (x) (hx : x ∈ P (l s)) (y) (hy : y ∈ P (l s)) (n : x ≠ y) :
      Disjoint (T s x) (T s y) :=
    split _ _ (fp s x hx) _ (fp s y hy) (diff s x hx y hy n)
  have md (s : J) (x) (hx : x ∈ P (l s)) (y) (hy : y ∈ P (l s)) :
      Disjoint (M s x) (T s y) :=
    (inside _ _ (fp s y hy)).2.mono_left (loc s x hx).1
  have localB (s : J) (x) (hx : x ∈ P (l s)) :
      B s x ⊆ X (r s) ∧ (G.induce (B s x)).Connected := by
    refine ⟨union_subset ((loc s x hx).1.trans (ps _))
      (fun _ h => (inside _ _ (fp s x hx)).1 h.1),?_⟩
    by_cases act : (D (l s) x).Nonempty
    · obtain ⟨j,aj,xj⟩ := child _ _ (fp s x hx) (hd s x hx act)
      have join : (G.induce (insert (f s x) (T s x \ W s x))).Connected := by
        have sub := tw s x hx act
        change X j = T s x at xj
        rw [← aj,← xj]
        rw [← xj] at sub
        exact connector conn (outside j) (gate j) sub (outside _) (gate (r (next s x)))
      have eq : B s x = M s x ∪ insert (f s x) (T s x \ W s x) := by
        unfold B
        simp only [act,and_true]
        rw [union_insert,insert_eq_of_mem (show f s x ∈ M s x ∪ (T s x \ W s x)
          from Or.inl (hf s x hx))]
        rfl
      rw [eq]
      exact induce_union_connected (loc s x hx).2.preconnected join.preconnected
        ⟨_,hf s x hx,Or.inl rfl⟩
    have eq : B s x = M s x := by
      apply Set.Subset.antisymm _ (msub s x)
      rintro z (h|⟨_,_,yes⟩)
      · exact h
      exact (act yes).elim
    rw [eq]
    exact (loc s x hx).2
  have edges (s q) (e : E s q) :
      X (l q) ⊆ X (l s) ∧ X (r q) ⊆ X (r s) ∧ a (l q) ∈ P (l s) ∧
      a (r q) ∈ B s (a (l q)) ∧ Disjoint (P (l s)) (X (l q)) ∧
      ∀ u ∈ P (l s), Disjoint (B s u) (X (r q)) := by
    obtain ⟨x,hx,act,rfl⟩ := e
    rw [an s x hx act,xn s x hx act]
    have ax : a (r (next s x)) ∈ T s x := sn s x hx act (mem_insert _ _)
    refine ⟨(inside _ _ hx).1,(tw s x hx act).trans (inside _ _ (fp s x hx)).1,
      hx,Or.inr ⟨ax,outside _,act⟩,(inside _ _ hx).2,?_⟩
    intro u hu
    apply Set.disjoint_left.mpr
    rintro z (h|⟨t,n,_⟩) zw
    · exact Set.disjoint_left.mp (md s u hu x hx) h (tw s x hx act zw)
    by_cases eq : u = x
    · subst u
      exact n zw
    exact Set.disjoint_left.mp (td s u hu x hx eq) t (tw s x hx act zw)
  have forks (s q w) (e : E s q) (g : E s w) (ne : q ≠ w) :
      Disjoint (X (l q)) (X (l w)) ∧ Disjoint (X (r q)) (X (r w)) := by
    obtain ⟨x,hx,cx,rfl⟩ := e
    obtain ⟨y,hy,cy,rfl⟩ := g
    have n : x ≠ y := fun eq => ne (congrArg (next s) eq)
    rw [xn s x hx cx,xn s y hy cy]
    exact ⟨split _ x hx y hy n,(td s x hx y hy n).mono (tw s x hx cx) (tw s y hy cy)⟩
  have allDis (s : J) (x) (hx : x ∈ P (l s)) (y) (hy : y ∈ P (l s)) (ne : x ≠ y) :
      Disjoint (B s x) (B s y) := by
    apply Set.disjoint_left.mpr
    rintro z (h|⟨h,_⟩) (k|⟨k,_⟩)
    · exact Set.disjoint_left.mp (dis s x hx y hy ne) h k
    · exact Set.disjoint_left.mp (md s x hx y hy) h k
    · exact Set.disjoint_left.mp (md s y hy x hx) k h
    exact Set.disjoint_left.mp (td s x hx y hy ne) h k
  have allAdj (s : J) (x) (hx : x ∈ P (l s)) (y) (hy : y ∈ P (l s)) (xy : G.Adj x y) :
      ∃ z ∈ B s x, ∃ w ∈ B s y, G.Adj z w := by
    obtain ⟨z,hz,w,hw,e⟩ := adj s x hx y hy xy
    exact ⟨z,msub s x hz,w,msub s y hw,e⟩
  have allRoot (s : J) (x) (hx : x ∈ P (l s)) (h : G.Adj x (a (l s))) :
      ∃ z ∈ B s x, G.Adj z (a (r s)) := ⟨_,msub _ _ (hf s x hx),hr s x hx h⟩
  have allCover (s : J) (x) (h : x ∈ X (l s)) (n : x ∉ P (l s)) :
      ∃ q, E s q ∧ x ∈ X (l q) := by
    obtain ⟨y,hy,d⟩ := cover _ x h n
    have act : (D (l s) y).Nonempty := ⟨x,d⟩
    exact ⟨_,⟨y,hy,act,rfl⟩,by rwa [xn s y hy act]⟩
  obtain ⟨C,c,d,e,m⟩ := assemble conn (X ∘ l) (X ∘ r) (P ∘ l) (a ∘ l) (a ∘ r) E B
    (fun s => outside _) (fun s => gate _) (fun s => ps _) allCover edges forks
    localB allDis allAdj allRoot
  refine ⟨t,?_⟩
  exact finish_side conn (outside t) (gate t) ((up start).trans st)
    (st (mem_insert _ _)) (outside start) (gate start) (c s₀) (d s₀) (e s₀) (m s₀)

/-! ## Detecting a block

For each x take the union D x of all sides inside S with entrance x.
The vertices not behind any such entrance form P. Every other vertex
has a nearest separating entrance, which belongs to P.
-/

theorem partition_at (conn : G.Connected) {S : Set V} {a : V} (ha : a ∉ S) :
    ∃ (P : Set V) (D : V → Set V), P ⊆ S ∧
      (∀ x ∈ P, D x ⊆ S ∧ Disjoint P (D x) ∧
        ∀ u ∈ D x, ∀ v, G.Adj u v → v ∈ D x ∨ v = x) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (D x) (D y)) ∧
      (∀ u ∈ S, u ∉ P → ∃ x ∈ P, u ∈ D x) ∧
      (∀ b ∈ S, ∀ T ⊆ S, b ∉ T →
        (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T ∨ v = b) → Disjoint P T) := by
  classical
  let D (x : V) := {u | ∃ T ⊆ S, u ∈ T ∧ x ∉ T ∧
    ∀ z ∈ T, ∀ w, G.Adj z w → w ∈ T ∨ w = x}
  have sub (x) : D x ⊆ S := by
    rintro u ⟨_,h,m,_⟩
    exact h m
  have out (x) : x ∉ D x := by
    rintro ⟨_,_,m,n,_⟩
    exact n m
  have gate (x) : ∀ u ∈ D x, ∀ v, G.Adj u v → v ∈ D x ∨ v = x := by
    rintro u ⟨T,ts,hu,n,k⟩ v e
    exact (k u hu v e).imp_left fun h => ⟨T,ts,h,n,k⟩
  have closer {x y} (h : x ∈ D y) : G.dist y a < G.dist x a := by
    have ne : x ≠ y := by rintro rfl; exact out x h
    have e := entrance_dist conn (gate y) h (fun m => ha (sub y m))
    rw [e]
    exact Nat.lt_add_of_pos_left (conn.pos_dist_of_ne ne)
  have nest {x y} (h : x ∈ D y) : D x ⊆ D y := by
    have avoid : y ∉ D x := fun hy => (closer hy).not_ge (closer h).le
    intro u hu
    refine ⟨D x ∪ D y,union_subset (sub x) (sub y),Or.inl hu,
      fun m => m.elim avoid (out y),?_⟩
    rintro z (m|m) w e
    · exact Or.inl ((gate x z m w e).elim Or.inl (fun eq => Or.inr (eq.symm ▸ h)))
    exact (gate y z m w e).imp_left Or.inr
  let P := {u ∈ S | ∀ x ∈ S, u ∉ D x}
  have ps : P ⊆ S := fun _ h => h.1
  have off (x) (hx : x ∈ S) : Disjoint P (D x) :=
    Set.disjoint_left.mpr fun _ m => m.2 x hx
  refine ⟨P,D,ps,fun x h => ⟨sub x,off _ (ps h),gate x⟩,?_,?_,?_⟩
  · intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z zx zy
    have closed {u v} (h : u ∈ D x ∩ D y) (e : G.Adj u v) : v ∈ D x ∩ D y := by
      rcases gate x _ h.1 _ e with left|rfl <;> rcases gate y _ h.2 _ e with right|eq
      · exact ⟨left,right⟩
      · exact (hy.2 x hx.1 (eq ▸ left)).elim
      · exact (hx.2 y hy.1 right).elim
      exact (ne eq).elim
    have along {u v} (w : G.Walk u v) (m : u ∈ D x ∩ D y) : v ∈ D x ∩ D y := by
      induction w with
      | nil => exact m
      | cons e _ ih => exact ih (closed m e)
    exact ha (sub x (along (conn z a).some ⟨zx,zy⟩).1)
  · intro u hu no
    have ex : ∃ n : ℕ, ∃ x ∈ S, u ∈ D x ∧ G.dist x a = n := by
      by_contra h
      exact no ⟨hu,fun x xs ux => h ⟨_,x,xs,ux,rfl⟩⟩
    obtain ⟨x,xs,m,d⟩ := Nat.find_spec ex
    refine ⟨x,⟨xs,?_⟩,m⟩
    intro y ys xy
    have le := Nat.find_min' ex ⟨y,ys,nest xy m,rfl⟩
    exact (closer xy).not_ge (d.le.trans le)
  · intro b bs T ts bn bd
    exact (off _ bs).mono_right (show T ⊆ D b from fun _ m => ⟨T,ts,m,bn,bd⟩)

/-- Absorb the finite hanging branches into P. Every remaining child
is now infinite, and at least one such child exists. -/
theorem absorb {S P : Set V} {D : V → Set V} (inf : S.Infinite)
    (fin : P.Finite) (ps : P ⊆ S)
    (child : ∀ x ∈ P, D x ⊆ S ∧ Disjoint P (D x) ∧
      ∀ u ∈ D x, ∀ v, G.Adj u v → v ∈ D x ∨ v = x)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (D x) (D y))
    (cover : ∀ u ∈ S, u ∉ P → ∃ x ∈ P, u ∈ D x) :
    ∃ (Q : Set V) (C : V → Set V), Q.Finite ∧ Q ⊆ S ∧
      (∃ x ∈ Q, (C x).Nonempty) ∧
      (∀ x ∈ Q, C x ⊆ S ∧ Disjoint Q (C x)) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (C x) (C y)) ∧
      (∀ u ∈ S, u ∉ Q → ∃ x ∈ Q, u ∈ C x) ∧
      (∀ x ∈ Q, (C x).Nonempty → (C x).Infinite ∧
        ∀ u ∈ C x, ∀ v, G.Adj u v → v ∈ C x ∨ v = x) := by
  classical
  let F := {x ∈ P | (D x).Finite}
  let Q := P ∪ ⋃ x ∈ F, D x
  let C (x : V) := {z | x ∈ P ∧ (D x).Infinite ∧ z ∈ D x}
  have pq : P ⊆ Q := subset_union_left
  have small : F.Finite := fin.subset fun _ h => h.1
  have fq : Q.Finite := fin.union (small.biUnion fun _ h => h.2)
  have qs : Q ⊆ S := by
    rintro z (zp | h)
    · exact ps zp
    obtain ⟨x,hx,zx⟩ := mem_iUnion₂.mp h
    exact (child x hx.1).1 zx
  have left (u) (us : u ∈ S) (un : u ∉ Q) : ∃ x ∈ Q, u ∈ C x := by
    obtain ⟨x,xp,h⟩ := cover u us (fun m => un (pq m))
    exact ⟨x,pq xp,xp,fun f => un (Or.inr (mem_iUnion₂.mpr ⟨x,⟨xp,f⟩,h⟩)),h⟩
  refine ⟨Q,C,fq,qs,?_,?_,?_,left,?_⟩
  · obtain ⟨u,h,n⟩ := Set.not_subset.mp (show ¬ S ⊆ Q from fun h => inf (fq.subset h))
    obtain ⟨x,hx,m⟩ := left u h n
    exact ⟨x,hx,u,m⟩
  · intro x _
    refine ⟨fun _ h => (child x h.1).1 h.2.2,Set.disjoint_left.mpr ?_⟩
    rintro z (m|m) ⟨xp,xi,zx⟩
    · exact Set.disjoint_left.mp (child _ xp).2.1 m zx
    obtain ⟨y,hy,zy⟩ := mem_iUnion₂.mp m
    have ne : x ≠ y := by rintro rfl; exact xi hy.2
    exact Set.disjoint_left.mp (sep _ xp _ hy.1 ne) zx zy
  · intro x _ y _ n
    exact Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp
      (sep x h.1 y k.1 n) h.2.2 k.2.2
  · rintro x _ ⟨_,xp,xi,_⟩
    have eq : C x = D x := Set.ext fun _ => ⟨fun h => h.2.2,fun h => ⟨xp,xi,h⟩⟩
    rw [eq]
    exact ⟨xi,(child x xp).2.2⟩

/-- An induced set is connected if every nonempty part avoiding a
given vertex has a neighbour elsewhere in the set. -/
theorem connected_by_exit {A : Set V} {a : V} (ha : a ∈ A)
    (exit : ∀ T ⊆ A, a ∉ T → (∀ u ∈ T, ∀ v ∈ A, G.Adj u v → v ∈ T) → ∀ u, u ∉ T) :
    (G.induce A).Connected := by
  let r : A := ⟨a,ha⟩
  let T := {v | ∃ hv : v ∈ A, ¬ (G.induce A).Reachable r ⟨v,hv⟩}
  have sub : T ⊆ A := by rintro x ⟨h,_⟩; exact h
  have n : a ∉ T := by rintro ⟨_,h⟩; exact h Reachable.rfl
  have step : ∀ u ∈ T, ∀ v ∈ A, G.Adj u v → v ∈ T := by
    rintro u ⟨hu,un⟩ v hv e
    exact ⟨hv,fun q => un (q.trans
      (show (G.induce A).Adj ⟨v,hv⟩ ⟨u,hu⟩ from e.symm).reachable)⟩
  refine (G.induce A).connected_iff_exists_forall_reachable.mpr ⟨r,?_⟩
  rintro ⟨v,hv⟩
  exact Classical.byContradiction fun h => exit T sub n step v ⟨hv,h⟩

theorem no_closed_piece {A T : Set V} {a : V} (conn : (G.induce A).Connected)
    (ha : a ∈ A) (ts : T ⊆ A) (n : a ∉ T)
    (step : ∀ u ∈ T, ∀ v ∈ A, G.Adj u v → v ∈ T) : ∀ u, u ∉ T := by
  have aux {x y : A} (p : (G.induce A).Walk x y) (m : x.val ∈ T) : y.val ∈ T := by
    induction p with
    | nil => exact m
    | @cons x y _ e _ ih => exact ih (step x.val m y.val y.property e)
  intro x hx
  exact n (aux (conn ⟨x,ts hx⟩ ⟨a,ha⟩).some hx)

/-- Any component of P meets the finite neighbourhood of a. -/
theorem large_part {P : Set V} {a : V} (ha : a ∉ P)
    (fin : (G.neighborSet a).Finite) (inf : P.Infinite)
    (conn : (G.induce (insert a P)).Connected) :
    ∃ C ⊆ P, C.Infinite ∧ (G.induce C).Connected ∧
      ∀ u ∈ C, ∀ v ∈ P, G.Adj u v → v ∈ C := by
  classical
  let H := G.induce P
  let room (x : P) := {u | ∃ hu : u ∈ P, H.Reachable x ⟨u,hu⟩}
  have sub (x) : room x ⊆ P := by rintro u ⟨hu,_⟩; exact hu
  have stay (x) : ∀ u ∈ room x, ∀ v ∈ P, G.Adj u v → v ∈ room x := by
    rintro u ⟨hu,m⟩ v hv e
    exact ⟨hv,m.trans (show H.Adj ⟨u,hu⟩ ⟨v,hv⟩ from e).reachable⟩
  have hit (x : P) : ∃ t : P, G.Adj a t.val ∧ x.val ∈ room t := by
    by_contra h
    apply no_closed_piece conn (mem_insert a P) ((sub x).trans (subset_insert a P))
      (fun m => ha (sub _ m)) _ x.val ⟨x.property,Reachable.rfl⟩
    rintro u m v (rfl|hv) e
    · obtain ⟨hu,q⟩ := m
      exact (h ⟨⟨u,hu⟩,e.symm,x.property,q.symm⟩).elim
    exact stay x u m v hv e
  have ts : {t : P | G.Adj a t.val}.Finite := fin.preimage Subtype.val_injective.injOn
  have someRoom : ∃ t, (room t).Infinite := by
    by_contra! h
    apply inf ((ts.biUnion (t := room) fun t _ => h t).subset ?_)
    intro x hx
    obtain ⟨t,e,m⟩ := hit ⟨x,hx⟩
    exact mem_iUnion₂.mpr ⟨t,e,m⟩
  obtain ⟨t,large⟩ := someRoom
  refine ⟨room t,sub _,large,?_,stay _⟩
  have rt : t.val ∈ room t := ⟨t.property,Reachable.rfl⟩
  apply connected_by_exit rt
  intro T hl n step u m
  obtain ⟨hu,p⟩ := hl m
  have back {x y : P} (w : H.Walk x y) (ty : H.Reachable t x) (my : y.val ∈ T) :
      x.val ∈ T := by
    induction w with
    | nil => exact my
    | @cons i j k e w ih =>
      exact step j.val (ih (ty.trans e.reachable) my) i.val ⟨i.property,ty⟩ e.symm
  exact n (back p.some Reachable.rfl m)

/-- An infinite core really does contain an infinite induced subgraph
which stays connected after any one vertex is deleted. This turns the
obstruction into an intrinsic condition with no decomposition data. -/
theorem infinite_block (conn : G.Connected) {a : V} {S P : Set V} {D : V → Set V}
    (fin : (G.neighborSet a).Finite) (ha : a ∉ S)
    (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a)
    (inf : P.Infinite) (ps : P ⊆ S)
    (child : ∀ x ∈ P, D x ⊆ S ∧ Disjoint P (D x) ∧
      ∀ u ∈ D x, ∀ v, G.Adj u v → v ∈ D x ∨ v = x)
    (cover : ∀ u ∈ S, u ∉ P → ∃ x ∈ P, u ∈ D x)
    (core : ∀ b ∈ S, ∀ T ⊆ S, b ∉ T →
        (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T ∨ v = b) → Disjoint P T) :
    ∃ W ⊆ insert a P, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected := by
  have ap : a ∉ P := fun h => ha (ps h)
  have connected : (G.induce (insert a P)).Connected := by
    refine connected_trim conn ha gate ps ?_
    intro z zs no
    obtain ⟨x,hx,m⟩ := cover z zs no
    obtain ⟨ds,dis,g⟩ := child x hx
    exact ⟨D x,ds,m,dis.symm,x,Set.disjoint_left.mp dis hx,g⟩
  obtain ⟨C,cp,ci,cc,closed⟩ := large_part ap fin inf connected
  refine ⟨insert a C,insert_subset_insert cp,ci.mono (subset_insert _ _),?_⟩
  rintro b (rfl|bc)
  · have eq : insert b C \ {b} = C := by
      ext x
      simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff]
      exact ⟨fun h => h.1.resolve_left h.2,fun m => ⟨Or.inr m,by rintro rfl; exact ap (cp m)⟩⟩
    rwa [eq]
  have bp := cp bc
  have ab : a ≠ b := fun e => ap (e.symm ▸ bp)
  apply connected_by_exit (a := a) (A := insert a C \ {b}) ⟨Or.inl rfl,ab⟩
  intro T ts an step u h
  have tc : T ⊆ C := by
    intro z hz
    exact (show z = a ∨ z ∈ C from (ts hz).1).resolve_left (by rintro rfl; exact an hz)
  let U := T ∪ ⋃ y ∈ T, D y
  have us : U ⊆ S := by
    rintro z (m|m)
    · exact ps (cp (tc m))
    obtain ⟨y,hy,my⟩ := mem_iUnion₂.mp m
    exact (child y (cp (tc hy))).1 my
  have no : b ∉ U := by
    rintro (m|m)
    · exact (ts m).2 rfl
    obtain ⟨y,hy,mb⟩ := mem_iUnion₂.mp m
    exact Set.disjoint_left.mp (child y (cp (tc hy))).2.1 bp mb
  have side : ∀ z ∈ U, ∀ w, G.Adj z w → w ∈ U ∨ w = b := by
    rintro z (zt|m) w e
    · by_cases eq : w = b
      · exact Or.inr eq
      left
      rcases gate z (ps (cp (tc zt))) w e with ws|wa
      · by_cases wp : w ∈ P
        · exact Or.inl (step z zt w ⟨Or.inr (closed z (tc zt) w wp e),eq⟩ e)
        obtain ⟨y,hy,mw⟩ := cover w ws wp
        obtain ⟨_,dis,g⟩ := child y hy
        have zy := (g w mw z e.symm).resolve_left (Set.disjoint_left.mp dis (cp (tc zt)))
        exact Or.inr (mem_iUnion₂.mpr ⟨y,zy ▸ zt,mw⟩)
      exact Or.inl (step z zt w ⟨Or.inl wa,eq⟩ e)
    obtain ⟨y,hy,mz⟩ := mem_iUnion₂.mp m
    rcases (child y (cp (tc hy))).2.2 z mz w e with mw|rfl
    · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨y,hy,mw⟩))
    exact Or.inl (Or.inl hy)
  exact Set.disjoint_left.mp (core b (ps bp) U us no side) (cp (tc h)) (Or.inl h)

/-! ## Shrinking away from any finite prescribed set -/

theorem smaller_side (conn : G.Connected) (lf : ∀ x, (G.neighborSet x).Finite)
    (blocks : ¬∃ W : Set V, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected)
    (a : V) (S : Set V) (ha : a ∉ S) (inf : S.Infinite)
    (gate : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a) :
    ∃ (Q : Set V) (C : V → Set V), Q.Finite ∧ Q ⊆ S ∧
      (∃ x ∈ Q, (C x).Nonempty) ∧
      (∀ x ∈ Q, C x ⊆ S ∧ Disjoint Q (C x)) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (C x) (C y)) ∧
      (∀ u ∈ S, u ∉ Q → ∃ x ∈ Q, u ∈ C x) ∧
      (∀ x ∈ Q, (C x).Nonempty → (C x).Infinite ∧
        ∀ u ∈ C x, ∀ v, G.Adj u v → v ∈ C x ∨ v = x) := by
  obtain ⟨P,D,ps,child,sep,cover,core⟩ := partition_at conn ha
  have fin : P.Finite := by
    by_contra inf
    obtain ⟨W,_,big,rob⟩ := infinite_block conn (lf a) ha gate inf ps child cover core
    exact blocks ⟨W,big,rob⟩
  exact absorb inf fin ps child sep cover

theorem beyond [Infinite V] (conn : G.Connected) (lf : ∀ x, (G.neighborSet x).Finite)
    (blocks : ¬∃ W : Set V, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected)
    (F : Set V) (fin : F.Finite) :
    ∃ a : V, ∃ S : Set V, a ∉ S ∧ S.Infinite ∧ Disjoint S F ∧
      ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = a := by
  classical
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    let a := Classical.arbitrary V
    refine ⟨a,{a}ᶜ,by simp,(finite_singleton a).infinite_compl,by simp,?_⟩
    intro x _ v _
    exact or_iff_not_imp_right.mpr fun h => h
  | @insert x F _ _ ih =>
    obtain ⟨a,S,ha,inf,off,gate⟩ := ih
    induction d : G.dist x a using Nat.strong_induction_on generalizing S a with
    | h n ih =>
      by_cases m : x ∈ S
      · obtain ⟨P,D,_,ps,⟨b,hb,h⟩,child,_,_,co⟩ := smaller_side conn lf blocks a S ha inf gate
        obtain ⟨sub,dis⟩ := child b hb
        obtain ⟨large,g⟩ := co b hb h
        have out := Set.disjoint_left.mp dis hb
        have dj := off.mono_left sub
        by_cases md : x ∈ D b
        · have e := entrance_dist conn g md (show a ∉ D b from fun h => ha (sub h))
          have gt := conn.pos_dist_of_ne (show b ≠ a from fun h => ha (h ▸ ps hb))
          exact ih (G.dist x b) (by omega) b (D b) out large dj g rfl
        exact ⟨b,D b,out,large,Set.disjoint_insert_right.mpr ⟨md,dj⟩,g⟩
      exact ⟨a,S,ha,inf,Set.disjoint_insert_right.mpr ⟨m,off⟩,gate⟩

set_option maxHeartbeats 1000000 in
/-- All blocks finite. For any specified finite F we can fix every
member of F in its own branch and contract away from F. Only four
vertex labels occur in the finite comparison. -/
theorem finite_blocks [Infinite V] (conn : G.Connected) (lf : ∀ x, (G.neighborSet x).Finite)
    (blocks : ¬∃ W : Set V, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected)
    (pair : ∀ (P : ℕ → Set V), (∀ i, (P i).Finite) → ∀ c : ℕ → V → Prop × Prop,
      ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ P i, M x ⊆ P j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ P i, ∃ z ∈ M x, c i x = c j z)
    (F : Set V) (fin : F.Finite) :
    ∃ B, IsSelfMinorModel G B ∧ (∃ x, (B x).Nontrivial) ∧ ∀ x ∈ F, x ∈ B x := by
  classical
  let I := {p : V × Set V // p.1 ∉ p.2 ∧ p.2.Infinite ∧ Disjoint p.2 F ∧
      ∀ u ∈ p.2, ∀ v, G.Adj u v → v ∈ p.2 ∨ v = p.1}
  obtain ⟨a₀,S₀,h₀⟩ := beyond conn lf blocks F fin
  let : Nonempty I := ⟨⟨(a₀,S₀),h₀⟩⟩
  let a (i : I) := i.val.1
  let X (i : I) := i.val.2
  choose P D small sub existsC child split cover live using fun i : I =>
    smaller_side conn lf blocks (a i) (X i) i.property.1 i.property.2.1 i.property.2.2.2
  have next (i : I) (x) (hx : x ∈ P i) (act : (D i x).Nonempty) :
      ∃ j : I, a j = x ∧ X j = D i x := by
    obtain ⟨inf,gate⟩ := live i x hx act
    obtain ⟨sub,dis⟩ := child i x hx
    exact ⟨⟨(x,D i x),Set.disjoint_left.mp dis hx,inf,
      i.property.2.2.1.mono_left sub,gate⟩,rfl,rfl⟩
  suffices has : ∃ i : I, ∃ B, IsSelfMinorModel G B ∧ (∃ x, (B x).Nontrivial) ∧
      ∀ x ∉ X i, x ∈ B x by
    obtain ⟨i,B,m,p,fixed⟩ := has
    exact ⟨B,m,p,fun x h => fixed x (Set.disjoint_right.mp i.property.2.2.1 h)⟩
  apply tree_model conn a X P D (fun i => i.property.1) (fun i => i.property.2.2.2)
    sub existsC child split cover next
  intro f
  let c (i : ℕ) (u : V) := (G.Adj u (a (f i)),(D (f i) u).Nonempty)
  obtain ⟨i,j,lt,M,l,d,e,m⟩ := pair (P ∘ f) (fun n => small (f n)) c
  refine ⟨i,j,lt,M,l,d,e,?_⟩
  intro x hx
  obtain ⟨z,hz,h⟩ := m x hx
  exact ⟨z,hz,fun k => Eq.mp (congrArg Prod.fst h) k,fun k => Eq.mp (congrArg Prod.snd h) k⟩

/-! ## Localization to a single region -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L148-L155 (via LTS Wiki)
theorem induced_image {U : Set V} {T : Set U}
    (c : ((G.induce U).induce T).Connected) :
    (G.induce (Subtype.val '' T : Set V)).Connected := by
  let f : (G.induce U).induce T →g G.induce (Subtype.val '' T : Set V) :=
    ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩,fun h => h⟩
  refine c.map f ?_
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem transfer_block {U : Set V} {T : Set U} (inf : T.Infinite)
    (con : ∀ x ∈ T, ((G.induce U).induce (T \ {x})).Connected) :
    ∃ W ⊆ U, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected := by
  refine ⟨Subtype.val '' T,?_,inf.image Subtype.val_injective.injOn,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rintro _ ⟨x,hx,rfl⟩
  have eq : Subtype.val '' (T \ {x}) = (Subtype.val '' T : Set V) \ {x.val} := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,n⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,fun h => n (Subtype.ext h)⟩
    rintro ⟨⟨y,m,rfl⟩,n⟩
    exact ⟨y,⟨m,fun h => n (congrArg Subtype.val h)⟩,rfl⟩
  rw [← eq]
  exact induced_image (con x hx)

theorem lift_region {U : Set V} {B : U → Set U}
    (m : IsSelfMinorModel (G.induce U) B) (big : ∃ x, (B x).Nontrivial)
    (rim : ∀ x : U, (∃ y ∉ U, G.Adj x.val y) → x ∈ B x) :
    ∃ C, IsSelfMinorModel G C ∧ IsProperModel G C := by
  classical
  let C (x : V) := if h : x ∈ U then Subtype.val '' B ⟨x,h⟩ else {x}
  have inside (x) (hx : x ∈ U) : C x = Subtype.val '' B ⟨x,hx⟩ := dif_pos hx
  have outside (x) (hx : x ∉ U) : C x = {x} := dif_neg hx
  have sub (x) (hx : x ∈ U) : C x ⊆ U := by
    rw [inside x hx]
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have keep (x y) (hx : x ∈ U) (hy : y ∉ U) (e : G.Adj x y) : x ∈ C x := by
    rw [inside x hx]
    exact ⟨⟨x,hx⟩,rim ⟨x,hx⟩ ⟨y,hy,e⟩,rfl⟩
  refine ⟨C,⟨?_,?_,?_⟩,?_⟩
  · intro x
    by_cases h : x ∈ U
    · rw [inside x h]
      exact induced_image (m.1 _)
    rw [outside x h]
    exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [inside x hx,inside y hy]
      exact Set.disjoint_image_of_injective Subtype.val_injective
        (m.2.1 (fun h => ne (congrArg Subtype.val h)))
    · rw [outside y hy,Set.disjoint_singleton_right]
      exact fun h => hy (sub x hx h)
    · rw [outside x hx,Set.disjoint_singleton_left]
      exact fun h => hx (sub y hy h)
    rw [outside x hx,outside y hy]
    exact Set.disjoint_singleton.mpr ne
  · intro x y e
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [inside x hx,inside y hy]
      obtain ⟨z,hz,w,hw,h⟩ := m.2.2 ⟨x,hx⟩ ⟨y,hy⟩ e
      exact ⟨z.val,⟨z,hz,rfl⟩,w.val,⟨w,hw,rfl⟩,h⟩
    · rw [outside y hy]
      exact ⟨x,keep x y hx hy e,y,rfl,e⟩
    · rw [outside x hx]
      exact ⟨x,rfl,y,keep y x hy hx e.symm,e⟩
    rw [outside x hx,outside y hy]
    exact ⟨x,rfl,y,rfl,e⟩
  obtain ⟨x,hx⟩ := big
  refine Or.inr (Or.inl ⟨x.val,?_⟩)
  rw [inside _ x.property]
  exact hx.image Subtype.val_injective

theorem region [Infinite V] (G : SimpleGraph V) (lf : ∀ x, (G.neighborSet x).Finite)
    {U : Set V} (inf : U.Infinite) (conn : (G.induce U).Connected)
    (rim : {x ∈ U | ∃ y ∉ U, G.Adj x y}.Finite)
    (noblock : ¬∃ W ⊆ U, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected)
    (pair : ∀ (P : ℕ → Set U), (∀ i, (P i).Finite) → ∀ c : ℕ → U → Prop × Prop,
      ∃ i j, i < j ∧ ∃ M : U → Set U,
        (∀ x ∈ P i, M x ⊆ P j ∧ ((G.induce U).induce (M x)).Connected) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, (G.induce U).Adj x y →
          ∃ z ∈ M x, ∃ w ∈ M y, (G.induce U).Adj z w) ∧
        ∀ x ∈ P i, ∃ z ∈ M x, c i x = c j z) :
    ∃ C, IsSelfMinorModel G C ∧ IsProperModel G C := by
  let : Infinite U := inf.to_subtype
  have localF (x : U) : ((G.induce U).neighborSet x).Finite :=
    (lf x.val).preimage Subtype.val_injective.injOn
  have small : ¬∃ T : Set U, T.Infinite ∧ ∀ x ∈ T, ((G.induce U).induce (T \ {x})).Connected := by
    rintro ⟨T,h,c⟩
    exact noblock (transfer_block h c)
  obtain ⟨B,m,p,fixed⟩ := finite_blocks conn localF small pair _
    (rim.preimage (Subtype.val_injective (p := U)).injOn)
  exact lift_region m p fun x h => fixed x ⟨x.property,h⟩

/-! ## A finite block and its rooted branches

Choose a projection onto a smallest nontrivial set containing the
root, under the requirement that every edge between different fibres
has both endpoints fixed. Any cut vertex in the image would let us
fold the far side onto it, contradicting minimality.
-/

theorem root_block {S : Set V} {r : V} (fin : S.Finite) (conn : (G.induce S).Connected)
    (hr : r ∈ S) (non : S.Nontrivial) :
    ∃ Q ⊆ S, r ∈ Q ∧ Q.Nontrivial ∧ (G.induce Q).Connected ∧
      (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) ∧ ∃ p : V → V,
        (∀ x ∈ S, p x ∈ Q) ∧ (∀ x ∈ Q, p x = x) ∧
        ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x = p y ∨ p x = x ∧ p y = y := by
  classical
  have ex : ∃ n : ℕ, ∃ Q ⊆ S, Q.ncard = n ∧ r ∈ Q ∧ Q.Nontrivial ∧ ∃ p : V → V,
      (∀ x ∈ S, p x ∈ Q) ∧ (∀ x ∈ Q, p x = x) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x = p y ∨ p x = x ∧ p y = y :=
    ⟨_,S,Subset.rfl,rfl,hr,non,id,fun _ h => h,fun _ _ => rfl,
      fun _ _ _ _ _ => Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨Q,qs,card,rq,nq,p,proj,fix,edges⟩ := Nat.find_spec ex
  refine ⟨Q,qs,rq,nq,?_,?_,p,proj,fix,edges⟩
  · apply connected_by_exit rq
    intro T tq rn step u m
    let D := {x ∈ S | p x ∈ T}
    have outside : r ∉ D := fun h => rn ((fix r rq) ▸ h.2)
    have closed : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D := by
      rintro x ⟨xs,xt⟩ y ys e
      refine ⟨ys,?_⟩
      rcases edges x xs y ys e with eq|⟨a,b⟩
      · exact eq ▸ xt
      exact step (p x) xt (p y) (proj y ys) (by rwa [a,b])
    exact no_closed_piece conn hr (show D ⊆ S from fun _ h => h.1) outside closed u
      ⟨qs (tq m),(fix u (tq m)).symm ▸ m⟩
  intro b hb
  obtain ⟨s,hs,sb,sr⟩ : ∃ s ∈ Q, s ≠ b ∧ (s = r ∨ b = r) := by
    by_cases h : b = r
    · obtain ⟨s,m,n⟩ := nq.exists_ne b
      exact ⟨s,m,n,Or.inr h⟩
    exact ⟨r,rq,Ne.symm h,Or.inl rfl⟩
  apply connected_by_exit (A := Q \ {b}) (a := s) ⟨hs,sb⟩
  intro T ts sn step u hu
  have bn : b ∉ T := fun h => (ts h).2 rfl
  have rn : r ∉ T := by rcases sr with rfl|rfl; exact sn; exact bn
  let f (z : V) := if z ∈ T then b else z
  let q (z : V) := f (p z)
  have maps (x) (xs : x ∈ S) : q x ∈ Q \ T := by
    by_cases h : p x ∈ T
    · simpa only [q,f,if_pos h] using (show b ∈ Q \ T from ⟨hb,bn⟩)
    simpa only [q,f,if_neg h] using (show p x ∈ Q \ T from ⟨proj x xs,h⟩)
  have fixed (x) (hx : x ∈ Q \ T) : q x = x := by simp [q,f,fix x hx.1,hx.2]
  have fold (x) (hx : x ∈ T) (y) (hy : y ∈ Q) (e : G.Adj x y) : f y = b := by
    by_cases eq : y = b
    · simp [eq,f]
    exact if_pos (step x hx y ⟨hy,eq⟩ e)
  have cross (x) (xs : x ∈ S) (y) (ys : y ∈ S) (e : G.Adj x y) :
      q x = q y ∨ q x = x ∧ q y = y := by
    rcases edges x xs y ys e with eq|⟨px,py⟩
    · exact Or.inl (congrArg f eq)
    have xq : x ∈ Q := px ▸ proj x xs
    have yq : y ∈ Q := py ▸ proj y ys
    unfold q
    rw [px,py]
    by_cases h : x ∈ T
    · exact Or.inl ((show f x = b from if_pos h).trans (fold x h y yq e).symm)
    by_cases k : y ∈ T
    · exact Or.inl ((fold y k x xq e.symm).trans (if_pos k).symm)
    exact Or.inr ⟨if_neg h,if_neg k⟩
  have strict : Q \ T ⊂ Q :=
    ⟨sdiff_subset,fun backward => (backward (ts hu).1).2 hu⟩
  have smaller := Set.ncard_lt_ncard strict (fin.subset qs)
  exact smaller.not_ge (card.le.trans (Nat.find_min' ex
    ⟨Q \ T,sdiff_subset.trans qs,rfl,⟨rq,rn⟩,⟨s,⟨hs,sn⟩,b,⟨hb,bn⟩,sb⟩,q,maps,fixed,cross⟩))

theorem fibre_connected {S Q : Set V} {p : V → V}
    (conn : (G.induce S).Connected) (qs : Q ⊆ S) (fix : ∀ x ∈ Q, p x = x)
    (cross : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x = p y ∨ p x = x ∧ p y = y)
    (u : V) (hu : u ∈ Q) :
    (G.induce {x ∈ S | p x = u}).Connected := by
  apply connected_by_exit (A := {x ∈ S | p x = u}) (a := u) ⟨qs hu,fix u hu⟩
  intro T ts n step
  apply no_closed_piece conn (qs hu) (show T ⊆ S from fun _ h => (ts h).1) n
  intro x xt y ys e
  apply step x xt y _ e
  refine ⟨ys,?_⟩
  rcases cross x (ts xt).1 y ys e with h|⟨h,_⟩
  · exact h.symm.trans (ts xt).2
  exact (n ((h.symm.trans (ts xt).2) ▸ xt)).elim

/-! ## Labelled comparison on finite graphs

We reduce comparison for a hereditary class to comparison on its
2-connected members. This argument also provides unconditional cases.
The list matching and connected union lemmas are due to @Eloitor.
The minimal bad sequence argument and composition of models below
adapt the corresponding ingredients of the same proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L225-L254 (via LTS Wiki)
theorem sublist_match {α : Type} {R : α → α → Prop} {l m : List α}
    (h : List.SublistForall₂ R l m) (hl : l.Nodup) (hm : m.Nodup) :
    ∃ f : α → α, (∀ x ∈ l, f x ∈ m ∧ R x (f x)) ∧ Set.InjOn f {x | x ∈ l} := by
  classical
  induction h with
  | nil => exact ⟨id, by simp, Function.injective_id.injOn⟩
  | @cons_right a l m _ ih =>
    obtain ⟨f,hf,inj⟩ := ih hl (List.nodup_cons.mp hm).2
    exact ⟨f,fun x hx => ⟨List.mem_cons_of_mem _ (hf x hx).1,(hf x hx).2⟩,inj⟩
  | @cons a b l m ab _ ih =>
    obtain ⟨na,la⟩ := List.nodup_cons.mp hl
    obtain ⟨nb,lb⟩ := List.nodup_cons.mp hm
    obtain ⟨f,hf,inj⟩ := ih la lb
    let g (x) := if x = a then b else f x
    have old {x} (hx : x ∈ l) : g x = f x := if_neg (by rintro rfl; exact na hx)
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [g,ab]
      rw [old hx]
      exact ⟨List.mem_cons_of_mem _ (hf _ hx).1,(hf _ hx).2⟩
    · intro x mx y my he
      rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
      · rfl
      · rw [old hy] at he
        exact (nb ((show b = f y by simpa [g] using he).symm ▸ (hf y hy).1)).elim
      · rw [old hx] at he
        exact (nb ((show f x = b by simpa [g] using he) ▸ (hf x hx).1)).elim
      · rw [old hx,old hy] at he
        exact inj hx hy he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L308-L333 (via LTS Wiki)
theorem expand_patch {A : Set V} {B : V → Set V} (ac : (G.induce A).Connected)
    (con : ∀ x ∈ A, (G.induce (B x)).Connected)
    (join : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v) :
    (G.induce {z | ∃ x ∈ A, z ∈ B x}).Connected := by
  let U := {z | ∃ x ∈ A, z ∈ B x}
  have localR (x : A) (a b : U) (ha : a.val ∈ B x.val) (hb : b.val ∈ B x.val) :
      (G.induce U).Reachable a b := by
    let f : G.induce (B x.val) →g G.induce U :=
      ⟨fun z => ⟨z.val,x.val,x.property,z.property⟩,fun {_ _} h => h⟩
    exact ((con _ x.property) ⟨a.val,ha⟩ ⟨b.val,hb⟩).map f
  have lift {x y : A} (p : (G.induce A).Walk x y) (a b : U)
      (ha : a.val ∈ B x.val) (hb : b.val ∈ B y.val) :
      (G.induce U).Reachable a b := by
    induction p generalizing a with
    | nil => exact localR _ _ _ ha hb
    | @cons x z y e _ ih =>
      obtain ⟨u,hu,v,hv,h⟩ := join _ x.property _ z.property e
      let i : U := ⟨u,x.val,x.property,hu⟩
      let j : U := ⟨v,z.val,z.property,hv⟩
      exact (localR x a i ha hu).trans ((show (G.induce U).Adj i j from h).reachable.trans
        (ih j hv hb))
  obtain ⟨x⟩ := ac.nonempty
  obtain ⟨a⟩ := (con _ x.property).nonempty
  refine {preconnected := ?_, nonempty := ⟨⟨a.val,x.val,x.property,a.property⟩⟩}
  rintro ⟨u,y,hy,hu⟩ ⟨v,z,hz,hv⟩
  exact lift (ac ⟨y,hy⟩ ⟨z,hz⟩).some _ _ hu hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L259-L306 (via LTS Wiki)
/-- All smaller predecessors in a minimal bad sequence form a
well-quasi-ordered set. The size of an object is independent of its labels. -/
theorem smaller_predecessors {α : Type} (R : α → α → Prop) [IsPreorder α R]
    (rank : α → ℕ) {f : ℕ → α}
    (hf : Set.PartiallyWellOrderedOn.IsBadSeq R univ f)
    (minimal : ∀ n, Set.PartiallyWellOrderedOn.IsMinBadSeq R rank univ n f) :
    {x | ∃ n, rank x < rank (f n) ∧ R x (f n)}.PartiallyWellOrderedOn R := by
  classical
  rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
  intro g hg
  choose p hp using (show ∀ n, ∃ i, rank (g n) < rank (f i) ∧ R (g n) (f i) from hg.1)
  have existsP : ∃ k, k ∈ Set.range p := Set.range_nonempty _
  let k := Nat.find existsP
  obtain ⟨t,ht⟩ := (show k ∈ Set.range p from Nat.find_spec existsP)
  have lb {i : ℕ} (h : i ∈ Set.range p) : k ≤ i := Nat.find_min' existsP h
  let u (i : ℕ) := if i < k then f i else g (t + (i-k))
  apply minimal k u (fun i h => (if_pos h).symm)
  · have h := (hp t).1
    rw [ht] at h
    simpa [u] using h
  refine ⟨fun _ => Set.mem_univ _,?_⟩
  intro i j ij e
  by_cases hj : j < k
  · exact hf.2 i j ij (by simpa only [u,if_pos hj,if_pos (ij.trans hj)] using e)
  by_cases hi : i < k
  · let n := t + (j-k)
    have e' : R (f i) (g n) := by simpa only [u,if_pos hi,if_neg hj] using e
    exact hf.2 i (p n) (hi.trans_le (lb (Set.mem_range_self n)))
      (_root_.trans e' (hp n).2)
  exact hg.2 (t+(i-k)) (t+(j-k)) (by omega)
    (by simpa only [u,if_neg hi,if_neg hj] using e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L400-L547 (via LTS Wiki)
/-- Composition allows a vertex label to be witnessed anywhere in
its branch, and keeps the distinguished target root in the root branch. -/
theorem rooted_preorder {α γ : Type} (L : γ → γ → Prop) [IsPreorder γ L]
    (P : α → Set V) (r : α → V) (c : α → V → γ) :
    IsPreorder α (fun i j => ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, L (c i x) (c j z))) := by
  classical
  refine { refl := ?_, trans := ?_ }
  · intro i
    exact ⟨fun x => {x},rfl,fun _ h => ⟨Set.singleton_subset_iff.mpr h,Connected.of_subsingleton⟩,
      fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne,
      fun u _ v _ e => ⟨u,rfl,v,rfl,e⟩,fun x _ => ⟨x,rfl,refl_of L _⟩⟩
  intro i j k h g
  obtain ⟨B,hb,lb,db,eb,cb⟩ := h
  obtain ⟨C,hc,lc,dc,ec,cc⟩ := g
  let D (x) := {z | ∃ y ∈ B x, z ∈ C y}
  refine ⟨D,⟨_,hb,hc⟩,?_,?_,?_,?_⟩
  · intro x hx
    have sub := (lb _ hx).1
    refine ⟨?_,expand_patch (lb _ hx).2 (fun _ hy => (lc _ (sub hy)).2)
      (fun _ hy _ hz => ec _ (sub hy) _ (sub hz))⟩
    rintro _ ⟨_,hy,hz⟩
    exact (lc _ (sub hy)).1 hz
  · intro x hx y hy n
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,hu⟩ ⟨b,hb',hv⟩
    have n' : a ≠ b := by
      rintro rfl
      exact Set.disjoint_left.mp (db _ hx _ hy n) ha hb'
    exact Set.disjoint_left.mp (dc _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') n') hu hv
  · intro x hx y hy e
    obtain ⟨a,ha,b,hb',he⟩ := eb _ hx _ hy e
    obtain ⟨u,hu,v,hv,edge⟩ := ec _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') he
    exact ⟨u,⟨a,ha,hu⟩,v,⟨b,hb',hv⟩,edge⟩
  · intro x hx
    obtain ⟨a,ha,hcol⟩ := cb _ hx
    obtain ⟨b,hb',hc'⟩ := cc _ ((lb _ hx).1 ha)
    exact ⟨b,⟨a,ha,hb'⟩,_root_.trans hcol hc'⟩

/-- The fibre rooted at x is a rooted minor of the whole graph. Contract
the root block to x and keep every other point of this fibre unchanged. -/
theorem fibre_minor {S Q : Set V} {p : V → V} (qs : Q ⊆ S)
    (conn : (G.induce Q).Connected) (fix : ∀ x ∈ Q, p x = x)
    {r x : V} (hr : r ∈ Q) (hx : x ∈ Q) :
    let T := {u ∈ S | p u = x}
    ∃ B : V → Set V, r ∈ B x ∧
      (∀ u ∈ T, B u ⊆ S ∧ (G.induce (B u)).Connected) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ∃ a ∈ B u, ∃ b ∈ B v, G.Adj a b) ∧
      ∀ u ∈ T, u ∈ B u := by
  classical
  intro T
  let B (u) := if u = x then Q else {u}
  have keep (u) : u ∈ B u := by
    by_cases h : u = x
    · subst u
      simpa [B] using hx
    simp [B,h]
  have first (u) (m : u ∈ T) (q : u ∈ Q) : u = x := (fix _ q).symm.trans m.2
  refine ⟨B,by simpa [B] using hr,?_,?_,fun u _ v _ e => ⟨u,keep u,v,keep v,e⟩,
    fun u _ => keep u⟩
  · intro u h
    by_cases e : u = x
    · rw [show B u = Q from if_pos e]
      exact ⟨qs,conn⟩
    rw [show B u = {u} from if_neg e]
    exact ⟨singleton_subset_iff.mpr h.1,Connected.of_subsingleton⟩
  intro u hu v hv n
  unfold B
  split_ifs with a b b
  · exact (n (a.trans b.symm)).elim
  · exact disjoint_singleton_right.mpr fun h => b (first _ hv h)
  · exact disjoint_singleton_left.mpr fun h => a (first _ hu h)
  exact disjoint_singleton.mpr n

set_option maxHeartbeats 1300000 in
/-- Glue the models in the individual fibres to the model on the
distinguished block. Only the branch of a fibre root is enlarged. -/
theorem graft {γ : Type} {L : γ → γ → Prop} {c d : V → γ}
    {S T Q U : Set V} {p q : V → V} {r s : V}
    (hr : r ∈ Q) (qs : Q ⊆ S) (ut : U ⊆ T)
    (proj : ∀ x ∈ S, p x ∈ Q) (fix : ∀ x ∈ Q, p x = x) (hold : ∀ x ∈ U, q x = x)
    (cross : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x = p y ∨ p x = x ∧ p y = y)
    (M : V → Set V) (root : s ∈ M r)
    (loc : ∀ x ∈ Q, M x ⊆ U ∧ (G.induce (M x)).Connected)
    (dis : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (M x) (M y))
    (adj : ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)
    (fits : ∀ x ∈ Q, ∃ y ∈ M x, ∃ B : V → Set V, y ∈ B x ∧
      (∀ u ∈ S, p u = x → B u ⊆ {v ∈ T | q v = y} ∧ (G.induce (B u)).Connected) ∧
      (∀ u ∈ S, p u = x → ∀ v ∈ S, p v = x → u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ u ∈ S, p u = x → ∀ v ∈ S, p v = x → G.Adj u v →
        ∃ z ∈ B u, ∃ w ∈ B v, G.Adj z w) ∧
      ∀ u ∈ S, p u = x → ∃ z ∈ B u, L (c u) (d z)) :
    ∃ B : V → Set V, s ∈ B r ∧
      (∀ x ∈ S, B x ⊆ T ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      ∀ x ∈ S, ∃ z ∈ B x, L (c x) (d z) := by
  classical
  let : Nonempty V := ⟨r⟩
  choose! f fm B fb l k e colour using fits
  let D (u : V) := B (p u) u ∪ {z | u ∈ Q ∧ z ∈ M u}
  have sub (x) (hx : x ∈ Q) : M x ⊆ D x := fun _ h => Or.inr ⟨hx,h⟩
  have incl (u x) (eq : p u = x) : B x u ⊆ D u := by
    subst x
    exact subset_union_left
  have project (u) (hu : u ∈ S) {z} (h : z ∈ D u) : q z ∈ M (p u) := by
    rcases h with m | ⟨uq,m⟩
    · have eq := ((l _ (proj u hu) u hu rfl).1 m).2
      exact eq.symm ▸ fm _ (proj u hu)
    rw [fix u uq,hold z ((loc u uq).1 m)]
    exact m
  have at_root (u) (hu : u ∈ S) (x) (hx : x ∈ Q) (px : p u = x) (ne : u ≠ x) {z}
      (m : z ∈ B x u) (zu : z ∈ U) : False := by
    have eq := (hold z zu).symm.trans ((l x hx u hu px).1 m).2
    exact Set.disjoint_left.mp (k x hx u hu px x (qs hx) (fix x hx) ne) m (eq.symm ▸ fb x hx)
  refine ⟨D,sub r hr root,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨small,conn⟩ := l (p u) (proj u hu) u hu rfl
    refine ⟨?_,?_⟩
    · rintro z (h|⟨a,h⟩)
      · exact (small h).1
      exact ut ((loc u a).1 h)
    by_cases h : u ∈ Q
    · have eq : D u = B (p u) u ∪ M u := by simp [D,h]
      rw [eq]
      exact induce_union_connected conn.preconnected (loc _ h).2.preconnected
        ⟨f u,by rw [fix u h]; exact fb u h,fm u h⟩
    have eq : D u = B (p u) u := by simp [D,h]
    rwa [eq]
  · intro u hu v hv n
    apply Set.disjoint_left.mpr
    intro z zu zv
    have same : p v = p u := by
      by_contra ne
      exact Set.disjoint_left.mp (dis _ (proj v hv) _ (proj u hu) ne)
        (project _ hv zv) (project _ hu zu)
    rcases zu with m|⟨a,m⟩ <;> rcases zv with t|⟨b,t⟩
    · rw [same] at t
      exact Set.disjoint_left.mp (k _ (proj u hu) u hu rfl v hv same n) m t
    · exact at_root u hu _ (proj u hu) rfl (fun h => n (h.trans
        (same.symm.trans (fix v b)))) m ((loc _ b).1 t)
    · exact at_root v hv _ (proj v hv) rfl (fun h => n.symm
        (h.trans (same.trans (fix u a)))) t ((loc _ a).1 m)
    exact Set.disjoint_left.mp (dis _ a _ b n) m t
  · intro u hu v hv h
    rcases cross u hu v hv h with same|⟨pu,pv⟩
    · obtain ⟨z,hz,w,hw,zw⟩ := e _ (proj u hu) u hu rfl v hv same.symm h
      exact ⟨z,incl _ _ rfl hz,w,incl _ _ same.symm hw,zw⟩
    have uq : u ∈ Q := pu ▸ proj u hu
    have vq : v ∈ Q := pv ▸ proj v hv
    obtain ⟨z,hz,w,hw,zw⟩ := adj u uq v vq h
    exact ⟨z,sub _ uq hz,w,sub _ vq hw,zw⟩
  intro u hu
  obtain ⟨z,hz,h⟩ := colour _ (proj u hu) u hu rfl
  exact ⟨z,incl _ _ rfl hz,h⟩

/-! ## From blocks to connected graphs -/

set_option maxHeartbeats 3200000 in
/-- In a minimal bad sequence of rooted graphs each fibre of the
root block is a smaller predecessor. Label a vertex of the block by
that entire fibre, together with the bit indicating the root. -/
theorem connected_wqo (G : SimpleGraph V) (H : Set V → Prop)
    (hered : ∀ A B, A ⊆ B → H B → H A)
    (blocks : ∀ (δ : Type) (R : δ → δ → Prop) [IsPreorder δ R], WellQuasiOrdered R →
      ∀ (Q : ℕ → Set V), (∀ i, (Q i).Finite) → (∀ i, H (Q i)) →
      (∀ i, (Q i).Nontrivial) → (∀ i, (G.induce (Q i)).Connected) →
      (∀ i, ∀ b ∈ Q i, (G.induce (Q i \ {b})).Connected) →
      ∀ d : ℕ → V → δ, ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ Q i, M x ⊆ Q j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ Q i, ∃ z ∈ M x, R (d i x) (d j z))
    {γ α : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (P : α → Set V) (r : α → V) (c : α → V → γ)
    (fin : ∀ i, (P i).Finite) (valid : ∀ i, H (P i))
    (conn : ∀ i, (G.induce (P i)).Connected) (root : ∀ i, r i ∈ P i)
    (pack : ∀ A : Set V, A.Finite → H A → (G.induce A).Connected →
      ∀ x ∈ A, ∀ d : V → γ, ∃ i : α, P i = A ∧ r i = x ∧ c i = d) :
    WellQuasiOrdered fun i j => ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, L (c i x) (c j z)) := by
  classical
  let R (i j : α) := ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, L (c i x) (c j z))
  change WellQuasiOrdered R
  let : IsPreorder α R := rooted_preorder L P r c
  let rank (i : α) := (P i).ncard
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rank]
  rintro ⟨f,bad,minimal⟩
  let C := {x | ∃ n, rank x < rank (f n) ∧ R x (f n)}
  have small : C.PartiallyWellOrderedOn R := smaller_predecessors R rank bad minimal
  obtain ⟨g,inc⟩ := w.exists_monotone_subseq (fun i => c (f i) (r (f i)))
  let t (i : ℕ) := f (g i)
  have size (i) : (P (t i)).Nontrivial := by
    by_contra no
    have one := Set.not_nontrivial_iff.mp no
    apply bad.2 _ _ (g.strictMono (Nat.lt_succ_self i))
    let v := r (t (i+1))
    change R (t i) (t (i+1))
    refine ⟨fun _ => {v},rfl,
      fun _ _ => ⟨singleton_subset_iff.mpr (root _),Connected.of_subsingleton⟩,
      fun _ a _ b n => (n (one a b)).elim,fun _ a _ b e => (e.ne (one a b)).elim,?_⟩
    intro x h
    rw [one h (root (t i))]
    exact ⟨v,rfl,inc i (i+1) (Nat.le_succ _)⟩
  choose Q qs rq non qc block p proj fix cross using fun i =>
    root_block (fin (t i)) (conn (t i)) (root (t i)) (size i)
  let T (i : ℕ) (x : V) := {u ∈ P (t i) | p i u = x}
  have fibre (i) (x) (hx : x ∈ Q i) :
      ∃ j : C, P j.val = T i x ∧ r j.val = x ∧ c j.val = c (t i) := by
    have sub : T i x ⊆ P (t i) := fun _ h => h.1
    have proper : T i x ⊂ P (t i) := by
      obtain ⟨z,hz,n⟩ := (non i).exists_ne x
      exact ⟨sub,fun h => n ((fix i z hz).symm.trans (h (qs i hz)).2)⟩
    have connected : (G.induce (T i x)).Connected :=
      fibre_connected (conn _) (qs i) (fix i) (cross i) _ hx
    obtain ⟨j,hj,hxj,hc⟩ := pack _ ((fin _).subset sub) (hered _ _ sub (valid _))
      connected x ⟨qs i hx,fix i x hx⟩ (c (t i))
    have less : rank j < rank (t i) := by
      unfold rank
      rw [hj]
      exact Set.ncard_lt_ncard proper (fin _)
    have le : R j (t i) := by
      unfold R
      rw [hj,hxj,hc]
      obtain ⟨B,h,l,d,e,m⟩ := fibre_minor (qs i) (qc i) (fix i) (rq i) hx
      exact ⟨B,h,l,d,e,fun u hu => ⟨u,m u hu,refl_of L _⟩⟩
    exact ⟨⟨j,g i,less,le⟩,hj,hxj,hc⟩
  let : Nonempty C := ⟨(fibre 0 _ (rq 0)).choose⟩
  choose! k pk rk ck using fun i x h => fibre i x h
  let W (a b : C) := R a.val b.val
  have ww : WellQuasiOrdered W := small
  let : IsPreorder C W := { refl := fun _ => refl_of R _, trans := fun _ _ _ => trans_of R }
  let Z (a b : Prop × C) := a.1 = b.1 ∧ W a.2 b.2
  let : IsPreorder (Prop × C) Z :=
    { refl := fun _ => ⟨rfl,refl_of W _⟩
      trans := fun _ _ _ h e => ⟨h.1.trans e.1,trans_of W h.2 e.2⟩ }
  have wz : WellQuasiOrdered Z := (Finite.wellQuasiOrdered (@Eq Prop)).prod ww
  let lab (i : ℕ) (x : V) := (x = r (t i), k i x)
  obtain ⟨i,j,lt,M,l,d,e,matchLab⟩ := blocks _ Z wz Q (fun i => (fin _).subset (qs i))
    (fun i => hered _ _ (qs i) (valid _)) non qc block lab
  apply bad.2 _ _ (g.strictMono lt)
  have inRoot : r (t j) ∈ M (r (t i)) := by
    obtain ⟨z,m,eq,_⟩ := matchLab _ (rq i)
    have h : z = r (t j) := Eq.mp eq rfl
    exact h ▸ m
  change R (t i) (t j)
  apply graft (L := L) (c := c (t i)) (d := c (t j)) (rq i) (qs i) (qs j)
    (proj i) (fix i) (fix j) (cross i) M inRoot l d e
  intro x hx
  obtain ⟨y,hy,_,h⟩ := matchLab _ hx
  have yq := (l x hx).1 hy
  change R (k i x).val (k j y).val at h
  unfold R at h
  rw [pk i x hx,pk j y yq,rk i x hx,rk j y yq,ck i x hx,ck j y yq] at h
  obtain ⟨B,m,u,v,z,w'⟩ := h
  exact ⟨y,hy,B,m,fun a h g => u a ⟨h,g⟩,
    fun a h g b t r => v a ⟨h,g⟩ b ⟨t,r⟩,
    fun a h g b t r => z a ⟨h,g⟩ b ⟨t,r⟩,fun a h g => w' a ⟨h,g⟩⟩

/-- List the connected components of a finite induced graph with
arbitrary choices of roots and inherited labels. -/
theorem list_components {α γ : Type} (P : α → Set V) (c : α → V → γ)
    (X : Set V) (fin : X.Finite) (d : V → γ)
    (pack : ∀ A ⊆ X, (G.induce A).Connected → ∃ i, P i = A ∧ c i = d) :
    ∃ K : Finset α, (∀ a ∈ K, P a ⊆ X ∧ c a = d ∧
      ∀ u ∈ P a, ∀ v ∈ X, G.Adj u v → v ∈ P a) ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (P a) (P b)) ∧
      ∀ u ∈ X, ∃ a ∈ K, u ∈ P a := by
  classical
  let : Finite X := fin
  let A (t : (G.induce X).ConnectedComponent) := Subtype.val '' t.supp
  have sub (t) : A t ⊆ X := by
    rintro z ⟨u,_,rfl⟩
    exact u.property
  choose i pi' ci using fun t => pack (A t) (sub t) (induced_image t.connected_toSimpleGraph)
  refine ⟨(Set.finite_range i).toFinset,?_,?_,?_⟩
  · intro j hj
    obtain ⟨t,rfl⟩ := (Set.finite_range i).mem_toFinset.mp hj
    rw [pi']
    refine ⟨sub _,ci _,?_⟩
    rintro _ ⟨u,hu,rfl⟩ v hv e
    exact ⟨⟨v,hv⟩,t.mem_supp_of_adj_mem_supp hu e,rfl⟩
  · intro j hj k hk n
    obtain ⟨t,rfl⟩ := (Set.finite_range i).mem_toFinset.mp hj
    obtain ⟨s,rfl⟩ := (Set.finite_range i).mem_toFinset.mp hk
    rw [pi',pi']
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
    have eq : v = u := Subtype.ext h
    subst v
    exact n (congrArg i (ConnectedComponent.eq_of_common_vertex hu hv))
  intro u hu
  let t := (G.induce X).connectedComponentMk ⟨u,hu⟩
  refine ⟨i t,(Set.finite_range i).mem_toFinset.mpr ⟨t,rfl⟩,?_⟩
  rw [pi']
  exact ⟨⟨u,hu⟩,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
/-- Higman's lemma handles the arbitrary number of components. -/
theorem all_components {α γ : Type} (G : SimpleGraph V)
    (P : α → Set V) (r : α → V) (c : α → V → γ)
    (L : γ → γ → Prop) [IsPreorder γ L]
    (good : WellQuasiOrdered fun i j => ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, L (c i x) (c j z)))
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite) (d : ℕ → V → γ)
    (pack : ∀ i, ∀ A ⊆ X i, (G.induce A).Connected → ∃ j, P j = A ∧ c j = d i) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, G.Adj a b) ∧
      ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  classical
  let R (i j : α) := ∃ B : V → Set V, r j ∈ B (r i) ∧
    (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
    (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
    (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
    (∀ x ∈ P i, ∃ z ∈ B x, L (c i x) (c j z))
  let : IsPreorder α R := rooted_preorder L P r c
  choose K data sep cover using fun i => list_components P c (X i) (fin i) (d i) (pack i)
  have w : (univ : Set α).PartiallyWellOrderedOn R := partiallyWellOrderedOn_univ_iff.mpr good
  have wl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ R w
  obtain ⟨i,j,lt,h⟩ := wl.exists_lt (f := fun i => (K i).toList) (fun _ _ _ => trivial)
  obtain ⟨f,hf,inj⟩ := sublist_match h (Finset.nodup_toList _) (Finset.nodup_toList _)
  have paired (a) (ha : a ∈ K i) : f a ∈ K j ∧ R a (f a) :=
    ⟨Finset.mem_toList.mp (hf _ (Finset.mem_toList.mpr ha)).1,
      (hf _ (Finset.mem_toList.mpr ha)).2⟩
  choose! B _ loc dis adj col using fun a ha => (paired a ha).2
  let M (x : V) := {z | ∃ a ∈ K i, x ∈ P a ∧ z ∈ B a x}
  have eq (a) (ha : a ∈ K i) (x) (hx : x ∈ P a) : M x = B a x := by
    ext z
    constructor
    · rintro ⟨b,hb,m,u⟩
      have ba : b = a := by
        by_contra n
        exact Set.disjoint_left.mp (sep i b hb a ha n) m hx
      rwa [ba] at u
    exact fun h => ⟨a,ha,hx,h⟩
  refine ⟨i,j,lt,M,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,m⟩ := cover i x hx
    rw [eq a ha x m]
    exact ⟨(loc a ha x m).1.trans (data j _ (paired a ha).1).1,(loc a ha x m).2⟩
  · intro x hx y hy n
    obtain ⟨a,ha,m⟩ := cover i x hx
    obtain ⟨b,hb,t⟩ := cover i y hy
    rw [eq a ha x m,eq b hb y t]
    by_cases same : a = b
    · subst b
      exact dis a ha x m y t n
    have ne : f a ≠ f b := fun e => same (inj (Finset.mem_toList.mpr ha)
      (Finset.mem_toList.mpr hb) e)
    exact (sep j _ (paired a ha).1 _ (paired b hb).1 ne).mono
      (loc a ha x m).1 (loc b hb y t).1
  · intro x hx y hy e
    obtain ⟨a,ha,m⟩ := cover i x hx
    have t := (data i a ha).2.2 x m y hy e
    rw [eq a ha x m,eq a ha y t]
    exact adj a ha x m y t e
  intro x hx
  obtain ⟨a,ha,m⟩ := cover i x hx
  rw [eq a ha x m,← (data i _ ha).2.1,← (data j _ (paired a ha).1).2.1]
  exact col a ha x m

/-- A hereditary class inherits labelled comparison from its nontrivial
blocks. The labels of the blocks need only form a well-quasi-order. -/
theorem from_blocks (G : SimpleGraph V) (H : Set V → Prop)
    (hered : ∀ A B, A ⊆ B → H B → H A)
    (blocks : ∀ (δ : Type) (R : δ → δ → Prop) [IsPreorder δ R], WellQuasiOrdered R →
      ∀ (Q : ℕ → Set V), (∀ i, (Q i).Finite) → (∀ i, H (Q i)) →
      (∀ i, (Q i).Nontrivial) → (∀ i, (G.induce (Q i)).Connected) →
      (∀ i, ∀ b ∈ Q i, (G.induce (Q i \ {b})).Connected) →
      ∀ d : ℕ → V → δ, ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ Q i, M x ⊆ Q j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ Q i, ∃ z ∈ M x, R (d i x) (d j z))
    {γ : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite) (valid : ∀ i, H (X i))
    (d : ℕ → V → γ) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, G.Adj a b) ∧
      ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  classical
  let α := {a : Set V × V × (V → γ) // a.1.Finite ∧ H a.1 ∧
    (G.induce a.1).Connected ∧ a.2.1 ∈ a.1}
  let P (a : α) := a.val.1
  let r (a : α) := a.val.2.1
  let c (a : α) := a.val.2.2
  have good := connected_wqo G H hered blocks L w P r c (fun a => a.property.1)
    (fun a => a.property.2.1) (fun a => a.property.2.2.1) (fun a => a.property.2.2.2)
    (fun A f h z x m l => ⟨⟨(A,x,l),f,h,z,m⟩,rfl,rfl,rfl⟩)
  apply all_components G P r c L good X fin d
  intro i A sub conn
  obtain ⟨x⟩ := conn.nonempty
  exact ⟨⟨(A,x.val,d i),(fin i).subset sub,hered _ _ sub (valid i),conn,x.property⟩,rfl,rfl⟩

/-! ## Bounded feedback in each block

Start with forests, whose nontrivial blocks are single edges.
Then allow finitely many marked exceptions in each block separately.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L189-L221 (via LTS Wiki)
theorem attachment {S A T : Set V} (acyc : (G.induce S).IsAcyclic)
    (asub : A ⊆ S) (ts : T ⊆ S) (dj : Disjoint A T)
    (ac : (G.induce A).Connected) (tc : (G.induce T).Connected)
    {x y u v : V} (hx : x ∈ A) (hy : y ∈ T) (e : G.Adj x y)
    (hu : u ∈ A) (hv : v ∈ T) (e' : G.Adj u v) : u = x := by
  let X : S := ⟨x,asub hx⟩
  let Y : S := ⟨y,ts hy⟩
  let D := (G.induce S).deleteEdges {s(X,Y)}
  have reach {P : Set V} (ps : P ⊆ S) (pc : (G.induce P).Connected)
      (avoid : x ∉ P ∨ y ∉ P) {a b : V} (ha : a ∈ P) (hb : b ∈ P) :
      D.Reachable ⟨a,ps ha⟩ ⟨b,ps hb⟩ := by
    let f : P → S := fun p => ⟨p.val, ps p.property⟩
    have map : ∀ {p q : P}, (G.induce P).Adj p q → D.Adj (f p) (f q) := by
      intro p q h
      refine deleteEdges_adj.mpr ⟨h,?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      have hp (w : P) : (f w).val ∈ P := w.property
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact avoid.elim (fun h => h (h1 ▸ hp p : X.val ∈ P)) (fun h => h (h2 ▸ hp q : Y.val ∈ P))
      · exact avoid.elim (fun h => h (h2 ▸ hp q : X.val ∈ P)) (fun h => h (h1 ▸ hp p : Y.val ∈ P))
    exact (pc ⟨a,ha⟩ ⟨b,hb⟩).map (show G.induce P →g D from ⟨f,map⟩)
  by_contra n
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp acyc (show (G.induce S).Adj X Y from e)
  apply (isBridge_iff.mp bridge)
  have link : D.Adj ⟨u,asub hu⟩ ⟨v,ts hv⟩ := by
    refine deleteEdges_adj.mpr ⟨e',?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact n (congrArg Subtype.val h)
    · have eq : u = y := congrArg Subtype.val h
      exact Set.disjoint_left.mp dj hu (eq.symm ▸ hy)
  exact (reach asub ac (Or.inr (fun h => Set.disjoint_left.mp dj h hy)) hx hu).trans
    (link.reachable.trans (reach ts tc (Or.inl (fun h => Set.disjoint_left.mp dj hx h)) hv hy))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L551-L554 (via LTS Wiki)
theorem acyclic_sub {A S : Set V} (h : (G.induce S).IsAcyclic) (sub : A ⊆ S) :
    (G.induce A).IsAcyclic := by
  let f : G.induce A →g G.induce S := ⟨fun x => ⟨x.val,sub x.property⟩,fun {_ _} a => a⟩
  exact h.comap f (fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he))

theorem internal_neighbor {A : Set V} (c : (G.induce A).Connected)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) : ∃ w ∈ A, G.Adj x w := by
  by_contra! h
  apply no_closed_piece c hy (singleton_subset_iff.mpr hx) (show y ∉ ({x} : Set V) from ne.symm)
    _ x rfl
  rintro _ rfl v hv e
  exact (h v hv e).elim

theorem acyclic_block {Q : Set V} (tree : (G.induce Q).IsAcyclic)
    (n : Q.Nontrivial) (c : (G.induce Q).Connected)
    (block : ∀ b ∈ Q, (G.induce (Q \ {b})).Connected) :
    ∃ x y, Q = {x,y} ∧ G.Adj x y := by
  obtain ⟨x,hx,z,hz,ne⟩ := n
  obtain ⟨y,hy,e⟩ := internal_neighbor c hx hz ne
  refine ⟨x,y,Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy)),e⟩
  intro u hu
  by_contra h
  have ux : u ≠ x := fun eq => h (Or.inl eq)
  have uy : u ≠ y := fun eq => h (Or.inr eq)
  obtain ⟨w,hw,link⟩ := internal_neighbor (block y hy)
    (x := x) (y := u) ⟨hx,e.ne⟩ ⟨hu,uy⟩ ux.symm
  have eq := attachment tree (A := Q \ {x}) (T := {x}) sdiff_subset
    (singleton_subset_iff.mpr hx) (Set.disjoint_left.mpr fun _ m h => m.2 h)
    (block x hx) Connected.of_subsingleton (x := y) (y := x) (u := w) (v := x)
    ⟨hy,e.ne.symm⟩ rfl e.symm ⟨hw.1,link.ne.symm⟩ rfl link.symm
  exact hw.2 eq

/-- Restore a deleted vertex by coding adjacency to it as an extra bit.
Nothing is required of the other vertices of a target branch. -/
theorem restore_one {γ : Type} {L : γ → γ → Prop} {c d : V → γ}
    {X Y : Set V} {x y : V} (hy : y ∈ Y) (xy : L (c x) (d y))
    {M : V → Set V}
    (loc : ∀ u ∈ X \ {x}, M u ⊆ Y \ {y} ∧ (G.induce (M u)).Connected)
    (dis : ∀ u ∈ X \ {x}, ∀ v ∈ X \ {x}, u ≠ v → Disjoint (M u) (M v))
    (adj : ∀ u ∈ X \ {x}, ∀ v ∈ X \ {x}, G.Adj u v → ∃ z ∈ M u, ∃ w ∈ M v, G.Adj z w)
    (mark : ∀ u ∈ X \ {x}, ∃ z ∈ M u, (G.Adj u x = G.Adj z y) ∧ L (c u) (d z)) :
    ∃ B : V → Set V,
      (∀ u ∈ X, B u ⊆ Y ∧ (G.induce (B u)).Connected) ∧
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → ∃ a ∈ B u, ∃ b ∈ B v, G.Adj a b) ∧
      ∀ u ∈ X, ∃ z ∈ B u, L (c u) (d z) := by
  classical
  let B (u) := if u = x then {y} else M u
  have special : B x = {y} := if_pos rfl
  have same {u} (h : u ≠ x) : B u = M u := if_neg h
  refine ⟨B,?_,?_,?_,?_⟩
  · intro u hu
    by_cases h : u = x
    · subst u
      rw [special]
      exact ⟨singleton_subset_iff.mpr hy,Connected.of_subsingleton⟩
    rw [same h]
    exact ⟨(loc u ⟨hu,h⟩).1.trans sdiff_subset,(loc u ⟨hu,h⟩).2⟩
  · intro u hu v hv n
    by_cases h : u = x
    · subst u
      rw [special,same n.symm,disjoint_singleton_left]
      exact fun m => ((loc v ⟨hv,n.symm⟩).1 m).2 rfl
    by_cases k : v = x
    · subst v
      rw [same h,special,disjoint_singleton_right]
      exact fun m => ((loc u ⟨hu,h⟩).1 m).2 rfl
    rw [same h,same k]
    exact dis u ⟨hu,h⟩ v ⟨hv,k⟩ n
  · intro u hu v hv e
    by_cases h : u = x
    · subst u
      rw [special,same e.ne.symm]
      obtain ⟨z,hz,b,_⟩ := mark v ⟨hv,e.ne.symm⟩
      exact ⟨y,rfl,z,hz,(Eq.mp b e.symm).symm⟩
    by_cases k : v = x
    · subst v
      rw [same h,special]
      obtain ⟨z,hz,b,_⟩ := mark u ⟨hu,h⟩
      exact ⟨z,hz,y,rfl,Eq.mp b e⟩
    rw [same h,same k]
    exact adj u ⟨hu,h⟩ v ⟨hv,k⟩ e
  intro u hu
  by_cases h : u = x
  · subst u
    rw [special]
    exact ⟨y,rfl,xy⟩
  rw [same h]
  obtain ⟨z,hz,_,col⟩ := mark u ⟨hu,h⟩
  exact ⟨z,hz,col⟩

/-- Labelled comparison is preserved on adjoining one arbitrary vertex
to each graph. The original label on the distinguished vertex need only
increase along the selected subsequence. -/
theorem apex_step (G : SimpleGraph V) (H : Set V → Prop)
    (old : ∀ (δ : Type) (R : δ → δ → Prop) [IsPreorder δ R], WellQuasiOrdered R →
      ∀ (Q : ℕ → Set V), (∀ i, (Q i).Finite) → (∀ i, H (Q i)) →
      ∀ d : ℕ → V → δ, ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ Q i, M x ⊆ Q j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ Q i, ∃ z ∈ M x, R (d i x) (d j z))
    {γ : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite)
    (del : ∀ i, ∃ x ∈ X i, H (X i \ {x})) (d : ℕ → V → γ) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, G.Adj a b) ∧
      ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  classical
  choose x hx hd using del
  obtain ⟨f,mono⟩ := w.exists_monotone_subseq fun i => d i (x i)
  let R (a b : Prop × γ) := a.1 = b.1 ∧ L a.2 b.2
  let : IsPreorder (Prop × γ) R :=
    { refl := fun _ => ⟨rfl,refl_of L _⟩
      trans := fun _ _ _ a b => ⟨a.1.trans b.1,trans_of L a.2 b.2⟩ }
  have order : WellQuasiOrdered R := (Finite.wellQuasiOrdered (@Eq Prop)).prod w
  obtain ⟨i,j,lt,M,l,b,e,k⟩ := old _ R order (fun i => X (f i) \ {x (f i)})
    (fun i => (fin _).sdiff) (fun i => hd _) (fun i v => (G.Adj v (x (f i)),d (f i) v))
  exact ⟨f i,f j,f.strictMono lt,restore_one (hx _) (mono i j lt.le) l b e k⟩

/-! ## Dense blocks

We also allow arbitrarily large cliques and complete multipartite
graphs. More generally, suppose that each nontrivial induced subgraph
can be split into at most m smaller parts, edges between any two parts
being either all present or all absent. The recursion depth is unbounded.
A second minimal bad sequence argument gives labelled comparison even
by induced embeddings.
-/

set_option maxHeartbeats 1900000 in
theorem modular_embedding (G : SimpleGraph V) (m : ℕ)
    {γ : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite)
    (parts : ∀ i, ∀ A ⊆ X i, A.Nontrivial →
      ∃ (π : V → Fin m) (E : Fin m → Fin m → Prop),
        (∀ t, ∃ x ∈ A, π x ≠ t) ∧
        ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y)))
    (d : ℕ → V → γ) :
    ∃ i j, i < j ∧ ∃ f : V → V, MapsTo f (X i) (X j) ∧ InjOn f (X i) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y ↔ G.Adj (f x) (f y)) ∧
      ∀ x ∈ X i, L (d i x) (d j (f x)) := by
  classical
  let H (S : Set V) := ∀ A ⊆ S, A.Nontrivial →
    ∃ (π : V → Fin m) (E : Fin m → Fin m → Prop),
      (∀ t, ∃ x ∈ A, π x ≠ t) ∧
      ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y))
  let α := {s : Set V × (V → γ) // s.1.Finite ∧ H s.1}
  let P (a : α) := a.val.1
  let c (a : α) := a.val.2
  let R (a b : α) := ∃ f : V → V, MapsTo f (P a) (P b) ∧ InjOn f (P a) ∧
    (∀ x ∈ P a, ∀ y ∈ P a, G.Adj x y ↔ G.Adj (f x) (f y)) ∧
    ∀ x ∈ P a, L (c a x) (c b (f x))
  let : IsPreorder α R := by
    refine { refl := ?_, trans := ?_ }
    · exact fun _ => ⟨id,mapsTo_id _,injOn_id _,fun _ _ _ _ => Iff.rfl,fun _ _ => refl_of L _⟩
    rintro a b t ⟨f,fm,fi,fe,fl⟩ ⟨g,gm,gi,ge,gl⟩
    exact ⟨g ∘ f,gm.comp fm,gi.comp fi fm,
      fun x h y k => (fe x h y k).trans (ge _ (fm h) _ (fm k)),
      fun x h => trans_of L (fl x h) (gl _ (fm h))⟩
  suffices ordered : WellQuasiOrdered R from ordered fun i => ⟨(X i,d i),fin i,parts i⟩
  let rank (a) := (P a).ncard
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rank]
  rintro ⟨f,bad,minimal⟩
  let C := {z | ∃ n, rank z < rank (f n) ∧ R z (f n)}
  have order : C.PartiallyWellOrderedOn R := smaller_predecessors R rank bad minimal
  have inhabitedP (n) : (P (f n)).Nonempty := by
    by_contra h
    apply bad.2 _ _ (Nat.lt_succ_self n)
    exact ⟨id,fun x k => (h ⟨x,k⟩).elim,injOn_id _,fun _ _ _ _ => Iff.rfl,
      fun x k => (h ⟨x,k⟩).elim⟩
  choose v hv using inhabitedP
  obtain ⟨g,mono⟩ := w.exists_monotone_subseq (fun i => c (f i) (v i))
  let t (i : ℕ) := f (g i)
  have size (i) : (P (t i)).Nontrivial := by
    by_contra no
    have one := Set.not_nontrivial_iff.mp no
    apply bad.2 _ _ (g.strictMono (Nat.lt_succ_self i))
    let u := v (g (i+1))
    change R (t i) (t (i+1))
    refine ⟨fun _ => u,fun _ _ => hv _,fun _ a _ b _ => one a b,?_,?_⟩
    · intro x hx y hy
      rw [one hx hy]
      simp
    intro x h
    rw [one h (hv (g i))]
    exact mono i _ (Nat.le_succ _)
  choose p E miss cross using fun i => (t i).property.2 (P (t i)) Subset.rfl (size i)
  let A (i : ℕ) (u : Fin m) := {x ∈ P (t i) | p i x = u}
  have sub (i u) : A i u ⊆ P (t i) := fun _ h => h.1
  have make (i u) : ∃ a : C, P a.val = A i u ∧ c a.val = c (t i) := by
    let a : α := ⟨(A i u,c (t i)),(t i).property.1.subset (sub i u),
      fun Z zs => (t i).property.2 Z (zs.trans (sub i u))⟩
    have lt : A i u ⊂ P (t i) := by
      obtain ⟨x,hx,n⟩ := miss i u
      exact ⟨sub _ _,fun h => n (h hx).2⟩
    have less : rank a < rank (t i) := Set.ncard_lt_ncard lt (t i).property.1
    have le : R a (t i) := ⟨id,fun _ h => sub _ _ h,injOn_id _,
      fun _ _ _ _ => Iff.rfl,fun _ _ => refl_of L _⟩
    exact ⟨⟨a,g i,less,le⟩,rfl,rfl⟩
  choose k kp kc using make
  let W (a b : C) := R a.val b.val
  let : IsPreorder C W := { refl := fun _ => refl_of R _, trans := fun _ _ _ => trans_of R }
  have pw : WellQuasiOrdered (fun x y : Fin m → C => ∀ u, W (x u) (y u)) :=
    WellQuasiOrdered.pi (r := fun _ => W) (fun _ => order)
  obtain ⟨i,j,lt,eq,h⟩ := ((Finite.wellQuasiOrdered (@Eq (Fin m → Fin m → Prop))).prod pw)
    (fun i => (E i,k i))
  have maps (u) : ∃ b : V → V, MapsTo b (A i u) (A j u) ∧ InjOn b (A i u) ∧
      (∀ x ∈ A i u, ∀ y ∈ A i u, G.Adj x y ↔ G.Adj (b x) (b y)) ∧
      ∀ x ∈ A i u, L (c (t i) x) (c (t j) (b x)) := by
    have hu : R (k i u).val (k j u).val := h u
    unfold R at hu
    rwa [kp,kp,kc,kc] at hu
  choose b bm bi be bl using maps
  let e (x : V) := b (p i x) x
  have hit (x) (hx : x ∈ P (t i)) : e x ∈ A j (p i x) := bm _ ⟨hx,rfl⟩
  apply bad.2 _ _ (g.strictMono lt)
  change R (t i) (t j)
  refine ⟨e,fun x hx => (hit x hx).1,?_,?_,fun x hx => bl _ x ⟨hx,rfl⟩⟩
  · intro x hx y hy same
    have py : p i y = p i x := (hit y hy).2.symm.trans ((congrArg (p j) same.symm).trans
      (hit x hx).2)
    apply bi (p i x) (show x ∈ A i _ from ⟨hx,rfl⟩) (show y ∈ A i _ from ⟨hy,py⟩)
    simpa only [e,py] using same
  intro x hx y hy
  by_cases same : p i y = p i x
  · unfold e
    rw [same]
    exact be _ x ⟨hx,rfl⟩ y ⟨hy,same⟩
  have n : p j (e x) ≠ p j (e y) := by rw [(hit x hx).2,(hit y hy).2]; exact Ne.symm same
  change E i = E j at eq
  rw [cross i x hx y hy (Ne.symm same),
    cross j _ (hit x hx).1 _ (hit y hy).1 n,(hit x hx).2,(hit y hy).2,eq]

/-- Alternate two operations: arbitrary assembly at cut vertices and
adjoining one vertex per block. Any fixed number of rounds preserves
labelled minor comparison. The graph at depth zero can have any number
of components. -/
theorem hierarchy (G : SimpleGraph V) (m : ℕ) (H : ℕ → Set V → Prop)
    (hered : ∀ k A B, A ⊆ B → H k B → H k A)
    (base : ∀ Q : Set V, Q.Finite → H 0 Q → Q.Nontrivial → (G.induce Q).Connected →
      (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) → ∀ A ⊆ Q, A.Nontrivial →
        ∃ (π : V → Fin m) (E : Fin m → Fin m → Prop),
          (∀ t, ∃ x ∈ A, π x ≠ t) ∧
          ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y)))
    (lower : ∀ k, ∀ Q : Set V, Q.Finite → H (k+1) Q → Q.Nontrivial →
      (G.induce Q).Connected → (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) →
      ∃ x ∈ Q, H k (Q \ {x})) (k : ℕ) :
    ∀ (γ : Type) (L : γ → γ → Prop) [IsPreorder γ L], WellQuasiOrdered L →
      ∀ (X : ℕ → Set V), (∀ i, (X i).Finite) → (∀ i, H k (X i)) →
      ∀ d : ℕ → V → γ, ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  induction k with
  | zero =>
    intro γ L _ w X fin ok d
    refine from_blocks G (H 0) (hered 0) ?_ L w X fin ok d
    intro δ R _ order Q f h n c block e
    obtain ⟨i,j,lt,t,small,inj,edge,lab⟩ := modular_embedding G m R order Q f
      (fun i => base _ (f i) (h i) (n i) (c i) (block i)) e
    exact ⟨i,j,lt,fun x => {t x},
      fun _ h => ⟨singleton_subset_iff.mpr (small h),Connected.of_subsingleton⟩,
      fun _ h _ k n => disjoint_singleton.mpr (fun eq => n (inj h k eq)),
      fun x h y k xy => ⟨_,rfl,_,rfl,(edge x h y k).mp xy⟩,fun x h => ⟨_,rfl,lab x h⟩⟩
  | succ k ih =>
    intro γ L _ w X fin ok d
    refine from_blocks G (H (k+1)) (hered _) ?_ L w X fin ok d
    intro δ R _ order Q f h n c block e
    exact apex_step G (H k) ih R order Q f
      (fun i => lower k _ (f i) (h i) (n i) (c i) (block i)) e

/-- Take at most k exceptions in each block. After deleting them,
every remaining block can itself be built by modular substitutions of
arity at most m. Both the choice of exceptions and the decomposition
may depend on the block. -/
theorem block_pair (G : SimpleGraph V) (k width : ℕ)
    {γ : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite)
    (bound : ∀ i, ∀ Q ⊆ X i, Q.Nontrivial → (G.induce Q).Connected →
      (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) →
      ∃ D ⊆ Q, D.Finite ∧ D.ncard ≤ k ∧
      ∀ U ⊆ Q \ D, U.Nontrivial → (G.induce U).Connected →
        (∀ b ∈ U, (G.induce (U \ {b})).Connected) →
        ∀ A ⊆ U, A.Nontrivial →
          ∃ (π : V → Fin width) (E : Fin width → Fin width → Prop),
            (∀ t, ∃ x ∈ A, π x ≠ t) ∧
            ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y)))
    (d : ℕ → V → γ) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, G.Adj a b) ∧
      ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  classical
  let H (m : ℕ) (S : Set V) := ∀ Q ⊆ S, Q.Nontrivial → (G.induce Q).Connected →
    (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) →
    ∃ D ⊆ Q, D.Finite ∧ D.ncard ≤ m ∧
    ∀ U ⊆ Q \ D, U.Nontrivial → (G.induce U).Connected →
      (∀ b ∈ U, (G.induce (U \ {b})).Connected) →
      ∀ A ⊆ U, A.Nontrivial →
        ∃ (π : V → Fin width) (E : Fin width → Fin width → Prop),
          (∀ t, ∃ x ∈ A, π x ≠ t) ∧
          ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y))
  have hered (m : ℕ) (A B : Set V) (sub : A ⊆ B) (h : H m B) : H m A :=
    fun Q qs => h Q (qs.trans sub)
  refine hierarchy G width H hered ?_ ?_ k γ L w X fin bound d
  · intro Q _ h n c block
    obtain ⟨D,_,f,z,ac⟩ := h Q Subset.rfl n c block
    have e := (Set.ncard_eq_zero f).mp (Nat.eq_zero_of_le_zero z)
    rw [e,sdiff_empty] at ac
    exact ac Q Subset.rfl n c block
  intro m Q _ h n c block
  obtain ⟨D,sub,f,z,ac⟩ := h Q Subset.rfl n c block
  by_cases hit : D.Nonempty
  · obtain ⟨x,hx⟩ := hit
    refine ⟨x,sub hx,?_⟩
    intro A a _ _ _
    have le : A ∩ D ⊆ D \ {x} := fun _ q => ⟨q.2,(a q.1).2⟩
    have size := (Set.ncard_le_ncard le f.sdiff).trans_lt
      (Set.ncard_sdiff_singleton_lt_of_mem hx f)
    refine ⟨A ∩ D,inter_subset_left,f.inter_of_right _,by omega,?_⟩
    intro U us
    exact ac U fun u m => ⟨(a (us m).1).1,fun k => (us m).2 ⟨(us m).1,k⟩⟩
  obtain ⟨x,hx⟩ := n.nonempty
  refine ⟨x,hx,?_⟩
  intro A a _ _ _
  refine ⟨∅,empty_subset _,finite_empty,by simp,?_⟩
  intro U us
  exact ac U fun u m => ⟨(a (us m).1).1,fun k => hit ⟨u,k⟩⟩

/-- The dense version of the unconditional self-minor theorem.
After at most k deletions per block, require only bounded modular
width on the resulting blocks. -/
theorem modular_block_model [Infinite V] (conn : G.Connected)
    (lf : ∀ x, (G.neighborSet x).Finite) (k width : ℕ)
    (bound : ∀ Q : Set V, Q.Nontrivial → (G.induce Q).Connected →
      (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) →
      Q.Finite ∧ ∃ D ⊆ Q, D.Finite ∧ D.ncard ≤ k ∧
      ∀ U ⊆ Q \ D, U.Nontrivial → (G.induce U).Connected →
        (∀ b ∈ U, (G.induce (U \ {b})).Connected) →
        ∀ A ⊆ U, A.Nontrivial →
          ∃ (π : V → Fin width) (E : Fin width → Fin width → Prop),
            (∀ t, ∃ x ∈ A, π x ≠ t) ∧
            ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y)))
    (F : Set V) (fin : F.Finite) :
    ∃ B, IsSelfMinorModel G B ∧ (∃ x, (B x).Nontrivial) ∧ ∀ x ∈ F, x ∈ B x := by
  have small : ¬∃ W : Set V, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected := by
    rintro ⟨W,inf,rob⟩
    have connected : (G.induce W).Connected := by
      obtain ⟨a,ha⟩ := inf.nonempty
      apply connected_by_exit ha
      intro U sub n step x hx
      obtain ⟨y,hy,ny⟩ := (inf.sdiff (show ({x,a} : Set V).Finite by simp)).nonempty
      have ax : a ∈ W \ {y} := ⟨ha,fun h => ny (Or.inr (show a = y from h).symm)⟩
      have xx : x ∈ W \ {y} := ⟨sub hx,fun h => ny (Or.inl (show x = y from h).symm)⟩
      exact no_closed_piece (rob y hy) ax (T := U ∩ (W \ {y})) inter_subset_right
        (fun h => n h.1) (fun u m v hv e => ⟨step u m.1 v hv.1 e,hv⟩) x ⟨hx,xx⟩
    exact inf (bound W inf.nontrivial connected rob).1
  refine finite_blocks conn lf small ?_ F fin
  intro P f c
  exact block_pair G k width Eq (Finite.wellQuasiOrdered _) P f
    (fun _ Q _ n ct b => (bound Q n ct b).2) c

/-- Unconditional self-minor theorem for locally finite graphs with
finite blocks of uniformly bounded feedback vertex number. A finite set
of prescribed vertices may all be kept in their own branches. -/
theorem bounded_block_model [Infinite V] (conn : G.Connected)
    (lf : ∀ x, (G.neighborSet x).Finite) (k : ℕ)
    (bound : ∀ Q : Set V, Q.Nontrivial → (G.induce Q).Connected →
      (∀ b ∈ Q, (G.induce (Q \ {b})).Connected) →
      Q.Finite ∧ ∃ D ⊆ Q, D.Finite ∧ D.ncard ≤ k ∧ (G.induce (Q \ D)).IsAcyclic)
    (F : Set V) (fin : F.Finite) :
    ∃ B, IsSelfMinorModel G B ∧ (∃ x, (B x).Nontrivial) ∧ ∀ x ∈ F, x ∈ B x := by
  refine modular_block_model conn lf k 2 ?_ F fin
  intro Q n c block
  obtain ⟨f,D,sub,fd,cap,tree⟩ := bound Q n c block
  refine ⟨f,D,sub,fd,cap,?_⟩
  intro U us nu cu bu A au na
  obtain ⟨x,y,pair,_⟩ := acyclic_block (acyclic_sub tree us) nu cu bu
  classical
  let p (z : V) : Fin 2 := if z = x then 0 else 1
  have inj : InjOn p A := by
    intro u hu v hv e
    have a := au hu
    have b := au hv
    rw [pair] at a b
    simp only [mem_insert_iff,mem_singleton_iff] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all [p]
  refine ⟨p,fun i j => ∃ a ∈ A, ∃ b ∈ A, p a = i ∧ p b = j ∧ G.Adj a b,?_,?_⟩
  · intro t
    obtain ⟨z,hz,w,hw,ne⟩ := na
    by_contra! h
    exact ne (inj hz hw ((h z hz).trans (h w hw).symm))
  intro u hu v hv _
  exact ⟨fun h => ⟨u,hu,v,hv,rfl,rfl,h⟩,by
    rintro ⟨a,ma,b,mb,eq,eq',edge⟩
    rwa [inj ma hu eq,inj mb hv eq'] at edge⟩

/-- The remaining finite comparison concerns 2-connected graphs
where even deleting i vertices from the i-th graph cannot make
every block have modular width at most i. The labels may be any
well-quasi-order, since a whole rooted fibre is used as a label.
This is a special case of Graph Minors XXIII, Theorem 1.7. -/
def H1 : Prop :=
  ∀ (V γ : Type) (G : SimpleGraph V) (L : γ → γ → Prop) [IsPreorder γ L],
    WellQuasiOrdered L → ∀ Q : ℕ → Set V,
      (∀ i, (Q i).Finite) → (∀ i, (Q i).Nontrivial) →
      (∀ i, (G.induce (Q i)).Connected) →
      (∀ i, ∀ b ∈ Q i, (G.induce (Q i \ {b})).Connected) →
      (∀ i, ¬∃ D ⊆ Q i, D.ncard ≤ i ∧
        ∀ U ⊆ Q i \ D, U.Nontrivial → (G.induce U).Connected →
          (∀ b ∈ U, (G.induce (U \ {b})).Connected) →
          ∀ A ⊆ U, A.Nontrivial →
            ∃ (π : V → Fin i) (E : Fin i → Fin i → Prop),
              (∀ t, ∃ x ∈ A, π x ≠ t) ∧
              ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y))) →
      ∀ d : ℕ → V → γ, ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ Q i, M x ⊆ Q j ∧ (G.induce (M x)).Connected) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ Q i, ∃ z ∈ M x, L (d i x) (d j z)

/-- Locally finite graphs in which every infinite connected region
with finite boundary contains an infinite 2-connected induced subgraph. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ U : Set V, U.Infinite → (G.induce U).Connected →
      {x ∈ U | ∃ y ∉ U, G.Adj x y}.Finite →
      ∃ W ⊆ U, W.Infinite ∧ ∀ x ∈ W, (G.induce (W \ {x})).Connected) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Enlarge the number of available parts by leaving some empty. -/
theorem more_parts {A : Set V} {m k : ℕ} (le : m ≤ k)
    (p : V → Fin m) (E : Fin m → Fin m → Prop)
    (away : ∀ t, ∃ x ∈ A, p x ≠ t)
    (uniform : ∀ x ∈ A, ∀ y ∈ A, p x ≠ p y → (G.Adj x y ↔ E (p x) (p y)))
    (non : A.Nonempty) :
    ∃ (π : V → Fin k) (B : Fin k → Fin k → Prop),
      (∀ t, ∃ x ∈ A, π x ≠ t) ∧
      ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ B (π x) (π y)) := by
  let f := Fin.castLEEmb le
  refine ⟨f ∘ p, fun i j => ∃ a b, f a = i ∧ f b = j ∧ E a b,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := non
    obtain ⟨y,hy,n⟩ := away (p x)
    by_contra! h
    exact n (f.injective ((h y hy).trans (h x hx).symm))
  intro x hx y hy n
  rw [uniform x hx y hy (fun eq => n (congrArg f eq))]
  refine ⟨fun h => ⟨p x,p y,rfl,rfl,h⟩,?_⟩
  rintro ⟨u,v,hu,hv,e⟩
  rwa [show u = p x from f.injective hu,show v = p y from f.injective hv] at e

/-- Comparison on the remaining blocks implies comparison on
all finite graphs. The bounded alternative uses no hypothesis. -/
theorem finite_comparison (hard : H1) (G : SimpleGraph V)
    {γ : Type} (L : γ → γ → Prop) [IsPreorder γ L] (w : WellQuasiOrdered L)
    (X : ℕ → Set V) (fin : ∀ i, (X i).Finite) (d : ℕ → V → γ) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ X i, M x ⊆ X j ∧ (G.induce (M x)).Connected) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X i, ∀ y ∈ X i, G.Adj x y → ∃ a ∈ M x, ∃ b ∈ M y, G.Adj a b) ∧
      ∀ x ∈ X i, ∃ z ∈ M x, L (d i x) (d j z) := by
  classical
  refine from_blocks G (fun _ => True) (fun _ _ _ _ => trivial) ?_ L w X fin (fun _ => trivial) d
  intro δ R _ order Q small _ n c b lab
  let ok (i k : ℕ) := ∃ D ⊆ Q i, D.ncard ≤ k ∧
    ∀ U ⊆ Q i \ D, U.Nontrivial → (G.induce U).Connected →
      (∀ b ∈ U, (G.induce (U \ {b})).Connected) →
      ∀ A ⊆ U, A.Nontrivial →
        ∃ (π : V → Fin k) (E : Fin k → Fin k → Prop),
          (∀ t, ∃ x ∈ A, π x ≠ t) ∧
          ∀ x ∈ A, ∀ y ∈ A, π x ≠ π y → (G.Adj x y ↔ E (π x) (π y))
  have ex (i) : ∃ k, ok i k := by
    refine ⟨_,Q i,Subset.rfl,le_rfl,?_⟩
    intro U us nu
    obtain ⟨x,hx⟩ := nu.nonempty
    exact ((us hx).2 (us hx).1).elim
  let size (i) := Nat.find (ex i)
  by_cases h : ∃ K, ∀ i, size i ≤ K
  · obtain ⟨K,bound⟩ := h
    refine block_pair G K K R order Q small ?_ lab
    intro i A sub _ _ _
    obtain ⟨D,ds,cap,parts⟩ := Nat.find_spec (ex i)
    have fd := (small i).subset ds
    refine ⟨A ∩ D,inter_subset_left,fd.inter_of_right _,
      (Set.ncard_le_ncard inter_subset_right fd).trans (cap.trans (bound i)),?_⟩
    intro U us nu cu bu Z zu nz
    have u : U ⊆ Q i \ D := fun _ h => ⟨sub (us h).1,fun k => (us h).2 ⟨(us h).1,k⟩⟩
    obtain ⟨p,E,away,uniform⟩ := parts U u nu cu bu Z zu nz
    exact more_parts (bound i) p E away uniform nz.nonempty
  obtain ⟨f,mono,grow⟩ :=
    OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.unbounded_sizes size h
  let s (i) := f (i+1)
  have lower (i) : ¬ok (s i) i := fun yes =>
    (show i < size (s i) from (Nat.lt_succ_self _).trans_le (grow.id_le _)).not_ge
      (Nat.find_min' (ex (s i)) yes)
  obtain ⟨i,j,lt,m⟩ := hard V δ G R order (Q ∘ s)
    (fun i => small _) (fun i => n _) (fun i => c _) (fun i => b _) lower (lab ∘ s)
  exact ⟨s i,s j,mono (Nat.succ_lt_succ lt),m⟩

/-- The unconditional theorem localizes. There is no condition on
the structure or degrees of vertices outside the region. -/
theorem bounded_region {U : Set V} (inf : U.Infinite) (c : (G.induce U).Connected)
    (lf : ∀ x : U, ((G.induce U).neighborSet x).Finite)
    (rim : {x ∈ U | ∃ y ∉ U, G.Adj x y}.Finite)
    (k : ℕ) (bound : ∀ Q : Set U, Q.Nontrivial → ((G.induce U).induce Q).Connected →
      (∀ b ∈ Q, ((G.induce U).induce (Q \ {b})).Connected) →
      Q.Finite ∧ ∃ D ⊆ Q, D.Finite ∧ D.ncard ≤ k ∧ ((G.induce U).induce (Q \ D)).IsAcyclic) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let : Infinite U := inf.to_subtype
  obtain ⟨B,m,p,fixed⟩ := bounded_block_model c lf k bound _
    (rim.preimage (Subtype.val_injective (p := U)).injOn)
  exact lift_region m p fun x h => fixed x ⟨x.property,h⟩

/-- The two remaining hypotheses suffice for the entire connected,
locally finite case, independently of the shape of the rays. -/
theorem locally_finite (pairs : H1) (residual : H2)
    [Countable V] [Infinite V] (conn : G.Connected) (lf : ∀ x, (G.neighborSet x).Finite) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  by_contra no
  apply no
  apply residual V G conn lf
  · rintro ⟨C,c,d,e⟩
    exact no (OMA.R_opg_seymours_self_minor_conjecture_R3.clique_model G C c d e)
  intro U inf c bd
  by_contra h
  exact no (region G lf inf c bd h (finite_comparison pairs _ Eq (Finite.wellQuasiOrdered _)))

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H2 := by
  intro pairs residual V _ _ G conn lf _ _ _ _
  exact locally_finite pairs residual conn lf

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R2
