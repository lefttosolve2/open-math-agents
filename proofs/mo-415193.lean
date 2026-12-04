import OMAStatements.S_mo_415193

/-!
Connectivity across cuts converts minimal connected graphs to maximal graphs
without a spanning biclique. A complement disconnects only when a cut has one
vertex on one side: otherwise two vertices on each side give two distinct
tree paths with the same endpoints.
-/

namespace OMA.R_mo_415193_R1

open SimpleGraph OMA.S_mo_415193

theorem cut_connected {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      ∃ u ∈ S, ∃ v ∈ Sᶜ, G.Adj u v := by
  classical
  constructor
  · intro connected S hs ht
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, ht⟩ := ht
    have cross : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S →
        ∃ u ∈ S, ∃ v ∈ Sᶜ, G.Adj u v := by
      intro a b p ha hb
      induction p with
      | nil => exact (hb ha).elim
      | @cons a c b adj tail ih =>
        by_cases hc : c ∈ S
        · exact ih hc hb
        · exact ⟨a, ha, c, hc, adj⟩
    exact cross (Classical.choice (connected s t)) hs ht
  · intro cut
    apply Connected.mk
    intro u v
    by_contra bad
    let S : Set V := {w | G.Reachable u w}
    obtain ⟨a, ha, b, hb, edge⟩ := cut S ⟨u, Reachable.rfl⟩ ⟨v, bad⟩
    exact hb ((show G.Reachable u a from ha).trans edge.reachable)

theorem cut_complement {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.Connected ↔ NoSpanningBiclique G := by
  rw [cut_connected]
  constructor
  · intro h S hs ht
    obtain ⟨u, hu, v, hv, hAdj⟩ := h S hs ht
    exact ⟨u, hu, v, hv, hAdj.2⟩
  · intro h S hs ht
    obtain ⟨u, hu, v, hv, hAdj⟩ := h S hs ht
    exact ⟨u, hu, v, hv, fun eq => hv (eq ▸ hu), hAdj⟩

theorem maximal_cut {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
      ∀ H : SimpleGraph V, G ≤ H → NoSpanningBiclique H → G = H := by
  rw [isTree_iff_minimal_connected]
  constructor
  · intro minimal
    refine ⟨(cut_complement G).mp minimal.prop, fun H hle hH => ?_⟩
    have anti := compl_le_compl hle
    have reverse := minimal.le_of_le (cut_complement H |>.mpr hH) anti
    exact le_antisymm hle (compl_le_compl_iff_le.mp reverse)
  · rintro ⟨cut, maximal⟩
    refine ⟨(cut_complement G).mpr cut, ?_⟩
    intro T conn le
    have anti : G ≤ Tᶜ := by simpa using compl_le_compl le
    have cutT : NoSpanningBiclique Tᶜ := (cut_complement Tᶜ).mp (by simpa using conn)
    have eq := congrArg (fun H : SimpleGraph V => Hᶜ) (maximal Tᶜ anti cutT)
    simpa using le_of_eq eq

theorem coloring {V : Type*} {G : SimpleGraph V} (tree : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  classical
  obtain ⟨c⟩ := tree.isBipartite
  refine ⟨fun v => decide (c v = 0), fun u v ne same => ?_⟩
  by_contra missing
  have diff := c.valid (show Gᶜ.Adj u v from ⟨ne, missing⟩)
  apply diff
  by_cases hu : c u = 0 <;> by_cases hv : c v = 0
  · exact hu.trans hv.symm
  · simp [hu, hv] at same
  · simp [hu, hv] at same
  · have one (x : Fin 2) (hx : x ≠ 0) : x = 1 := by fin_cases x <;> simp_all
    exact (one (c u) hu).trans (one (c v) hv).symm

theorem common_neighbors_unique {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {a b x y : V} (ab : a ≠ b) (ax : T.Adj a x) (xb : T.Adj x b)
    (ay : T.Adj a y) (yb : T.Adj y b) : x = y := by
  have twoPath (z : V) (az : T.Adj a z) (zb : T.Adj z b) :
      (Walk.cons az (Walk.cons zb Walk.nil)).IsPath := by
    refine (Walk.IsPath.nil.cons ?_).cons ?_
    · simpa using zb.ne
    · simpa [az.ne, ab]
  let p : T.Path a b := ⟨_, twoPath x ax xb⟩
  let q : T.Path a b := ⟨_, twoPath y ay yb⟩
  have heq := (tree.isAcyclic.subsingleton_path a b).elim p q
  simpa [p, q] using congrArg (fun p : T.Path a b => p.1.getVert 1) heq

theorem no_triangle {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {a b c : V} (ab : T.Adj a b) (bc : T.Adj b c) (ac : T.Adj a c) : False := by
  have path : (Walk.cons ab (Walk.cons bc Walk.nil)).IsPath := by
    refine (Walk.IsPath.nil.cons ?_).cons ?_
    · simpa using bc.ne
    · simpa [ab.ne, ac.ne]
  let p : T.Path a c := ⟨_, path⟩
  let q : T.Path a c := Path.singleton ac
  have eq := (tree.isAcyclic.subsingleton_path a c).elim p q
  have lengths := congrArg (fun p : T.Path a c => p.1.length) eq
  simp [p, q, Path.singleton] at lengths

theorem isolated_or_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (tree : Gᶜ.IsTree) :
    ¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
      ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  classical
  have single_cut : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ a ∈ S, ∀ b ∈ Sᶜ, ¬ G.Adj a b) →
      (∃ v, ∀ w, ¬ G.Adj v w) := by
    intro S hs ht noCross
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    have cross : ∀ u ∈ S, ∀ v ∈ Sᶜ, Gᶜ.Adj u v :=
      fun u hu v hv => ⟨fun eq => hv (eq ▸ hu), noCross u hu v hv⟩
    by_cases left : ∃ a' ∈ S, a' ≠ a
    · obtain ⟨a', ha', nea⟩ := left
      refine ⟨b, fun w adj => ?_⟩
      by_cases hw : w ∈ S
      · exact noCross w hw b hb adj.symm
      · exact adj.ne (common_neighbors_unique tree nea.symm
          (cross a ha b hb) (cross a' ha' b hb).symm
          (cross a ha w hw) (cross a' ha' w hw).symm)
    · refine ⟨a, fun w adj => ?_⟩
      by_cases hw : w ∈ S
      · exact left ⟨w, hw, adj.ne.symm⟩
      · exact noCross a ha w hw adj
  constructor
  · intro bad
    rw [cut_connected] at bad
    push Not at bad
    obtain ⟨S, hs, ht, missing⟩ := bad
    obtain ⟨v, hv⟩ := single_cut S hs ht missing
    refine ⟨v, hv, fun u w hu hw ne => ?_⟩
    by_contra missing
    exact no_triangle tree
      (show Gᶜ.Adj v u from ⟨hu.symm, hv u⟩)
      (show Gᶜ.Adj u w from ⟨ne, missing⟩)
      (show Gᶜ.Adj v w from ⟨hw.symm, hv w⟩)
  · rintro ⟨v, hv, _⟩ connected
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu, z, _, adj⟩ := (cut_connected G).mp connected {v}
      ⟨v, by simp⟩ ⟨w, by simpa using hw⟩
    have huv : u = v := by simpa using hu
    exact hv z (huv ▸ adj)

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (Chordal G ↔ Gᶜ.diam ≤ 3)

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2)

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G))

def H4 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
    ¬ Nonempty ((spider 3)ᶜ ↪g G))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_415193.main := by
  intro chordal paths spiderTwo spiderThree
  constructor
  · intro n G positive
    let : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
    exact maximal_cut G
  · intro n G tree
    refine ⟨coloring tree, chordal n G tree, ?_, paths n G tree,
      spiderTwo n G tree, spiderThree n G tree⟩
    intro hn
    let : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      intro eq
      have absurd := congrArg Fin.val eq
      simp at absurd⟩⟩
    exact isolated_or_connected tree

end OMA.R_mo_415193_R1

namespace TreeComplementChordal

open SimpleGraph OMA.S_mo_415193 OMA.R_mo_415193_R1

theorem distance_on_path {V : Type*} {T : SimpleGraph V} {u v : V}
    (tree : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, length⟩ := tree.connected.exists_path_of_dist u v
  have eq := (tree.isAcyclic.subsingleton_path u v).elim
    (⟨p, hp⟩ : T.Path u v) ⟨q, hq⟩
  exact (congrArg (fun r : T.Path u v => r.val.length) eq).trans length

theorem distance_between_indices {V : Type*} {T : SimpleGraph V} {u v : V} (p : T.Walk u v)
    (geodesic : p.length = T.dist u v) {i j : ℕ} (order : i ≤ j) (bound : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = j - i := by
  let q := (p.drop i).take (j - i)
  have contained : q.IsSubwalk p := ((p.drop i).isSubwalk_take _).trans (p.isSubwalk_drop _)
  have length := length_eq_dist_of_subwalk geodesic contained
  change ((p.drop i).take (j - i)).length = _ at length
  simpa [Walk.take_length, Walk.drop_length, Walk.drop_getVert,
    Nat.add_sub_of_le order, min_eq_left (by omega : j - i ≤ p.length - i)] using length.symm

theorem cycle_adjacency_by_value {n : ℕ} (atLeastTwo : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  have sub (a b : Fin n) :
      (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := by
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.val_sub]
    by_cases order : b.val ≤ a.val
    · have sum : n - b.val + a.val = a.val - b.val + n := by omega
      rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', sub i j, sub j i]
  aesop

theorem forbidden_long_cycles {V : Type*} {G : SimpleGraph V} (tree : Gᶜ.IsTree) (k : ℕ)
    (e : cycleGraph (k + 5) ↪g G) : False := by
  have complementEdge {i j : Fin (k + 5)} (ne : i ≠ j)
      (nonedge : ¬ (cycleGraph (k + 5)).Adj i j) : Gᶜ.Adj (e i) (e j) :=
    ⟨fun eq => ne (e.injective eq), fun edge => nonedge (e.map_rel_iff.mp edge)⟩
  cases k with
  | zero =>
    let c (i : Fin 5) := tree.coloringTwo (e i)
    have odd : ∀ b : Fin 5 → Fin 2,
        b 0 = b 2 ∨ b 2 = b 4 ∨ b 4 = b 1 ∨ b 1 = b 3 ∨ b 3 = b 0 := by decide +kernel
    rcases odd c with h | h | h | h | h
    · exact tree.coloringTwo.valid (complementEdge (i := 0) (j := 2) (by decide) (by decide)) h
    · exact tree.coloringTwo.valid (complementEdge (i := 2) (j := 4) (by decide) (by decide)) h
    · exact tree.coloringTwo.valid (complementEdge (i := 4) (j := 1) (by decide) (by decide)) h
    · exact tree.coloringTwo.valid (complementEdge (i := 1) (j := 3) (by decide) (by decide)) h
    · exact tree.coloringTwo.valid (complementEdge (i := 3) (j := 0) (by decide) (by decide)) h
  | succ k =>
    let i : Fin (k.succ + 5) := ⟨0, by omega⟩
    let j : Fin (k.succ + 5) := ⟨2, by omega⟩
    let l : Fin (k.succ + 5) := ⟨4, by omega⟩
    have ij : ¬ (cycleGraph (k.succ + 5)).Adj i j := by
      rw [cycle_adjacency_by_value (by omega)]
      simp [i, j] <;> omega
    have jl : ¬ (cycleGraph (k.succ + 5)).Adj j l := by
      rw [cycle_adjacency_by_value (by omega)]
      simp [j, l]
    have il : ¬ (cycleGraph (k.succ + 5)).Adj i l := by
      rw [cycle_adjacency_by_value (by omega)]
      simp [i, l] <;> omega
    have ne01 : i ≠ j := by intro h; have val := congrArg Fin.val h; simp [i, j] at val
    have ne12 : j ≠ l := by intro h; have val := congrArg Fin.val h; simp [j, l] at val
    have ne02 : i ≠ l := by intro h; have val := congrArg Fin.val h; simp [i, l] at val
    exact no_triangle tree (complementEdge ne01 ij) (complementEdge ne12 jl) (complementEdge ne02 il)

theorem induced_square_of_large_diameter {V : Type*} {G : SimpleGraph V}
    (tree : Gᶜ.IsTree) (large : 3 < Gᶜ.diam) :
    Nonempty (cycleGraph 4 ↪g G) := by
  classical
  let : Nonempty V := tree.connected.nonempty
  obtain ⟨u, v, dist⟩ := Gᶜ.exists_dist_eq_diam
  obtain ⟨p, path, length⟩ := tree.connected.exists_path_of_dist u v
  have long : 4 ≤ p.length := by omega
  let pos : Fin 4 → Fin 5 := ![0, 3, 1, 4]
  have posInjective : Function.Injective pos := by decide +kernel
  let f : Fin 4 → V := fun i => p.getVert (pos i).val
  have indexBound (i : Fin 4) : (pos i).val ≤ p.length := by
    have h := (pos i).isLt
    omega
  have inj : Function.Injective f := by
    intro i j eq
    exact posInjective (Fin.ext (path.getVert_injOn (indexBound i) (indexBound j) eq))
  have edges (i j : Fin 4) :
      Gᶜ.Adj (f i) (f j) ↔ (pos i).val + 1 = (pos j).val ∨ (pos j).val + 1 = (pos i).val := by
    rw [← dist_eq_one_iff_adj]
    by_cases order : (pos i).val ≤ (pos j).val
    · change Gᶜ.dist (p.getVert (pos i).val) (p.getVert (pos j).val) = 1 ↔ _
      rw [distance_between_indices p length order (indexBound j)]
      omega
    · change Gᶜ.dist (p.getVert (pos i).val) (p.getVert (pos j).val) = 1 ↔ _
      rw [dist_comm, distance_between_indices p length (by omega) (indexBound i)]
      omega
  have square : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
      i ≠ j ∧ ¬ ((pos i).val + 1 = (pos j).val ∨ (pos j).val + 1 = (pos i).val) := by decide +kernel
  refine ⟨⟨⟨f, inj⟩, ?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  rw [square i j, ← edges i j]
  constructor
  · intro adj
    exact ⟨fun eq => adj.ne (congrArg f eq), fun comp => comp.2 adj⟩
  · rintro ⟨ne, ncomp⟩
    by_contra absent
    exact ncomp ⟨fun eq => ne (inj eq), absent⟩

theorem four_path_of_distance_two {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {a b c d : V} (ab : T.Adj a b) (cd : T.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (noAD : ¬ T.Adj a d) (noBC : ¬ T.Adj b c)
    (two : T.dist a c = 2) : T.dist b d = 4 := by
  have edist : T.edist a c = 2 := by
    have eq : (T.edist a c).toNat = 2 := two
    exact ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0) |>.mp eq
  obtain ⟨x, common⟩ := (edist_eq_two_iff.mp edist).2.2
  have ax : T.Adj a x := (T.mem_commonNeighbors.mp common).1
  have xc : T.Adj x c := (T.mem_commonNeighbors.mp common).2.symm
  have bx : b ≠ x := fun eq => noBC (eq ▸ xc)
  have xd : x ≠ d := fun eq => noAD (eq ▸ ax)
  let p := Walk.cons ab.symm (Walk.cons ax (Walk.cons xc (Walk.cons cd Walk.nil)))
  have hp : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, Walk.IsPath.nil, ab.ne.symm, bx, bc, bd, ax.ne, ac, ad,
      xc.ne, xd, cd.ne]
  simpa [p] using (distance_on_path tree hp).symm

theorem large_diameter_of_induced_square {V : Type*} [Finite V] {G : SimpleGraph V}
    (tree : Gᶜ.IsTree) (e : cycleGraph 4 ↪g G) : 3 < Gᶜ.diam := by
  let : Nonempty V := tree.connected.nonempty
  let a := e 0
  let b := e 2
  let c := e 1
  let d := e 3
  have ne {i j : Fin 4} (neq : i ≠ j) : e i ≠ e j := fun eq => neq (e.injective eq)
  have comp {i j : Fin 4} (neq : i ≠ j) (absent : ¬ (cycleGraph 4).Adj i j) :
      Gᶜ.Adj (e i) (e j) := ⟨ne neq, fun edge => absent (e.map_rel_iff.mp edge)⟩
  have noComp {i j : Fin 4} (yes : (cycleGraph 4).Adj i j) : ¬ Gᶜ.Adj (e i) (e j) :=
    fun edge => edge.2 (e.map_rel_iff.mpr yes)
  have ab : Gᶜ.Adj a b := comp (by decide) (by decide)
  have cd : Gᶜ.Adj c d := comp (by decide) (by decide)
  have ac : a ≠ c := ne (by decide)
  have ad : a ≠ d := ne (by decide)
  have bc : b ≠ c := ne (by decide)
  have bd : b ≠ d := ne (by decide)
  have noAC : ¬ Gᶜ.Adj a c := noComp (by decide)
  have noAD : ¬ Gᶜ.Adj a d := noComp (by decide)
  have noBC : ¬ Gᶜ.Adj b c := noComp (by decide)
  have noBD : ¬ Gᶜ.Adj b d := noComp (by decide)
  by_contra! small
  have diamF : Gᶜ.ediam ≠ ⊤ := (connected_iff_ediam_ne_top).mp tree.connected
  have upper (x y : V) : Gᶜ.dist x y ≤ 3 := (dist_le_diam diamF).trans small
  have lower {x y : V} (xy : x ≠ y) (no : ¬ Gᶜ.Adj x y) : 2 ≤ Gᶜ.dist x y := by
    have pos := tree.connected.pos_dist_of_ne xy
    have notOne := mt dist_eq_one_iff_adj.mp no
    omega
  have step := tree.dist_eq_dist_add_one_of_adj c ab
  rw [dist_comm (u := c) (v := a), dist_comm (u := c) (v := b)] at step
  have choice : Gᶜ.dist a c = 2 ∨ Gᶜ.dist b c = 2 := by
    have ha := lower ac noAC
    have hb := lower bc noBC
    have ha' := upper a c
    have hb' := upper b c
    omega
  rcases choice with h | h
  · have eq := four_path_of_distance_two tree ab cd ac ad bc bd noAD noBC h
    have := upper b d
    omega
  · have eq := four_path_of_distance_two tree ab.symm cd bc bd ac ad noBD noAC h
    have := upper a d
    omega

end TreeComplementChordal

theorem OMA.treeComplementChordal : OMA.R_mo_415193_R1.H1 := by
  intro n G tree
  constructor
  · intro chordal
    by_contra! large
    exact chordal 0 (TreeComplementChordal.induced_square_of_large_diameter tree large)
  · intro small k h
    obtain ⟨e⟩ := h
    cases k with
    | zero => exact (not_lt_of_ge small) (TreeComplementChordal.large_diameter_of_induced_square tree e)
    | succ k => exact TreeComplementChordal.forbidden_long_cycles tree k e

namespace TreeComplementPaths

open SimpleGraph OMA.S_mo_415193

theorem degree_pathGraph (n : ℕ) (v : Fin n) :
    Nat.card ((pathGraph n).neighborSet v) ≤ 2 := by
  classical
  let side : (pathGraph n).neighborSet v → Bool := fun u => decide (u.1.val < v.val)
  have injective : Function.Injective side := by
    intro a b h
    have ha := pathGraph_adj.mp a.2
    have hb := pathGraph_adj.mp b.2
    apply Subtype.ext
    apply Fin.ext
    dsimp [side] at h
    by_cases h₁ : a.1.val < v.val <;> by_cases h₂ : b.1.val < v.val
    · omega
    · simp [h₁, h₂] at h
    · simp [h₁, h₂] at h
    · omega
  simpa using Nat.card_le_card_of_injective side injective

theorem three_neighbors {V : Type*} [Finite V] {T : SimpleGraph V} {v a b c : V}
    (ha : T.Adj v a) (hb : T.Adj v b) (hc : T.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Nat.card (T.neighborSet v) := by
  let points : Fin 3 → T.neighborSet v := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have injective : Function.Injective points := by
    intro i j eq
    have same := congrArg (fun x : T.neighborSet v => x.val) eq
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (hab (by simpa [points] using same)).elim
    · exact (hac (by simpa [points] using same)).elim
    · exact (hab (by simpa [points] using same.symm)).elim
    · exact (hbc (by simpa [points] using same)).elim
    · exact (hac (by simpa [points] using same.symm)).elim
    · exact (hbc (by simpa [points] using same.symm)).elim
  simpa using Nat.card_le_card_of_injective points injective

theorem spanning_path_of_small_degree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (tree : T.IsTree) (bound : ∀ v, Nat.card (T.neighborSet v) ≤ 2) : PathShape T := by
  classical
  let : Nonempty V := tree.connected.nonempty
  obtain ⟨vertex⟩ : Nonempty V := inferInstance
  let attainable (k : ℕ) : Prop :=
    ∃ a b : V, ∃ p : T.Walk a b, p.IsPath ∧ p.length = k
  have zero : attainable 0 := ⟨vertex, vertex, Walk.nil, Walk.IsPath.nil, rfl⟩
  let longest := Nat.findGreatest attainable (Fintype.card V)
  obtain ⟨a, b, p, hp, length⟩ : attainable longest :=
    Nat.findGreatest_spec (Nat.zero_le _) zero
  have maximal {u v : V} {q : T.Walk u v} (hq : q.IsPath) : q.length ≤ p.length := by
    have size := hq.support_nodup.length_le_card
    rw [Walk.length_support] at size
    rw [length]
    exact Nat.le_findGreatest (Nat.le_of_succ_le size) ⟨u, v, q, hq, rfl⟩
  have spanning : p.toSubgraph.IsSpanning := by
    intro w
    apply p.mem_verts_toSubgraph.mpr
    by_contra outside
    let S : Set V := {v | v ∈ p.support}
    obtain ⟨x, hx, y, hy, adj⟩ := (OMA.R_mo_415193_R1.cut_connected T).mp tree.connected S
      ⟨a, p.start_mem_support⟩ ⟨w, outside⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hx
    rw [Walk.length_support] at hi
    have hi' : i ≤ p.length := by omega
    have chosen : p.getVert i = x := (p.getVert_eq_support_getElem hi').trans eq
    by_cases first : i = 0
    · have ax : a = x := by simpa [first] using chosen
      have edge : T.Adj y a := ax.symm ▸ adj.symm
      have length := maximal (hp.cons (show y ∉ p.support from hy) (h := edge))
      simp at length
    by_cases last : i = p.length
    · have bx : b = x := by simpa [last] using chosen
      have edge : T.Adj y b := bx.symm ▸ adj.symm
      have absent : y ∉ p.reverse.support := by
        simpa using (show y ∉ p.support from hy)
      have length := maximal (hp.reverse.cons absent (h := edge))
      simp at length
    have prior : T.Adj x (p.getVert (i - 1)) := by
      have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      rwa [show i - 1 + 1 = i by omega, chosen] at h
    have next : T.Adj x (p.getVert (i + 1)) := by
      simpa only [chosen] using p.adj_getVert_succ (i := i) (by omega)
    have distinct : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro same
      have equal := hp.getVert_injOn (by change i - 1 ≤ p.length; omega)
        (by change i + 1 ≤ p.length; omega) same
      omega
    have neOutside (j : ℕ) : p.getVert j ≠ y :=
      fun same => hy (show y ∈ p.support from same ▸ p.getVert_mem_support j)
    have three := three_neighbors prior next adj distinct (neOutside (i - 1)) (neOutside (i + 1))
    have two := bound x
    omega
  let through := p.toSubgraph.spanningCoeEquivCoeOfSpanning spanning
  have connected := through.connected_iff.mpr p.toSubgraph_connected
  have minimal := isTree_iff_minimal_connected.mp tree
  have edges : p.toSubgraph.spanningCoe = T :=
    le_antisymm p.toSubgraph.spanningCoe_le
      (minimal.le_of_le connected p.toSubgraph.spanningCoe_le)
  rw [← edges]
  exact ⟨p.length + 1, ⟨hp.pathGraphIsoToSubgraph.trans through.symm⟩⟩

end TreeComplementPaths

theorem OMA.treeComplementPaths : OMA.R_mo_415193_R1.H2 := by
  intro n G tree
  constructor
  · rintro ⟨k, ⟨e⟩⟩ v
    have equiv := Nat.card_congr (e.symm.mapNeighborSet v)
    exact equiv.le.trans (TreeComplementPaths.degree_pathGraph k (e.symm v))
  · exact TreeComplementPaths.spanning_path_of_small_degree tree

namespace TreeComplementPruning

open SimpleGraph OMA.S_mo_415193

def retained {V : Type*} (T : SimpleGraph V) : Set V :=
  {v | Nat.card (T.neighborSet v) ≠ 1}

def trim {V : Type*} (T : SimpleGraph V) : SimpleGraph (retained T) :=
  T.induce (retained T)

theorem trim_preconnected {V : Type*} {T : SimpleGraph V} (tree : T.Preconnected) :
    (trim T).Preconnected := by
  apply tree.induce_of_degree_eq_one
  intro v removed
  have one : Nat.card (T.neighborSet v) = 1 := by
    by_contra h
    exact removed h
  intro x hx y hy
  exact congrArg Subtype.val
    ((Nat.card_eq_one_iff_unique.mp one).1.allEq ⟨x, hx⟩ ⟨y, hy⟩)

theorem trim_acyclic {V : Type*} {T : SimpleGraph V} (forest : T.IsAcyclic) :
    (trim T).IsAcyclic := forest.induce _

theorem kept_of_two_neighbors {V : Type*} {T : SimpleGraph V} {v a b : V}
    (ha : T.Adj v a) (hb : T.Adj v b) (distinct : a ≠ b) : v ∈ retained T := by
  intro one
  exact distinct (congrArg Subtype.val
    ((Nat.card_eq_one_iff_unique.mp one).1.allEq ⟨a, ha⟩ ⟨b, hb⟩))

theorem extend_from_kept {V : Type*} {T : SimpleGraph V} {v a : V}
    (kept : v ∈ retained T) (ha : T.Adj v a) : ∃ b, b ≠ a ∧ T.Adj v b := by
  classical
  by_contra! noAlternative
  apply kept
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨a, ha⟩, ?_⟩
  intro b
  apply Subtype.ext
  by_contra ne
  exact noAlternative b.val ne b.prop

theorem spider_connected (k : ℕ) : (spider k).Connected := by
  apply (connected_iff_exists_forall_reachable (spider k)).mpr
  refine ⟨none, ?_⟩
  have along (arm : Fin 3) (j : ℕ) (bound : j < k) :
      (spider k).Reachable none (some (arm, ⟨j, bound⟩)) := by
    induction j with
    | zero =>
      exact (show (spider k).Adj none (some (arm, ⟨0, bound⟩)) from rfl).reachable
    | succ j ih =>
      have prev : j < k := by omega
      have edge : (spider k).Adj (some (arm, ⟨j, prev⟩)) (some (arm, ⟨j + 1, bound⟩)) :=
        ⟨rfl, Or.inl rfl⟩
      exact (ih prev).trans edge.reachable
  intro vertex
  cases vertex with
  | none => exact Reachable.rfl
  | some v => exact along v.1 v.2.val v.2.isLt

theorem tree_embedding_of_hom {A V : Type*} {S : SimpleGraph A} {T : SimpleGraph V}
    (conn : S.Connected) (tree : T.IsTree) (f : S →g T) (inj : Function.Injective f) :
    Nonempty (S ↪g T) := by
  refine ⟨⟨⟨f, inj⟩, ?_⟩⟩
  intro a b
  change T.Adj (f a) (f b) ↔ S.Adj a b
  refine ⟨?_, f.map_adj⟩
  intro edge
  obtain ⟨p, path⟩ := conn.exists_isPath a b
  have imagePath : (p.map f).IsPath := path.map inj
  have eq := (tree.isAcyclic.subsingleton_path (f a) (f b)).elim
    (⟨p.map f, imagePath⟩ : T.Path (f a) (f b)) (Path.singleton edge)
  have short := congrArg (fun q : T.Path (f a) (f b) => q.val.length) eq
  exact p.adj_of_length_eq_one (by simpa [Path.singleton] using short)

theorem spider_of_three_paths {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {root : V} {k : ℕ} {tip : Fin 3 → V}
    (p : (arm : Fin 3) → T.Walk root (tip arm))
    (simple : ∀ arm, (p arm).IsPath) (length : ∀ arm, (p arm).length = k)
    (firstDistinct : Function.Injective fun arm => (p arm).getVert 1) :
    Nonempty (spider k ↪g T) := by
  classical
  let image : Option (Fin 3 × Fin k) → V
    | none => root
    | some (arm, j) => (p arm).getVert (j.val + 1)
  have depth (arm : Fin 3) (j : Fin k) :
      T.dist root ((p arm).getVert (j.val + 1)) = j.val + 1 := by
    obtain ⟨q, path, dist⟩ := tree.connected.exists_path_of_dist root (tip arm)
    have eq := (tree.isAcyclic.subsingleton_path root (tip arm)).elim
      (⟨p arm, simple arm⟩ : T.Path root (tip arm)) ⟨q, path⟩
    have shortest : (p arm).length = T.dist root (tip arm) :=
      (congrArg (fun path : T.Path root (tip arm) => path.val.length) eq).trans dist
    have short := length_eq_dist_of_subwalk shortest ((p arm).isSubwalk_take (j.val + 1))
    simpa [Walk.take_length, length arm, min_eq_left (Nat.succ_le_of_lt j.isLt)] using short.symm
  have injective : Function.Injective image := by
    intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        change root = (p b.1).getVert (b.2.val + 1) at eq
        have h := depth b.1 b.2
        rw [← eq, dist_self] at h
        omega
    | some a =>
      cases b with
      | none =>
        change (p a.1).getVert (a.2.val + 1) = root at eq
        have h := depth a.1 a.2
        rw [eq, dist_self] at h
        omega
      | some b =>
        change (p a.1).getVert (a.2.val + 1) = (p b.1).getVert (b.2.val + 1) at eq
        have indexEq := (depth a.1 a.2).symm.trans
          ((congrArg (T.dist root) eq).trans (depth b.1 b.2))
        let q := (p a.1).take (a.2.val + 1)
        let r := ((p b.1).take (b.2.val + 1)).copy rfl eq.symm
        have left : q.IsPath := (simple a.1).take _
        have right : r.IsPath := by
          dsimp [r]
          rw [Walk.isPath_copy]
          exact (simple b.1).take _
        have pathsEq := (tree.isAcyclic.subsingleton_path root _).elim
          (⟨q, left⟩ : T.Path root ((p a.1).getVert (a.2.val + 1))) ⟨r, right⟩
        have firstEq := congrArg
          (fun u : T.Path root ((p a.1).getVert (a.2.val + 1)) => u.val.getVert 1) pathsEq
        have armEq : a.1 = b.1 := firstDistinct (by
          simpa [q, r, min_eq_right (by omega : 1 ≤ a.2.val + 1),
            min_eq_right (by omega : 1 ≤ b.2.val + 1)] using firstEq)
        exact congrArg some (Prod.ext armEq (Fin.ext (by omega)))
  have maps {a b : Option (Fin 3 × Fin k)} (edge : (spider k).Adj a b) : T.Adj (image a) (image b) := by
    cases a with
    | none =>
      cases b with
      | none => contradiction
      | some b =>
        have index : b.2.val = 0 := edge
        have h := (p b.1).adj_getVert_succ (i := 0) (by rw [length]; have := b.2.isLt; omega)
        simpa [image, index] using h
    | some a =>
      cases b with
      | none =>
        have index : a.2.val = 0 := edge
        have h := (p a.1).adj_getVert_succ (i := 0) (by rw [length]; have := a.2.isLt; omega)
        simpa [image, index] using h.symm
      | some b =>
        obtain ⟨arm, i⟩ := a
        obtain ⟨arm', j⟩ := b
        change arm = arm' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) at edge
        rcases edge with ⟨rfl, succ | succ⟩
        · have h := (p arm).adj_getVert_succ (i := i.val + 1) (by
            rw [length, succ]
            exact j.isLt)
          rw [show i.val + 1 + 1 = j.val + 1 by omega] at h
          exact h
        · have h := (p arm).adj_getVert_succ (i := j.val + 1) (by
            rw [length, succ]
            exact i.isLt)
          rw [show j.val + 1 + 1 = i.val + 1 by omega] at h
          exact h.symm
  exact tree_embedding_of_hom (spider_connected k) tree ⟨image, maps⟩ injective

end TreeComplementPruning

namespace TreeComplementPruning

open SimpleGraph OMA.S_mo_415193

theorem degree_le_two {V : Type*} {T : SimpleGraph V} (path : PathShape T) (v : V) :
    Nat.card (T.neighborSet v) ≤ 2 := by
  obtain ⟨k, ⟨e⟩⟩ := path
  have eq := Nat.card_congr (e.symm.mapNeighborSet v)
  exact eq.le.trans (TreeComplementPaths.degree_pathGraph k (e.symm v))

theorem path_of_degree_le_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (connected : T.Preconnected) (forest : T.IsAcyclic)
    (degree : ∀ v, Nat.card (T.neighborSet v) ≤ 2) : PathShape T := by
  classical
  cases isEmpty_or_nonempty V with
  | inl empty =>
    let : IsEmpty V := empty
    exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty (Fin 0) V, fun {i} => Fin.elim0 i⟩⟩⟩
  | inr nonempty =>
    let : Nonempty V := nonempty
    let : Fintype V := Fintype.ofFinite V
    exact TreeComplementPaths.spanning_path_of_small_degree
      (IsTree.mk (Connected.mk connected) forest) degree

theorem three_neighbors_of_not_path {V : Type*} [Finite V] {T : SimpleGraph V}
    (connected : T.Preconnected) (forest : T.IsAcyclic) (bad : ¬ PathShape T) :
    ∃ v, Nonempty (Fin 3 ↪ T.neighborSet v) := by
  classical
  have h : ¬ ∀ v, Nat.card (T.neighborSet v) ≤ 2 :=
    fun bound => bad (path_of_degree_le_two connected forest bound)
  push Not at h
  obtain ⟨v, hv⟩ := h
  let : Fintype (T.neighborSet v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hv
  obtain ⟨e⟩ := Fin.nonempty_embedding_iff.mpr (Nat.succ_le_of_lt hv)
  exact ⟨v, ⟨e.trans (Fintype.equivFin (T.neighborSet v)).symm.toEmbedding⟩⟩

def trim_spider {V : Type*} {T : SimpleGraph V} {k : ℕ}
    (e : spider (k + 1) ↪g T) : spider k ↪g trim T := by
  let lift : Option (Fin 3 × Fin k) → Option (Fin 3 × Fin (k + 1)) :=
    Option.map fun p => (p.1, p.2.castLE (Nat.le_succ k))
  have liftInj : Function.Injective lift := by
    apply Option.map_injective
    intro x y h
    exact Prod.ext (congrArg (fun p : Fin 3 × Fin (k + 1) => p.1) h)
      (Fin.ext (congrArg (fun p : Fin 3 × Fin (k + 1) => p.2.val) h))
  have rootKept : e none ∈ retained T := by
    let a : Option (Fin 3 × Fin (k + 1)) := some (0, ⟨0, Nat.succ_pos k⟩)
    let b : Option (Fin 3 × Fin (k + 1)) := some (1, ⟨0, Nat.succ_pos k⟩)
    refine kept_of_two_neighbors (e.map_rel_iff.mpr (show (spider (k + 1)).Adj none a from rfl))
      (e.map_rel_iff.mpr (show (spider (k + 1)).Adj none b from rfl)) ?_
    intro he
    have h : (0 : Fin 3) = 1 := by simpa [a, b] using e.injective he
    contradiction
  have kept (v : Option (Fin 3 × Fin k)) : e (lift v) ∈ retained T := by
    cases v with
    | none => exact rootKept
    | some v =>
      let p : Option (Fin 3 × Fin (k + 1)) := lift (some v)
      let succ : Option (Fin 3 × Fin (k + 1)) := some (v.1, ⟨v.2.val + 1, by
        have := v.2.isLt
        omega⟩)
      have hs : (spider (k + 1)).Adj p succ := ⟨rfl, Or.inl rfl⟩
      by_cases start : v.2.val = 0
      · have hr : (spider (k + 1)).Adj p none := start
        exact kept_of_two_neighbors (e.map_rel_iff.mpr hr) (e.map_rel_iff.mpr hs) (fun eq => by
          have := e.injective eq
          simp [succ] at this)
      · let pred : Option (Fin 3 × Fin (k + 1)) := some (v.1, ⟨v.2.val - 1, by
          have := v.2.isLt
          omega⟩)
        have hp : (spider (k + 1)).Adj p pred := ⟨rfl, Or.inr (by
          change v.2.val - 1 + 1 = v.2.val
          omega)⟩
        exact kept_of_two_neighbors (e.map_rel_iff.mpr hp) (e.map_rel_iff.mpr hs) (fun eq => by
          have h := e.injective eq
          have h' := congrArg (Option.map fun p : Fin 3 × Fin (k + 1) => p.2.val) h
          simp [pred, succ] at h')
  refine ⟨⟨fun v => ⟨e (lift v), kept v⟩, ?_⟩, ?_⟩
  · intro a b eq
    exact liftInj (e.injective (congrArg Subtype.val eq))
  · intro x y
    change T.Adj (e (lift x)) (e (lift y)) ↔ (spider k).Adj x y
    rw [e.map_adj_iff]
    cases x <;> cases y <;> rfl

theorem not_path_of_spider_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (e : spider 1 ↪g T) : ¬ PathShape T := by
  intro path
  let a : Option (Fin 3 × Fin 1) := some (0, 0)
  let b : Option (Fin 3 × Fin 1) := some (1, 0)
  let c : Option (Fin 3 × Fin 1) := some (2, 0)
  have many := TreeComplementPaths.three_neighbors
    (e.map_rel_iff.mpr (show (spider 1).Adj none a from rfl))
    (e.map_rel_iff.mpr (show (spider 1).Adj none b from rfl))
    (e.map_rel_iff.mpr (show (spider 1).Adj none c from rfl))
    (fun h => (by decide : a ≠ b) (e.injective h))
    (fun h => (by decide : a ≠ c) (e.injective h))
    (fun h => (by decide : b ≠ c) (e.injective h))
  have few := degree_le_two path (e none)
  omega

theorem spider_two_of_not_path {V : Type*} [Finite V] {T : SimpleGraph V}
    (tree : T.IsTree) (bad : ¬ PathShape (trim T)) : Nonempty (spider 2 ↪g T) := by
  classical
  obtain ⟨root, ⟨neighbors⟩⟩ :=
    three_neighbors_of_not_path (trim_preconnected tree.connected.preconnected)
      (trim_acyclic tree.isAcyclic) bad
  let first (i : Fin 3) : retained T := (neighbors i).val
  have adj (i : Fin 3) : T.Adj root.val (first i).val := (neighbors i).prop
  have firstInj : Function.Injective (fun i => (first i).val) := by
    intro i j h
    exact neighbors.injective (Subtype.ext (Subtype.ext h))
  have extension (i : Fin 3) :
      ∃ b : V, b ≠ root.val ∧ T.Adj (first i).val b :=
    extend_from_kept (first i).prop (adj i).symm
  choose tip distinct last using extension
  let paths (i : Fin 3) : T.Walk root.val (tip i) :=
    Walk.cons (adj i) (Walk.cons (last i) Walk.nil)
  have simple (i : Fin 3) : (paths i).IsPath := by
    simp [paths, (last i).ne, (adj i).ne, (distinct i).symm]
  refine spider_of_three_paths tree paths simple (fun i => rfl) ?_
  simpa [paths] using firstInj

theorem spider_three_of_not_path {V : Type*} [Finite V] {T : SimpleGraph V}
    (tree : T.IsTree) (bad : ¬ PathShape (trim (trim T))) : Nonempty (spider 3 ↪g T) := by
  classical
  obtain ⟨root, ⟨neighbors⟩⟩ :=
    three_neighbors_of_not_path
      (trim_preconnected (trim_preconnected tree.connected.preconnected))
      (trim_acyclic (trim_acyclic tree.isAcyclic)) bad
  let first (i : Fin 3) : retained (trim T) := (neighbors i).val
  have adj (i : Fin 3) : (trim T).Adj root.val (first i).val := (neighbors i).prop
  have firstInj : Function.Injective (fun i => (first i).val.val) := by
    intro i j h
    exact neighbors.injective (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have extension (i : Fin 3) :
      ∃ b : retained T, b ≠ root.val ∧ (trim T).Adj (first i).val b :=
    extend_from_kept (first i).prop (adj i).symm
  choose middle midDistinct middleEdge using extension
  have lastExtension (i : Fin 3) :
      ∃ c : V, c ≠ (first i).val.val ∧ T.Adj (middle i).val c :=
    extend_from_kept (middle i).prop (middleEdge i).symm
  choose tip tipDistinct last using lastExtension
  have a (i : Fin 3) : T.Adj root.val.val (first i).val.val := adj i
  have b (i : Fin 3) : T.Adj (first i).val.val (middle i).val := middleEdge i
  let paths (i : Fin 3) : T.Walk root.val.val (tip i) :=
    Walk.cons (a i) (Walk.cons (b i) (Walk.cons (last i) Walk.nil))
  have simple (i : Fin 3) : (paths i).IsPath := by
    have noReturn : root.val.val ≠ tip i := by
      intro eq
      have back : T.Adj root.val.val (middle i).val := eq.symm ▸ (last i).symm
      exact OMA.R_mo_415193_R1.no_triangle tree (a i) (b i) back
    have midNe : root.val.val ≠ (middle i).val :=
      fun eq => midDistinct i (Subtype.ext eq.symm)
    simp [paths, (last i).ne, (b i).ne, (a i).ne, (tipDistinct i).symm, noReturn, midNe]
  refine spider_of_three_paths tree paths simple (fun i => rfl) ?_
  exact firstInj

theorem trim_path_iff {V : Type*} [Finite V] {T : SimpleGraph V} (tree : T.IsTree) :
    PathShape (trim T) ↔ ¬ Nonempty (spider 2 ↪g T) := by
  constructor
  · rintro path ⟨e⟩
    exact not_path_of_spider_one (trim_spider e) path
  · intro noSpider
    by_contra path
    exact noSpider (spider_two_of_not_path tree path)

theorem trim_twice_path_iff {V : Type*} [Finite V] {T : SimpleGraph V} (tree : T.IsTree) :
    PathShape (trim (trim T)) ↔ ¬ Nonempty (spider 3 ↪g T) := by
  constructor
  · rintro path ⟨e⟩
    exact not_path_of_spider_one (trim_spider (trim_spider e)) path
  · intro noSpider
    by_contra path
    exact noSpider (spider_three_of_not_path tree path)

theorem trim_compl {V : Type*} (G : SimpleGraph V) :
    trim Gᶜ = (deleteCodegreeOne G)ᶜ := by
  ext x y
  change (x.val ≠ y.val ∧ ¬ G.Adj x.val y.val) ↔
    (x ≠ y ∧ ¬ G.Adj x.val y.val)
  simp [Subtype.ext_iff]

theorem compl_spider_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Nonempty ((spider k)ᶜ ↪g G) ↔ Nonempty (spider k ↪g Gᶜ) := by
  simpa only [compl_compl] using
    (Embedding.complEquiv : ((spider k)ᶜ ↪g G) ≃ (((spider k)ᶜ)ᶜ ↪g Gᶜ)).nonempty_congr

theorem caterpillar : OMA.R_mo_415193_R1.H3 := by
  intro n G tree
  rw [← trim_compl, compl_spider_iff]
  exact trim_path_iff tree

theorem lobster : OMA.R_mo_415193_R1.H4 := by
  intro n G tree
  rw [← trim_compl (deleteCodegreeOne G), compl_spider_iff]
  have eqPath := congrArg (fun T : SimpleGraph (retained Gᶜ) => PathShape (trim T)) (trim_compl G)
  exact (Iff.of_eq eqPath).symm.trans (trim_twice_path_iff tree)

end TreeComplementPruning

theorem OMA.solution : type_of% @OMA.S_mo_415193.main :=
  OMA.R_mo_415193_R1.main OMA.treeComplementChordal OMA.treeComplementPaths
    TreeComplementPruning.caterpillar TreeComplementPruning.lobster
