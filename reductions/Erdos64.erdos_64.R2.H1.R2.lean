import OMAReductions.R_Erdos64_erdos_64_R2
import Mathlib

-- Reduction Erdos64.erdos_64.R2.H1.R2 of step Erdos64.erdos_64.R2.H1
-- Credit: @wcwishson

/-!
# External paths at the boundary of a vertex set

Contracting a set in a minimal forbidden-length graph forces an external
path joining distinct members of the set. The length of that path belongs
to the same forbidden family. In the triangle-free problem we use the
family consisting of 3 and all powers of two from 4 onwards.

The three remaining cases concern cubic graphs, mixed-degree graphs
with no pentagon containing exactly one high vertex, and mixed-degree
graphs with such a pentagon. All three have simultaneous edge, vertex
and set constraints. The second case requires at least 20/27 of the
vertices to be cubic. For a shortest cycle with one high vertex of
length m+1 the bound improves to 4m/(5m+2). Here high means degree
at least four.

The walk rotation, reversal and closing arguments adapt the two-vertex
identification proof by @jordanbgeach in reduction R6. The order and edge
minimizations adapt the parent reduction by @zarnab222-dev.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e28560f14f977e84c434b6094d828cda205ae6f4/reductions/Erdos64.erdos_64.R6.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e28560f14f977e84c434b6094d828cda205ae6f4/reductions/Erdos64.erdos_64.R2.lean (via LTS Wiki)

namespace OMA.R_Erdos64_erdos_64_R2_H1_R2
open SimpleGraph Finset
open scoped Classical

section Paths

variable {V : Type} (G : SimpleGraph V)

/-- Copy a walk along an injection that preserves adjacency away from the hub. -/
theorem away {W : Type} (K : SimpleGraph W) (f : W → V) (h : W)
    (lift : ∀ a b, a ≠ h → b ≠ h → K.Adj a b → G.Adj (f a) (f b))
    {a b : W} (p : K.Walk a b) (avoids : h ∉ p.support) :
    ∃ q : G.Walk (f a) (f b), q.support = p.support.map f ∧
      q.edges = p.edges.map (Sym2.map f) ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons a m b ham p ih =>
    have ha : a ≠ h := fun e => avoids (by simp [e])
    have hp : h ∉ p.support := fun e => avoids (by simp [e])
    have hm : m ≠ h := fun e => hp (e ▸ p.start_mem_support)
    obtain ⟨q, hs, he, hl⟩ := ih hp
    exact ⟨Walk.cons (lift _ _ ha hm ham) q, by simp [hs, he, hl]⟩

/-- Join a path's distinct ends to the same fresh vertex. -/
theorem close_fresh {a b z : V} (q : G.Walk a b) (path : q.IsPath) (out : z ∉ q.support)
    (za : G.Adj z a) (bz : G.Adj b z) (ne : a ≠ b) :
    (Walk.cons za (q.concat bz)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨path.concat out bz, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append]
  intro m
  rcases List.mem_append.mp m with e | e
  · exact out (q.fst_mem_support_of_mem_edges e)
  · rw [List.mem_singleton] at e
    rcases Sym2.eq_iff.mp e with ⟨h, _⟩ | ⟨_, h⟩
    · exact out (h ▸ q.end_mem_support)
    · exact ne h

/-- A cycle avoiding the hub lifts unchanged. A cycle at the hub either
lifts unchanged or gives a path with both endpoints in the contracted set
and no other vertices there. The order of the path is its length plus one. -/
theorem through_hub {W : Type} (K : SimpleGraph W) (f : W → V) (inj : Function.Injective f)
    (h : W) (S : Set V) (out : ∀ w, w ≠ h → f w ∉ S)
    (lift : ∀ a b, a ≠ h → b ≠ h → K.Adj a b → G.Adj (f a) (f b))
    (port : ∀ w, K.Adj h w → ∃ z ∈ S, G.Adj z (f w))
    {v : W} (c : K.Walk v v) (cycle : c.IsCycle) :
    (∃ (u : V) (d : G.Walk u u), d.IsCycle ∧ d.length = c.length) ∨
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (∃ u ∉ S, G.Adj a u) ∧ (∃ w ∉ S, G.Adj b w) ∧ ∃ p : G.Walk a b, p.IsPath ∧
      p.length = c.length ∧ ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b) := by
  by_cases mem : h ∈ c.support
  · have cr := cycle.rotate mem
    have len := c.length_rotate h mem
    generalize c.rotate h mem = r at cr len
    cases r with
    | nil => exact absurd cr (by simp)
    | @cons _ a _ ea p =>
      rw [Walk.cons_isCycle_iff] at cr
      obtain ⟨path, edge⟩ := cr
      have rp := path.reverse
      have re := p.edges_reverse
      have rl := p.length_reverse
      generalize p.reverse = t at rp re rl
      cases t with
      | nil => exact absurd ea K.irrefl
      | @cons _ b _ eb q =>
        rw [Walk.cons_isPath_iff] at rp
        obtain ⟨hq, avoid⟩ := rp
        have ba : b ≠ a := by
          rintro rfl
          apply edge
          have e : s(h, b) ∈ (Walk.cons eb q).edges := by simp
          rw [re] at e
          exact List.mem_reverse.mp e
        obtain ⟨Q, hs, _, hl⟩ := away G K f h lift q avoid
        have simple : Q.IsPath := by
          rw [Walk.isPath_def, hs]
          exact List.Nodup.map inj (q.isPath_def.mp hq)
        have clean (z : V) (hz : z ∈ S) : z ∉ Q.support := by
          rw [hs]
          intro e
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp e
          exact out w (fun eq => avoid (eq ▸ hw)) hz
        obtain ⟨x, sx, ex⟩ := port b eb
        obtain ⟨y, sy, ey⟩ := port a ea
        simp only [Walk.length_cons] at len rl
        by_cases xy : x = y
        · subst y
          exact Or.inl ⟨x, _, close_fresh G Q simple (clean x sx) ex ey.symm (inj.ne ba),
            by simp only [Walk.length_cons, Walk.length_concat]; omega⟩
        · right
          refine ⟨x, sx, y, sy, xy, ⟨f b, out b eb.ne.symm, ex⟩, ⟨f a, out a ea.ne.symm, ey⟩,
            Walk.cons ex (Q.concat ey.symm), ?_, ?_, ?_⟩
          · rw [Walk.cons_isPath_iff]
            refine ⟨simple.concat (clean y sy) ey.symm, ?_⟩
            simp [Walk.support_concat, clean x sx, xy]
          · simp only [Walk.length_cons, Walk.length_concat]
            omega
          · intro z hz sz
            simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false] at hz
            exact hz.imp_right (fun e => e.resolve_left (clean z sz))
  · left
    obtain ⟨q, hs, he, hl⟩ := away G K f h lift c mem
    have large := cycle.three_le_length
    refine ⟨f v, q, ?_, hl⟩
    rw [Walk.isCycle_def] at cycle ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, he]
      exact List.Nodup.map (Sym2.map.injective inj) ((Walk.isTrail_def _).mp cycle.1)
    · intro empty
      rw [empty] at hl
      simp at hl
      omega
    · rw [hs, ← List.map_tail]
      exact List.Nodup.map inj cycle.2.2

end Paths

section Contract

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Contract a set S to a hub. The first boundary condition gives the hub
three neighbors. The second preserves all degrees outside the hub. -/
theorem contract_set (F : ℕ → Prop) (minimum : 3 ≤ G.minDegree)
    (miss : ∀ (v : V) (q : G.Walk v v), q.IsCycle → ¬ F q.length)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧ F d.length)
    (S : Set V) (big : ∃ c ∈ S, ∃ d ∈ S, d ≠ c)
    (ports : 3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card)
    (unique : ∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj a u → G.Adj b u → a = b) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (∃ u ∉ S, G.Adj a u) ∧ (∃ w ∉ S, G.Adj b w) ∧ ∃ p : G.Walk a b, p.IsPath ∧ F p.length ∧
      ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b := by
  obtain ⟨c, hc, d, hd, dc⟩ := big
  let W := {x : V // x = c ∨ x ∉ S}
  let h : W := ⟨c, Or.inl rfl⟩
  have ne : Nonempty W := ⟨h⟩
  let f : V → W := fun x => if e : x ∈ S then h else ⟨x, Or.inr e⟩
  have hit (x : V) (hx : x ∈ S) : f x = h := by simp [f, hx]
  have val (x : V) (hx : x ∉ S) : (f x).val = x := by simp [f, hx]
  have out (w : W) (hw : w ≠ h) : w.val ∉ S :=
    w.property.resolve_left (fun e => hw (Subtype.ext e))
  have fresh (x : V) (hx : x ∉ S) : f x ≠ h := by
    intro e
    have eq : x = c := (val x hx).symm.trans (congrArg Subtype.val e)
    exact hx (eq ▸ hc)
  have mono (x : V) (hx : x ∉ S) (y : V) (hy : y ∉ S) (e : f x = f y) : x = y :=
    (val x hx).symm.trans ((congrArg Subtype.val e).trans (val y hy))
  let K : SimpleGraph W := SimpleGraph.fromRel fun u w =>
    (u ≠ h ∧ w ≠ h ∧ G.Adj u.val w.val) ∨ (u = h ∧ ∃ z ∈ S, G.Adj z w.val)
  let : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  have lift (u w : W) (hu : u ≠ h) (hw : w ≠ h) (e : K.Adj u w) :
      G.Adj u.val w.val := by
    rcases e.2 with (e | e) | (e | e)
    · exact e.2.2
    · exact absurd e.1 hu
    · exact e.2.2.symm
    · exact absurd e.1 hw
  have port (w : W) (e : K.Adj h w) : ∃ z ∈ S, G.Adj z w.val := by
    have hw := e.ne.symm
    rcases e.2 with (a | a) | (a | a)
    · exact absurd rfl a.1
    · exact a.2
    · exact absurd rfl a.2.1
    · exact absurd a.1 hw
  have low : 3 ≤ K.minDegree := by
    apply K.le_minDegree_of_forall_le_degree
    intro w
    rw [← K.card_neighborFinset_eq_degree]
    by_cases wh : w = h
    · subst w
      refine ports.trans (card_le_card_of_injOn f ?_ ?_)
      · intro x hx
        obtain ⟨xs, z, zs, zx⟩ := (mem_filter.mp hx).2
        exact (K.mem_neighborFinset _ _).mpr ⟨(fresh x xs).symm, Or.inl (Or.inr
          ⟨rfl, z, zs, by rw [val x xs]; exact zx⟩)⟩
      · intro x hx y hy e
        exact mono x (mem_filter.mp hx).2.1 y (mem_filter.mp hy).2.1 e
    · have lower := minimum.trans (G.minDegree_le_degree w.val)
      rw [← G.card_neighborFinset_eq_degree] at lower
      refine lower.trans (card_le_card_of_injOn f ?_ ?_)
      · intro x hx
        have wx := (G.mem_neighborFinset _ _).mp hx
        apply (K.mem_neighborFinset _ _).mpr
        by_cases xs : x ∈ S
        · rw [hit x xs]
          exact ⟨wh, Or.inr (Or.inr ⟨rfl, x, xs, wx.symm⟩)⟩
        · have wfx : w ≠ f x := fun e =>
            wx.ne ((congrArg Subtype.val e).trans (val x xs))
          exact ⟨wfx, Or.inl (Or.inl ⟨wh, fresh x xs, by rw [val x xs]; exact wx⟩)⟩
      · intro x hx y hy e
        have wx := (G.mem_neighborFinset _ _).mp hx
        have wy := (G.mem_neighborFinset _ _).mp hy
        by_cases xs : x ∈ S
        · by_cases ys : y ∈ S
          · exact unique w.val (out w wh) x xs y ys wx.symm wy.symm
          · exact absurd (e.symm.trans (hit x xs)) (fresh y ys)
        · by_cases ys : y ∈ S
          · exact absurd (e.trans (hit y ys)) (fresh x xs)
          · exact mono x xs y ys e
  have small : Fintype.card W < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (b := d) (by
        rintro ⟨x, hx⟩
        exact out x (fun e => dc (hx.symm.trans (congrArg Subtype.val e))) (hx ▸ hd))
  obtain ⟨w, p, cyc, len⟩ := smaller W K small low
  rcases through_hub G K Subtype.val Subtype.val_injective h S out lift port p cyc with
    ⟨z, q, simple, eq⟩ | ⟨x, sx, y, sy, ne, ax, ay, q, simple, eq, interior⟩
  · exact (miss z q simple (eq ▸ len)).elim
  · exact ⟨x, sx, y, sy, ne, ax, ay, q, simple, eq ▸ len, interior⟩


/-- With no 4-cycle, no two neighbors of v can have a common neighbor
other than v. This also bounds the internal degree of its neighborhood. -/
theorem star_ports (minimum : 3 ≤ G.minDegree)
    (sq : ∀ a b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) (v : V) :
    let S := {x | x = v ∨ G.Adj v x}
    (∃ c ∈ S, ∃ d ∈ S, d ≠ c) ∧
    3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card ∧
    ∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj a u → G.Adj b u → a = b := by
  let S := {x | x = v ∨ G.Adj v x}
  have low (x : V) : 3 ≤ G.degree x := minimum.trans (G.minDegree_le_degree x)
  have unique (u : V) (hu : u ∉ S) (a : V) (ha : a ∈ S)
      (b : V) (hb : b ∈ S) (au : G.Adj a u) (bu : G.Adj b u) : a = b := by
    have va := ha.resolve_left (fun e => hu (Or.inr (e ▸ au)))
    have vb := hb.resolve_left (fun e => hu (Or.inr (e ▸ bu)))
    by_contra ne
    exact hu (Or.inl (sq a b ne u v au bu va.symm vb.symm))
  have exit (a : V) (ha : a ∈ G.neighborFinset v) : ∃ u, u ∉ S ∧ G.Adj a u := by
    have va := (G.mem_neighborFinset _ _).mp ha
    by_contra! h
    have atMost : ((G.neighborFinset a).erase v).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨xv, ax⟩ := mem_erase.mp hx
      obtain ⟨yv, ay⟩ := mem_erase.mp hy
      have ax' := (G.mem_neighborFinset _ _).mp ax
      have ay' := (G.mem_neighborFinset _ _).mp ay
      have vx : G.Adj v x := by
        by_contra nx
        exact h x (fun e => nx (e.resolve_left xv)) ax'
      have vy : G.Adj v y := by
        by_contra ny
        exact h y (fun e => ny (e.resolve_left yv)) ay'
      exact sq v a va.ne x y vx ax' vy ay'
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr va.symm),
      card_neighborFinset_eq_degree] at atMost
    have := low a
    omega
  obtain ⟨d, vd⟩ := (G.degree_pos_iff_exists_adj v).mp (by have := low v; omega)
  refine ⟨⟨v, Or.inl rfl, d, Or.inr vd, vd.ne.symm⟩, ?_, unique⟩
  choose! f hf using exit
  have hv := low v
  rw [← G.card_neighborFinset_eq_degree] at hv
  refine hv.trans (card_le_card_of_injOn f ?_ ?_)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (hf a ha).1, a,
      Or.inr ((G.mem_neighborFinset _ _).mp ha), (hf a ha).2⟩
  · intro a ha b hb e
    exact unique (f a) (hf a ha).1 a (Or.inr ((G.mem_neighborFinset _ _).mp ha))
      b (Or.inr ((G.mem_neighborFinset _ _).mp hb)) (hf a ha).2 (e ▸ (hf b hb).2)


/-- A minimal graph avoiding a family of lengths has a cycle through each
vertex v whose length is two more than a member of that family. Moreover
the two neighbors of v along the cycle are its only neighbors there. -/
theorem star_cover (F : ℕ → Prop) (minimum : 3 ≤ G.minDegree)
    (miss : ∀ (v : V) (q : G.Walk v v), q.IsCycle → ¬ F q.length)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧ F d.length)
    (sq : ∀ a b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) (v : V) :
    ∃ (c : G.Walk v v) (m : ℕ), c.IsCycle ∧ F m ∧ c.length = m + 2 ∧
      ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, G.Adj v x → x = a ∨ x = b := by
  let S := {x | x = v ∨ G.Adj v x}
  obtain ⟨big, ports, unique⟩ := star_ports G minimum sq v
  obtain ⟨a, ha, b, hb, ab, ⟨u, hu, au⟩, ⟨w, hw, bw⟩, p, hp, len, interior⟩ :=
    contract_set G F minimum miss smaller S big (by convert! ports using 1; congr 1; ext u; simp [S]) unique
  have va := ha.resolve_left (fun e => hu (Or.inr (e ▸ au)))
  have vb := hb.resolve_left (fun e => hw (Or.inr (e ▸ bw)))
  have fresh : v ∉ p.support := by
    intro mem
    exact (interior v mem (Or.inl rfl)).elim va.ne vb.ne
  refine ⟨_, p.length, close_fresh G p hp fresh va vb.symm ab, len, ?_,
    a, b, ab, va, vb, ?_, ?_, ?_⟩
  · simp [Walk.length_concat]
  · simp [Walk.support_concat, p.start_mem_support]
  · simp [Walk.support_concat]
  · intro x hx vx
    simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    rcases hx with e | m | e
    · exact (vx.ne e.symm).elim
    · exact interior x m (Or.inr vx)
    · exact (vx.ne e.symm).elim


/-- Two distinct vertices with no common neighbor are linked by a simple
path of a forbidden length, whether or not they are adjacent. -/
theorem pair_path (F : ℕ → Prop) (minimum : 3 ≤ G.minDegree)
    (miss : ∀ (v : V) (q : G.Walk v v), q.IsCycle → ¬ F q.length)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧ F d.length)
    (x y : V) (xy : x ≠ y) (sep : ∀ z, G.Adj x z → ¬ G.Adj y z) :
    ∃ p : G.Walk x y, p.IsPath ∧ F p.length := by
  let S : Set V := {x, y}
  have unique (u : V) (_ : u ∉ S) (a : V) (ha : a ∈ S)
      (b : V) (hb : b ∈ S) (au : G.Adj a u) (bu : G.Adj b u) : a = b := by
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · rfl
      · change b = y at hb
        exact (sep u au (hb ▸ bu)).elim
    · change a = y at ha
      rcases hb with rfl | hb
      · exact (sep u bu (ha ▸ au)).elim
      · exact ha.trans (Eq.symm hb)
  let A := (G.neighborFinset x).erase y
  let B := (G.neighborFinset y).erase x
  have hA : 2 ≤ A.card := by
    have e := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := y)
    rw [card_neighborFinset_eq_degree] at e
    have d := minimum.trans (G.minDegree_le_degree x)
    dsimp [A]
    omega
  have hB : 2 ≤ B.card := by
    have e := Finset.pred_card_le_card_erase (s := G.neighborFinset y) (a := x)
    rw [card_neighborFinset_eq_degree] at e
    have d := minimum.trans (G.minDegree_le_degree y)
    dsimp [B]
    omega
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz h
    exact sep z ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have ports : 3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card := by
    have bound : 3 ≤ (A ∪ B).card := by rw [card_union_of_disjoint dis]; omega
    refine bound.trans (card_le_card ?_)
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨zy, a⟩ := mem_erase.mp h
      have xz := (G.mem_neighborFinset _ _).mp a
      exact mem_filter.mpr ⟨mem_univ _,
        by simp [S, xz.ne.symm, zy], x, Or.inl rfl, xz⟩
    · obtain ⟨zx, a⟩ := mem_erase.mp h
      have yz := (G.mem_neighborFinset _ _).mp a
      exact mem_filter.mpr ⟨mem_univ _,
        by simp [S, yz.ne.symm, zx], y, Or.inr rfl, yz⟩
  obtain ⟨a, ha, b, hb, ne, _, _, p, simple, len, _⟩ :=
    contract_set G F minimum miss smaller S ⟨x, Or.inl rfl, y, Or.inr rfl, xy.symm⟩
      (by convert! ports using 1; congr 1; ext u; simp [S]) unique
  change a = x ∨ a = y at ha
  change b = x ∨ b = y at hb
  rcases ha with rfl | rfl <;> rcases hb with hb | hb
  · exact (ne hb.symm).elim
  · subst b
    exact ⟨p, simple, len⟩
  · subst b
    exact ⟨p.reverse, simple.reverse, by simpa using len⟩
  · exact (ne hb.symm).elim

/-- The triangle alternative for a contracted edge would lift to a square.
Thus in a triangle-free minimal counterexample every edge is on a cycle
whose length is one more than a power of two. -/
theorem edge_cover (minimum : 3 ≤ G.minDegree)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (miss : ∀ (v : V) (q : G.Walk v v), q.IsCycle →
      ¬ (q.length = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ q.length = 2 ^ k))
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧
        (d.length = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ d.length = 2 ^ k))
    (x y : V) (xy : G.Adj x y) :
    ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧
      s(x,y) ∈ c.edges := by
  obtain ⟨p, simple, len⟩ := pair_path G
    (fun m => m = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ m = 2 ^ k) minimum miss smaller
    y x xy.ne.symm (fun z yz xz => tri x y z xy yz xz.symm)
  have lower : 3 ≤ p.length := by
    rcases len with h | ⟨k, hk, h⟩
    · omega
    · have hh : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
  have cycle : (Walk.cons xy p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨simple, fun h => ?_⟩
    have len1 := simple.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ h)
    omega
  rcases len with h | ⟨k, hk, h⟩
  · exact (miss x _ cycle (Or.inr ⟨2, le_rfl, by simp [h]⟩)).elim
  · exact ⟨k, _, hk, cycle, by simp [h], by simp⟩

end Contract


section Density

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each component of the cubic subgraph supplies its own cycle containing
exactly one high vertex. The whole rest of the cycle lies in that component. -/
theorem one_high_cycle [DecidableEq V] (mixed : ∃ v, 4 ≤ G.degree v)
    (cut : ∀ C : Finset V, C.Nonempty → (∃ v, v ∉ C) →
      (∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card)
    (K : (G.induce {v | G.degree v = 3}).ConnectedComponent) :
    ∃ (v : V) (p : G.Walk v v), 4 ≤ G.degree v ∧ p.IsCycle ∧
      p.length ≤ K.supp.ncard + 1 ∧
      ∀ x ∈ p.support, x ≠ v → ∃ h : G.degree x = 3, (⟨x, h⟩ : {u : V // G.degree u = 3}) ∈ K.supp := by
  classical
  let L : Set V := {v | G.degree v = 3}
  let C : Finset V := K.supp.toFinset.map (.subtype (· ∈ L))
  have mem (x : V) : x ∈ C ↔ ∃ h : x ∈ L, (⟨x,h⟩ : L) ∈ K.supp := by
    simp [C,Finset.mem_map]
  have cc : C.Nonempty := by
    obtain ⟨x,hx⟩ := K.nonempty_supp
    exact ⟨x.val,(mem _).mpr ⟨x.property,hx⟩⟩
  have closed : ∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C := by
    intro x y hx ha hy
    obtain ⟨hxl,hxk⟩ := (mem _).mp hx
    have localEdge : (G.induce L).Adj (⟨x,hxl⟩ : L) ⟨y,hy⟩ := ha
    exact (mem _).mpr ⟨hy, (K.mem_supp_congr_adj localEdge).mp hxk⟩
  have outside : ∃ x, x ∉ C := by
    obtain ⟨x, high⟩ := mixed
    refine ⟨x, fun hx => ?_⟩
    obtain ⟨xl, _⟩ := (mem x).mp hx
    change G.degree x = 3 at xl
    omega
  obtain ⟨v, hv, high, many⟩ := cut C cc outside closed
  have two : 1 < (G.neighborFinset v ∩ C).card := by omega
  obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.mp two
  obtain ⟨va, ac⟩ := mem_inter.mp ha
  obtain ⟨vb, bc⟩ := mem_inter.mp hb
  obtain ⟨al, ak⟩ := (mem a).mp ac
  obtain ⟨bl, bk⟩ := (mem b).mp bc
  let A : K := ⟨⟨a, al⟩, ak⟩
  let B : K := ⟨⟨b, bl⟩, bk⟩
  obtain ⟨q, path⟩ := (K.connected_toSimpleGraph.preconnected A B).exists_isPath
  let f : K.toSimpleGraph →g G := ⟨fun x => x.val.val, fun h => h⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  have inner (x : V) (hx : x ∈ (q.map f).support) : x ∈ C := by
    rw [Walk.support_map] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact (mem _).mpr ⟨w.val.property, w.property⟩
  have no : v ∉ (q.map f).support := fun hv' => hv (inner v hv')
  refine ⟨v, _, high, close_fresh G (q.map f) (path.map inj) no
    ((G.mem_neighborFinset _ _).mp va) ((G.mem_neighborFinset _ _).mp vb).symm ab, ?_, ?_⟩
  · have len := path.length_lt
    have eq : Fintype.card K = K.supp.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
    simp only [Walk.length_cons, Walk.length_concat, Walk.length_map]
    omega
  · intro x hx ne
    simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, ne, false_or] at hx
    exact (mem _).mp (inner _ hx)


end Density

/-- A connected graph on t vertices has at least t-1 edges. Sum this
with the lower bound m on component size before counting external edges. -/
private theorem internal_density {W : Type*} [Fintype W] (Q : SimpleGraph W)
    [DecidableRel Q.Adj] (m : ℕ) (size : ∀ C : Q.ConnectedComponent, m ≤ C.supp.ncard) :
    2*m*Fintype.card W ≤ m * (∑ x, Q.degree x) + 2 * Fintype.card W := by
  classical
  have byComponent (f : W → ℕ) :
      (∑ C : Q.ConnectedComponent, ∑ x : C, f x) = ∑ x : W, f x := by
    rw [← Fintype.sum_sigma' (fun (C : Q.ConnectedComponent) (x : C) => f x)]
    let e : (Σ C : Q.ConnectedComponent, C) ≃ W := Equiv.sigmaFiberEquiv Q.connectedComponentMk
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have localBound (C : Q.ConnectedComponent) :
      2*m*Fintype.card C ≤ m * (∑ x : C, Q.degree x) + 2 * Fintype.card C := by
    have hcard : m ≤ Fintype.card C := by
      rw [← Nat.card_eq_fintype_card]
      exact size C
    have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← C.toSimpleGraph.edgeFinset_card] at hconn
    have hdeg := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have preserve (x : C) : C.toSimpleGraph.degree x = Q.degree x := by
      convert! Q.degree_induce_of_neighborSet_subset (v := (⟨x, x.property⟩ : C.supp))
        (fun y hy => C.mem_supp_of_adj_mem_supp x.property hy) using 1
      congr 1
      exact Subsingleton.elim _ _
    simp only [preserve] at hdeg
    nlinarith [Nat.mul_le_mul_left m hconn]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun C _ => localBound C
  have cards : (∑ C : Q.ConnectedComponent, Fintype.card C) = Fintype.card W := by
    simpa using byComponent (fun _ => 1)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, cards, byComponent (fun x => Q.degree x)] using hs


/-- If all cubic components have order at least m, bound both the total
degree of the high vertices and the number of cubic vertices. -/
theorem component_density {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (m : ℕ) (size : ∀ C : (G.induce {x : V | G.degree x = 3}).ConnectedComponent,
      m ≤ C.supp.ncard) :
    m * (∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), G.degree x) ≤
      (m+2) * (univ.filter (fun x => G.degree x = 3)).card ∧
    4*m*Fintype.card V ≤ (5*m+2) * (univ.filter (fun x => G.degree x = 3)).card := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let _ : Fintype (↑L : Set V) := inferInstanceAs (Fintype ↥L)
  let H := univ.filter fun x => G.degree x ≠ 3
  let Q := G.induce (L : Set V)
  let inside (x : V) := (G.neighborFinset x).filter (· ∈ L)
  let cross (x : V) := (G.neighborFinset x).filter (· ∈ H)
  have hL : (L : Set V) = {x : V | G.degree x = 3} := by ext x; simp [L]
  have hsize : ∀ C : Q.ConnectedComponent, m ≤ C.supp.ncard := by
    dsimp only [Q]
    rw [hL]
    exact size
  have hdeg (v : L) : Q.degree v = (inside v).card := by
    have he := congrArg Finset.card (G.map_neighborFinset_induce (s := (L : Set V)) v)
    simp [Q, inside, Finset.filter_mem_eq_inter] at he ⊢
    convert! he using 1
    congr 1
    exact Subsingleton.elim _ _
  have internal : 2*m*L.card ≤ m * (∑ v ∈ L, (inside v).card) + 2 * L.card := by
    have he := internal_density Q m hsize
    change 2*m*Fintype.card ↥L ≤ m * (∑ v : L, Q.degree v) + 2 * Fintype.card ↥L at he
    simpa only [Fintype.card_coe, hdeg, L.sum_coe_sort (fun v => (inside v).card)] using he
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, (cross y).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hn : G.degree x ≠ 3 := (mem_filter.mp hx).2
        have same : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hn,h⟩⟩
        rw [Finset.sum_boole, same, G.card_neighborFinset_eq_degree]
        rfl
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        have same : H.filter (fun x => G.Adj x y) = cross y := by
          ext x
          simp [cross,G.adj_comm,and_comm]
        rw [Finset.sum_boole, same]
        rfl
  have lower : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _x ∈ H, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (by
        intro x hx
        have := hmin.trans (G.minDegree_le_degree x)
        have hh := (mem_filter.mp hx).2
        omega)
  have total : (∑ y ∈ L, (inside y).card) + (∑ y ∈ L, (cross y).card) = 3*L.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _y ∈ L, 3 := by
        refine sum_congr rfl fun y hy => ?_
        have hd : G.degree y = 3 := (mem_filter.mp hy).2
        simpa only [L, H, inside, cross, mem_filter, mem_univ, true_and,
          G.card_neighborFinset_eq_degree, hd] using
          (G.neighborFinset y).card_filter_add_card_filter_not (fun z => G.degree z = 3)
      _ = _ := by simp [mul_comm]
  have parts := (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  change L.card + H.card = (univ : Finset V).card at parts
  rw [card_univ] at parts
  have weighted : m * (∑ x ∈ H, G.degree x) ≤ (m+2) * L.card := by
    rw [sums]
    nlinarith [congrArg (m * ·) total]
  refine ⟨weighted, ?_⟩
  change 4*m*Fintype.card V ≤ (5*m+2) * L.card
  nlinarith [Nat.mul_le_mul_left m lower, congrArg (m * ·) parts]

/-- If each cycle with exactly one high vertex has length at least m+1,
then the number L of cubic vertices satisfies 4mn ≤ (5m+2)L. The
simultaneous bound on the high degree sum can be stronger. -/
theorem density_if_long {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (cut : ∀ C : Finset V, C.Nonempty → (∃ v, v ∉ C) →
      (∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card)
    (m : ℕ) (long : ∀ (v : V) (c : G.Walk v v), 4 ≤ G.degree v → c.IsCycle →
      (∀ x ∈ c.support, x ≠ v → G.degree x = 3) → m+1 ≤ c.length) :
    m * (∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), G.degree x) ≤
      (m+2) * (univ.filter (fun x => G.degree x = 3)).card ∧
    4*m*Fintype.card V ≤ (5*m+2) * (univ.filter (fun x => G.degree x = 3)).card := by
  by_cases mixed : ∃ v, 4 ≤ G.degree v
  · apply component_density G minimum edge m
    intro K
    obtain ⟨v, c, high, cyc, bound, interior⟩ := one_high_cycle G mixed cut K
    have extra := long v c high cyc (fun x hx xv => (interior x hx xv).choose)
    omega
  · push Not at mixed
    have cubic (x : V) : G.degree x = 3 := by
      have := minimum.trans (G.minDegree_le_degree x)
      have := mixed x
      omega
    simp only [cubic, ne_eq, not_true_eq_false, filter_false, sum_empty, mul_zero,
      zero_le, true_and, filter_true, card_univ]
    exact Nat.mul_le_mul_right _ (by omega)



section Minimal

private theorem same_minimum {W : Type*} (J : SimpleGraph W) (f g : Fintype W)
    (d e : DecidableRel J.Adj) :
    @SimpleGraph.minDegree W J f d = @SimpleGraph.minDegree W J g e := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

private theorem classical_minimum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (h : 3 ≤ G.minDegree) :
    (letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _; 3 ≤ G.minDegree) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  cases hd
  exact h

private theorem numbered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (F : ℕ → Prop) (bad : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ¬ F c.length) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), 3 ≤ H.minDegree ∧
      ∀ (v : Fin (Fintype.card V)) (c : H.Walk v v), c.IsCycle → ¬ F c.length := by
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨H,?_,?_⟩
  · exact classical_minimum H (minimum.trans iso.minDegree_eq.ge)
  · intro v c hc hl
    exact bad (iso v) (c.map iso.toHom) (hc.map iso.injective) (by simpa using hl)

private theorem delete_high_edge {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (minimum : 3 ≤ G.minDegree) (adj : G.Adj a b)
    (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a,b)}).minDegree := by
  let H := G.deleteEdges {s(a,b)}
  have : Nonempty (Fin n) := ⟨a⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have changeRow : H.neighborFinset v =
      if v = a then (G.neighborFinset v).erase b else
      if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
    ext z
    split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,mem_erase] <;> grind
  change 3 ≤ (H.neighborFinset v).card
  rw [changeRow]
  split_ifs with va vb
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr adj),card_neighborFinset_eq_degree]
    omega
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr adj.symm),card_neighborFinset_eq_degree]
    omega
  · exact minimum.trans (G.minDegree_le_degree v)


/-- Minimize vertices, then edges, retaining the full induction hypothesis
for an arbitrary family of forbidden cycle lengths. -/
theorem minimal_avoider {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree) (F : ℕ → Prop)
    (bad : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ¬ F c.length) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.minDegree ∧
      (∀ (v : Fin n) (c : H.Walk v v), c.IsCycle → ¬ F c.length) ∧
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        Fintype.card W < Fintype.card (Fin n) → 3 ≤ K.minDegree →
        ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧ F d.length) ∧
      (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (H.induce S).minDegree < 3) ∧
      (∀ ⦃a b⦄, H.Adj a b → H.degree a = 3 ∨ H.degree b = 3) ∧
      (∀ a, ∃ b, H.Adj a b ∧ H.degree b = 3) := by
  let P {n : ℕ} (H : SimpleGraph (Fin n)) := 3 ≤ H.minDegree ∧
    ∀ (v : Fin n) (c : H.Walk v v), c.IsCycle → ¬ F c.length
  have someOrder : ∃ n, ∃ H : SimpleGraph (Fin n), P H :=
    ⟨Fintype.card V,numbered G minimum F bad⟩
  let n := Nat.find someOrder
  obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph (Fin n), P J := Nat.find_spec someOrder
  have someSize : ∃ m, ∃ H : SimpleGraph (Fin n), P H ∧ H.edgeFinset.card = m :=
    ⟨_,J,hJ,rfl⟩
  obtain ⟨H,⟨hmin,noCycle⟩,edgeCount⟩ := Nat.find_spec someSize
  have smaller (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (less : Fintype.card W < Fintype.card (Fin n)) (minK : 3 ≤ K.minDegree) :
      ∃ (w : W) (d : K.Walk w w), d.IsCycle ∧ F d.length := by
    by_contra! fail
    rw [Fintype.card_fin] at less
    exact Nat.find_min someOrder less (numbered K minK F fail)
  have proper (S : Set (Fin n)) (_ : S.Nonempty) (hne : S ≠ Set.univ) :
      (H.induce S).minDegree < 3 := by
    by_contra! h
    obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    have less : Fintype.card S < n := by
      simpa using Fintype.card_lt_of_injective_of_notMem (fun y : S => y.val) Subtype.val_injective
        (b := v) (fun ⟨y,eq⟩ => hv (eq ▸ y.property))
    obtain ⟨u, c, hc, len⟩ := smaller S (H.induce S) (by simpa using less) h
    let lift : H.induce S →g H := ⟨Subtype.val,fun hh => hh⟩
    exact noCycle u.val (c.map lift) (hc.map Subtype.val_injective) (by simpa using len)
  refine ⟨n,H,hmin,noCycle,smaller,proper,?_,?_⟩
  · intro a b adj
    by_contra! h
    have ha := hmin.trans (H.minDegree_le_degree a)
    have hb := hmin.trans (H.minDegree_le_degree b)
    let K := H.deleteEdges {s(a,b)}
    have small : K.edgeFinset.card < Nat.find someSize := by
      have erased : K.edgeFinset = H.edgeFinset.erase s(a,b) := by
        ext e
        simp [K,edgeSet_deleteEdges,and_comm]
      rw [erased,← edgeCount]
      exact card_erase_lt_of_mem (H.mem_edgeFinset.mpr adj)
    have ma : 4 ≤ H.degree a := by omega
    have mb : 4 ≤ H.degree b := by omega
    have minK := classical_minimum K (delete_high_edge H hmin adj ma mb)
    apply Nat.find_min someSize small
    refine ⟨K,⟨minK,?_⟩,?_⟩
    · intro v c hc len
      have leH : K ≤ H := H.deleteEdges_le _
      exact noCycle v (c.mapLe leH) (hc.mapLe leH) (by simpa using len)
    · apply congrArg Finset.card
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
  · intro a
    let S : Set (Fin n) := {v | v ≠ a}
    have lower := hmin.trans (H.minDegree_le_degree a)
    obtain ⟨b,hb⟩ := (H.degree_pos_iff_exists_adj a).mp (by omega)
    have sn : S.Nonempty := ⟨b,hb.ne.symm⟩
    have : Nonempty S := sn.to_subtype
    have small := proper S sn (by
      intro heq
      have ha : a ∈ S := heq ▸ Set.mem_univ a
      exact ha rfl)
    obtain ⟨v,hv⟩ := (H.induce S).exists_minimal_degree_vertex
    have smallDegree : (H.induce S).degree v < 3 :=
      lt_of_eq_of_lt (hv.symm.trans (same_minimum _ _ _ _ _)) small
    have changed : ((H.induce S).neighborFinset v).map (.subtype (· ∈ S)) =
        (H.neighborFinset v.val).erase a := by
      rw [SimpleGraph.map_neighborFinset_induce]
      ext z
      simp [S,and_comm]
    have count := congrArg Finset.card changed
    rw [card_map,card_neighborFinset_eq_degree] at count
    have general := hmin.trans (H.minDegree_le_degree v.val)
    by_cases ha : a ∈ H.neighborFinset v.val
    · rw [card_erase_of_mem ha,card_neighborFinset_eq_degree] at count
      exact ⟨v.val,((H.mem_neighborFinset v.val a).mp ha).symm,by omega⟩
    · rw [erase_eq_of_notMem ha,card_neighborFinset_eq_degree] at count
      omega


end Minimal

section Consequences

/-- A closed walk of length three contradicts triangle freeness. -/
theorem no_three {V : Type} (G : SimpleGraph V)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) (v : V) (p : G.Walk v v) :
    p.length ≠ 3 := by
  intro len
  have a := p.adj_getVert_succ (i := 0) (by omega)
  have b := p.adj_getVert_succ (i := 1) (by omega)
  have c := p.adj_getVert_succ (i := 2) (by omega)
  have e : p.getVert 3 = v := len ▸ p.getVert_length
  exact tri v (p.getVert 1) (p.getVert 2) (by simpa using a) b (by simpa [e] using c)

/-- A triangle is a simple cycle of length three. -/
theorem tri_free {V : Type} (G : SimpleGraph V)
    (miss : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≠ 3)
    (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let p := Walk.cons ab (Walk.cons bc (Walk.cons ca Walk.nil))
  apply miss a p _ rfl
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · simp [p, Walk.isPath_def, ab.ne.symm, bc.ne, ca.ne]
  · exact le_rfl

/-- The no-square condition in a form convenient for contraction. -/
theorem one_neighbor {V : Type} (G : SimpleGraph V)
    (miss : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≠ 4)
    (a b : V) (ab : a ≠ b) (x y : V) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  by_contra xy
  let p := Walk.cons ax (Walk.cons bx.symm (Walk.cons by' (Walk.cons ay.symm Walk.nil)))
  apply miss a p _ rfl
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · simp [p, Walk.isPath_def, xy, ab.symm, ax.ne.symm, bx.ne.symm, by'.ne, ay.ne.symm]
  · exact Nat.le_succ 3

/-- The star result for the unrestricted problem, with the induction
assumption stated only for graphs of smaller order. -/
theorem cover_minimal {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (miss : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ (k : ℕ) (v : W) (c : K.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) (v : V) :
    ∃ (k : ℕ) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k + 2 ∧
      ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, G.Adj v x → x = a ∨ x = b := by
  have sq := one_neighbor G (fun w p cycle e => miss ⟨2, w, p, le_rfl, cycle, e⟩)
  have short (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (lt : Fintype.card W < Fintype.card V) (low : 3 ≤ K.minDegree) :
      ∃ (w : W) (c : K.Walk w w), c.IsCycle ∧ ∃ k : ℕ, 2 ≤ k ∧ c.length = 2^k := by
    obtain ⟨k, w, c, hk, cyc, len⟩ := smaller W K lt low
    exact ⟨w, c, cyc, k, hk, len⟩
  obtain ⟨c, m, cyc, ⟨k, hk, eq⟩, len, clean⟩ :=
    star_cover G (fun m => ∃ k : ℕ, 2 ≤ k ∧ m = 2^k) minimum
      (fun w p pc ⟨k, hk, e⟩ => miss ⟨k, w, p, hk, pc, e⟩) short sq v
  exact ⟨k, c, hk, cyc, by rw [len, eq], clean⟩

end Consequences


/-- Cubic graphs satisfying the three covering conditions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ x, G.degree x = 3) →
    (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (G.induce S).minDegree < 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) →
    (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → p.length ≠ 8) →
    (∀ x y, G.Adj x y → ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧
      c.IsCycle ∧ c.length = 2^k + 1 ∧ s(x,y) ∈ c.edges) →
    (∀ v, ∃ c : G.Walk v v, c.IsCycle ∧
      (c.length = 5 ∨ ∃ k : ℕ, 2 ≤ k ∧ c.length = 2^k + 2) ∧
      ∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, G.Adj v x → x = a ∨ x = b) →
    (∀ S : Set (Fin n), (∃ c ∈ S, ∃ d ∈ S, d ≠ c) →
      3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card →
      (∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj a u → G.Adj b u → a = b) →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ p : G.Walk a b, p.IsPath ∧
        (p.length = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ p.length = 2^k) ∧
        ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Mixed graphs in which every cycle with precisely one high vertex
has at least six vertices. The degree and density inequalities apply
at any lower bound on the length of such cycles. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) →
    (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → p.length ≠ 8) →
    (∀ x y, G.Adj x y → ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧
      c.IsCycle ∧ c.length = 2^k + 1 ∧ s(x,y) ∈ c.edges) →
    (∀ v, ∃ c : G.Walk v v, c.IsCycle ∧
      (c.length = 5 ∨ ∃ k : ℕ, 2 ≤ k ∧ c.length = 2^k + 2) ∧
      ∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, G.Adj v x → x = a ∨ x = b) →
    (∀ S : Set (Fin n), (∃ c ∈ S, ∃ d ∈ S, d ≠ c) →
      3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card →
      (∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj a u → G.Adj b u → a = b) →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ p : G.Walk a b, p.IsPath ∧
        (p.length = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ p.length = 2^k) ∧
        ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b) →
    (∀ (v : Fin n) (p : G.Walk v v), 4 ≤ G.degree v → p.IsCycle →
      (∀ x ∈ p.support, x ≠ v → G.degree x = 3) → 6 ≤ p.length) →
    20*n ≤ 27 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ m : ℕ, (∀ (v : Fin n) (p : G.Walk v v), 4 ≤ G.degree v → p.IsCycle →
      (∀ x ∈ p.support, x ≠ v → G.degree x = 3) → m+1 ≤ p.length) →
      m * (∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), G.degree x) ≤
        (m+2) * (univ.filter (fun x => G.degree x = 3)).card ∧
      4*m*n ≤ (5*m+2) * (univ.filter (fun x => G.degree x = 3)).card) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Mixed graphs with a pentagon containing exactly one high vertex. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) →
    (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → p.length ≠ 8) →
    (∀ x y, G.Adj x y → ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧
      c.IsCycle ∧ c.length = 2^k + 1 ∧ s(x,y) ∈ c.edges) →
    (∀ v, ∃ c : G.Walk v v, c.IsCycle ∧
      (c.length = 5 ∨ ∃ k : ℕ, 2 ≤ k ∧ c.length = 2^k + 2) ∧
      ∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, G.Adj v x → x = a ∨ x = b) →
    (∀ S : Set (Fin n), (∃ c ∈ S, ∃ d ∈ S, d ≠ c) →
      3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, G.Adj z u)).card →
      (∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj a u → G.Adj b u → a = b) →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ p : G.Walk a b, p.IsPath ∧
        (p.length = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ p.length = 2^k) ∧
        ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b) →
    (∃ (v : Fin n) (p : G.Walk v v), 4 ≤ G.degree v ∧ p.IsCycle ∧ p.length = 5 ∧
      ∀ x ∈ p.support, x ≠ v → G.degree x = 3) →
    8*n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    2 * (∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), G.degree x) ≤
      3 * (univ.filter (fun x => G.degree x = 3)).card →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2.H1 := by
  intro regular longCase fiveCase n₀ G _ minimum _ _ _ _ tr _ _
  by_contra bad
  let F := fun m : ℕ => m = 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ m = 2^k
  have avoid (v : Fin n₀) (c : G.Walk v v) (cyc : c.IsCycle) : ¬ F c.length := by
    rintro (three | ⟨k, hk, len⟩)
    · exact no_three G tr v c three
    · exact bad ⟨k, v, c, hk, cyc, len⟩
  obtain ⟨n, H, hm, miss, smaller, critical, edge, nbr⟩ :=
    minimal_avoider G minimum F avoid
  have cut (C : Finset (Fin n)) (hC : C.Nonempty) (outside : ∃ x, x ∉ C)
      (closed : ∀ ⦃a b⦄, a ∈ C → H.Adj a b → H.degree b = 3 → b ∈ C) :
      ∃ v ∉ C, 4 ≤ H.degree v ∧ H.degree v - 2 ≤ ((H.neighborFinset v) ∩ C).card := by
    obtain ⟨x,hx⟩ := outside
    obtain ⟨y,hy⟩ := hC
    apply E64Minimal.cut_witness H hm C ⟨x,hx⟩ closed
    have proper : ({v | v ∉ C} : Set (Fin n)) ≠ Set.univ := by
      intro eq
      have hy' : y ∈ ({v | v ∉ C} : Set (Fin n)) := eq ▸ Set.mem_univ y
      exact hy' hy
    have low := critical ({v | v ∉ C} : Set (Fin n)) ⟨x,hx⟩ proper
    convert! low using 2

  have forbidden (k : ℕ) (hk : 2 ≤ k) (v : Fin n) (p : H.Walk v v) (hp : p.IsCycle) :
      p.length ≠ 2^k := fun e => miss v p hp (Or.inr ⟨k, hk, e⟩)
  have tri := tri_free H (fun v p hp e => miss v p hp (Or.inl e))
  have sq := one_neighbor H (forbidden 2 le_rfl)
  have eight := forbidden 3 (by decide)
  have edges := edge_cover H hm tri miss smaller
  have stars (v : Fin n) : ∃ c : H.Walk v v, c.IsCycle ∧
      (c.length = 5 ∨ ∃ k : ℕ, 2 ≤ k ∧ c.length = 2^k + 2) ∧
      ∃ a b : Fin n, a ≠ b ∧ H.Adj v a ∧ H.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support ∧
        ∀ x ∈ c.support, H.Adj v x → x = a ∨ x = b := by
    obtain ⟨c, m, cycle, size, len, clean⟩ := star_cover H F hm miss smaller sq v
    refine ⟨c, cycle, ?_, clean⟩
    rcases size with e | ⟨k, hk, e⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨k, hk, by rw [len, e]⟩
  have external (S : Set (Fin n)) (big : ∃ c ∈ S, ∃ d ∈ S, d ≠ c)
      (ports : 3 ≤ (univ.filter (fun u => u ∉ S ∧ ∃ z ∈ S, H.Adj z u)).card)
      (unique : ∀ u ∉ S, ∀ a ∈ S, ∀ b ∈ S, H.Adj a u → H.Adj b u → a = b) :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ p : H.Walk a b, p.IsPath ∧ F p.length ∧
        ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b := by
    obtain ⟨a, ha, b, hb, ne, _, _, p, hp, len, good⟩ :=
      contract_set H F hm miss smaller S big (by convert! ports using 1; congr 1; ext u; simp) unique
    exact ⟨a, ha, b, hb, ne, p, hp, len, good⟩
  have no (sol : ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
      False := by
    obtain ⟨k, v, c, hk, hc, len⟩ := sol
    exact forbidden k hk v c hc len
  by_cases mixed : ∃ v, 4 ≤ H.degree v
  · have bound := density_if_long H hm edge cut
    have atLeast (v : Fin n) (p : H.Walk v v) (hp : p.IsCycle) : 5 ≤ p.length := by
      have h₁ := hp.three_le_length
      have h₂ := no_three H tri v p
      have h₃ : p.length ≠ 4 := forbidden 2 le_rfl v p hp
      omega
    by_cases short : ∃ (v : Fin n) (p : H.Walk v v), 4 ≤ H.degree v ∧ p.IsCycle ∧ p.length = 5 ∧
        ∀ x ∈ p.support, x ≠ v → H.degree x = 3
    · obtain ⟨weighted, total⟩ := bound 4 (fun v p _ hp _ => atLeast v p hp)
      rw [Fintype.card_fin] at total
      apply no
      apply fiveCase n H hm mixed edge nbr cut tri sq eight edges stars external short
      · omega
      · omega
    · have long (v : Fin n) (p : H.Walk v v) (high : 4 ≤ H.degree v) (hp : p.IsCycle)
          (only : ∀ x ∈ p.support, x ≠ v → H.degree x = 3) : 6 ≤ p.length := by
        have h := atLeast v p hp
        by_contra! lt
        exact short ⟨v, p, high, hp, by omega, only⟩
      have total := (bound 5 long).2
      rw [Fintype.card_fin] at total
      apply no
      apply longCase n H hm mixed edge nbr cut tri sq eight edges stars external long
      · omega
      · intro m lower
        simpa only [Fintype.card_fin] using bound m lower
  · push Not at mixed
    have cub (v : Fin n) : H.degree v = 3 := by
      have := hm.trans (H.minDegree_le_degree v)
      have := mixed v
      omega
    exact no (regular n H hm cub critical tri sq eight edges stars external)

end OMA.R_Erdos64_erdos_64_R2_H1_R2
