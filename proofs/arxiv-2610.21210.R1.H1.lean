import OMAReductions.R_arxiv_2610_21210_R1
import Mathlib

/-!
# A planar hypohamiltonian graph on 34 vertices (arxiv-2610.21210.R1.H1)

The graph is the first of the two 34-vertex graphs of C.-C. Tsai, *Small planar
hypohamiltonian graphs*, arXiv:2403.18384 (House of Graphs 51071). It has 55 edges, 26
vertices of degree 3 and 8 vertices of degree 4.

* Planarity: explicit integer coordinates. For an edge `ab` and another vertex `v`, the
  cross product `(b - a) × (v - a)` is nonzero. For two different edges, one of them lies
  weakly on one side of the line through the other, with at least one endpoint strictly
  off the line. Both conditions are checked by evaluation on natural numbers and then
  moved to the real plane (`not_mem_segment`, `disjoint_of_side`).
* Not Hamiltonian: a depth-first search over the paths from the vertex `S0` finds no
  Hamiltonian cycle. `search_sound` shows that the search, with its two pruning rules,
  returns `true` from every state on a Hamiltonian cycle. A cycle can be read in both
  directions, so one of the first steps from `S0` is left out (`Cyc.rev`, `no_cyc`).
* Every vertex-deleted subgraph is Hamiltonian: 34 explicit cycles, checked by
  evaluation (`cyc_ok`) and turned into walks by `induce_isHamiltonian_of_cons`.
-/

namespace Tsai34

open OMA.S_arxiv_2610_21210
open SimpleGraph

/-! ### The graph -/

/-- Bit `b` of `maskTbl[a]` is set when the vertices `a` and `b` are adjacent. -/
def maskTbl : List ℕ :=
  [525344, 264208, 270464, 528448, 32898, 16449, 131112, 65556, 2147631104, 1073840128, 67110913,
   134218754, 270532616, 537919492, 67109152, 134218256, 536871552, 268435776, 67108870,
   134217737, 2214600704, 1207963648, 12918456320, 12901679104, 2424307712, 1614807040, 1328128,
   2656256, 8606846976, 4328595456, 8625586688, 4312793344, 2696937472, 1354760192]

def nbMask (a : ℕ) : ℕ := maskTbl.getD a 0

/-- The same adjacency as neighbour lists. The search uses them to list the neighbours of a
vertex; `mem_nb` ties them to `maskTbl`. -/
def nbTbl : List (List ℕ) :=
  [[5, 10, 19], [4, 11, 18], [7, 13, 18], [6, 12, 19], [1, 7, 15], [0, 6, 14], [3, 5, 17],
   [2, 4, 16], [14, 17, 31], [15, 16, 30], [0, 11, 26], [1, 10, 27], [3, 21, 28], [2, 20, 29],
   [5, 8, 26], [4, 9, 27], [7, 9, 29], [6, 8, 28], [1, 2, 26], [0, 3, 27], [13, 26, 31],
   [12, 27, 30], [25, 32, 33], [24, 32, 33], [23, 28, 31], [22, 29, 30], [10, 14, 18, 20],
   [11, 15, 19, 21], [12, 17, 24, 33], [13, 16, 25, 32], [9, 21, 25, 33], [8, 20, 24, 32],
   [22, 23, 29, 31], [22, 23, 28, 30]]

def nb (a : ℕ) : List ℕ := nbTbl.getD a []

theorem mask_symm : ∀ a < 34, ∀ b < 34, (nbMask a).testBit b = (nbMask b).testBit a := by
  decide +kernel

theorem mask_irrefl : ∀ a < 34, (nbMask a).testBit a = false := by
  decide +kernel

theorem mem_nb : ∀ a < 34, ∀ b < 34, (nbMask a).testBit b = true → b ∈ nb a := by
  decide +kernel

theorem nb_lt : ∀ a < 34, ∀ u ∈ nb a, u < 34 := by
  decide +kernel

/-- Tsai's graph. -/
def G : SimpleGraph (Fin 34) where
  Adj a b := (nbMask a.val).testBit b.val = true
  symm := ⟨fun a b h => by rw [mask_symm b.val b.isLt a.val a.isLt]; exact h⟩
  loopless := ⟨fun a h => by
    rw [mask_irrefl a.val a.isLt] at h
    exact Bool.false_ne_true h⟩

/-! ### Planarity -/

def xTbl : List ℕ :=
  [137, 155, 141, 132, 162, 117, 104, 153, 86, 185, 142, 162, 140, 129, 110, 178, 157, 63, 141,
   152, 113, 260, 94, 60, 49, 148, 126, 188, 0, 132, 220, 85, 93, 40]

def yTbl : List ℕ :=
  [134, 104, 89, 179, 95, 134, 149, 84, 114, 62, 120, 118, 240, 81, 119, 96, 69, 135, 100, 148,
   93, 160, 32, 51, 94, 38, 108, 130, 140, 62, 20, 90, 59, 0]

def qx (a : ℕ) : ℕ := xTbl.getD a 0

def qy (a : ℕ) : ℕ := yTbl.getD a 0

/-- The positive terms of the cross product `(b - a) × (v - a)` of the drawing. -/
def cp (a b v : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (qx b) (qy v)) (Nat.mul (qy a) (qx v))) (Nat.mul (qy b) (qx a))

/-- The negative terms of the same cross product, so that it equals `cp a b v - cn a b v`. -/
def cn (a b v : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (qx b) (qy a)) (Nat.mul (qx a) (qy v))) (Nat.mul (qy b) (qx v))

/-- The points `c` and `d` lie weakly on one side of the line `ab`, not both on it. -/
def Side (a b c d : ℕ) : Prop :=
  (cn a b c ≤ cp a b c ∧ cn a b d ≤ cp a b d ∧ cn a b c + cn a b d < cp a b c + cp a b d) ∨
    (cp a b c ≤ cn a b c ∧ cp a b d ≤ cn a b d ∧ cp a b c + cp a b d < cn a b c + cn a b d)

/-- `Side` as a Boolean test. -/
def sideB (a b c d : ℕ) : Bool :=
  (Nat.ble (cn a b c) (cp a b c) && (Nat.ble (cn a b d) (cp a b d) &&
      Nat.ble (Nat.succ (Nat.add (cn a b c) (cn a b d))) (Nat.add (cp a b c) (cp a b d)))) ||
    (Nat.ble (cp a b c) (cn a b c) && (Nat.ble (cp a b d) (cn a b d) &&
      Nat.ble (Nat.succ (Nat.add (cp a b c) (cp a b d))) (Nat.add (cn a b c) (cn a b d))))

theorem side_of_sideB {a b c d : ℕ} (h : sideB a b c d = true) : Side a b c d := by
  simp only [sideB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
  · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩

/-- The 55 edges, each with the smaller endpoint first. -/
def edges : List (ℕ × ℕ) :=
  [(0, 5), (0, 10), (0, 19), (1, 4), (1, 11), (1, 18), (2, 7), (2, 13), (2, 18), (3, 6), (3, 12),
   (3, 19), (4, 7), (4, 15), (5, 6), (5, 14), (6, 17), (7, 16), (8, 14), (8, 17), (8, 31),
   (9, 15), (9, 16), (9, 30), (10, 11), (10, 26), (11, 27), (12, 21), (12, 28), (13, 20),
   (13, 29), (14, 26), (15, 27), (16, 29), (17, 28), (18, 26), (19, 27), (20, 26), (20, 31),
   (21, 27), (21, 30), (22, 25), (22, 32), (22, 33), (23, 24), (23, 32), (23, 33), (24, 28),
   (24, 31), (25, 29), (25, 30), (28, 33), (29, 32), (30, 33), (31, 32)]

/-- Every adjacent pair `a < b` is in the list `edges`. -/
def memEdgesB : Bool :=
  (List.range 34).all fun a => (List.range 34).all fun b =>
    !(nbMask a).testBit b || (Nat.ble b a || edges.any fun e => Nat.beq e.1 a && Nat.beq e.2 b)

theorem mem_edges_ok : memEdgesB = true := by
  decide +kernel

theorem mem_edges {a b : ℕ} (ha : a < 34) (hb : b < 34) (h : (nbMask a).testBit b = true)
    (hab : a < b) : (a, b) ∈ edges := by
  have h0 := mem_edges_ok
  rw [memEdgesB, List.all_eq_true] at h0
  have h1 := h0 a (List.mem_range.2 ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.2 hb)
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true] at h2
  rcases h2 with h3 | ⟨e, he, e1, e2⟩
  · exact absurd (Nat.le_of_ble_eq_true h3) (by omega)
  · have hee : e = (a, b) := Prod.ext (Nat.eq_of_beq_eq_true e1) (Nat.eq_of_beq_eq_true e2)
    rw [← hee]
    exact he

theorem inj_check : ∀ a < 34, ∀ b < 34, qx a = qx b → qy a = qy b → a = b := by
  decide +kernel

/-- No vertex lies on the line through an edge that it is not an end of. -/
def vertB : Bool :=
  edges.all fun e => (List.range 34).all fun v =>
    Nat.beq v e.1 || (Nat.beq v e.2 || !(Nat.beq (cp e.1 e.2 v) (cn e.1 e.2 v)))

theorem vert_ok : vertB = true := by
  decide +kernel

theorem vert_check {a b v : ℕ} (he : (a, b) ∈ edges) (hv : v < 34) (hva : v ≠ a) (hvb : v ≠ b) :
    cp a b v ≠ cn a b v := by
  have h := vert_ok
  rw [vertB, List.all_eq_true] at h
  have h1 := h _ he
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 hv)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
  rcases h2 with h3 | h3 | h3
  · exact absurd (Nat.eq_of_beq_eq_true h3) hva
  · exact absurd (Nat.eq_of_beq_eq_true h3) hvb
  · exact Nat.ne_of_beq_eq_false h3

/-- For two different edges, one lies on one side of the line through the other. -/
def sepB : Bool :=
  edges.all fun e => edges.all fun e' =>
    (Nat.beq e.1 e'.1 && Nat.beq e.2 e'.2) ||
      (sideB e.1 e.2 e'.1 e'.2 || sideB e'.1 e'.2 e.1 e.2)

theorem sep_ok : sepB = true := by
  decide +kernel

theorem sep_check {a b c d : ℕ} (h1 : (a, b) ∈ edges) (h2 : (c, d) ∈ edges)
    (hne : ¬ (a = c ∧ b = d)) : Side a b c d ∨ Side c d a b := by
  have h := sep_ok
  rw [sepB, List.all_eq_true] at h
  have h3 := h _ h1
  rw [List.all_eq_true] at h3
  have h4 := h3 _ h2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h4
  rcases h4 with ⟨e1, e2⟩ | h5 | h5
  · exact absurd ⟨Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2⟩ hne
  · exact Or.inl (side_of_sideB h5)
  · exact Or.inr (side_of_sideB h5)

/-- A point off the line through two points is not on the segment between them. -/
theorem not_mem_segment {x1 y1 x2 y2 x3 y3 : ℝ}
    (h : (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) ≠ 0) :
    ((x3, y3) : ℝ × ℝ) ∉ segment ℝ ((x1, y1) : ℝ × ℝ) (x2, y2) := by
  rintro ⟨s, t, hs, ht, hst, heq⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at heq
  obtain ⟨e1, e2⟩ := heq
  apply h
  have hs' : s = 1 - t := by linarith
  rw [← e1, ← e2, hs']
  ring

/-- If the endpoints of the second segment lie weakly on the positive side of the line through
the first segment, and not both on the line, then the open segments are disjoint. -/
theorem disjoint_of_side {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ}
    (h3 : 0 ≤ (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1))
    (h4 : 0 ≤ (x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1))
    (hpos : 0 < (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) +
      ((x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1))) :
    Disjoint (openSegment ℝ ((x1, y1) : ℝ × ℝ) (x2, y2))
      (openSegment ℝ ((x3, y3) : ℝ × ℝ) (x4, y4)) := by
  rw [Set.disjoint_left]
  rintro ⟨px, py⟩ ⟨s, t, hs, ht, hst, heq⟩ ⟨u, w, hu, hw, huw, heq'⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at heq heq'
  obtain ⟨e1, e2⟩ := heq
  obtain ⟨e3, e4⟩ := heq'
  have hs' : s = 1 - t := by linarith
  have hu' : u = 1 - w := by linarith
  have hz : (x2 - x1) * (py - y1) - (y2 - y1) * (px - x1) = 0 := by
    rw [← e1, ← e2, hs']
    ring
  have hc : (x2 - x1) * (py - y1) - (y2 - y1) * (px - x1) =
      u * ((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) +
        w * ((x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1)) := by
    rw [← e3, ← e4, hu']
    ring
  have hpos' : 0 < u * ((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) +
      w * ((x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1)) := by
    rcases h3.lt_or_eq with h | h
    · have m1 := mul_pos hu h
      have m2 := mul_nonneg hw.le h4
      linarith
    · have hB : 0 < (x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1) := by linarith
      have m1 := mul_pos hw hB
      have m2 := mul_nonneg hu.le h3
      linarith
  linarith

/-- The same with the endpoints on the negative side. -/
theorem disjoint_of_side_neg {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ}
    (h3 : (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) ≤ 0)
    (h4 : (x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1) ≤ 0)
    (hneg : (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) +
      ((x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1)) < 0) :
    Disjoint (openSegment ℝ ((x1, y1) : ℝ × ℝ) (x2, y2))
      (openSegment ℝ ((x3, y3) : ℝ × ℝ) (x4, y4)) := by
  rw [openSegment_symm ℝ ((x1, y1) : ℝ × ℝ) (x2, y2)]
  have e3 : (x1 - x2) * (y3 - y2) - (y1 - y2) * (x3 - x2) =
      -((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) := by ring
  have e4 : (x1 - x2) * (y4 - y2) - (y1 - y2) * (x4 - x2) =
      -((x2 - x1) * (y4 - y1) - (y2 - y1) * (x4 - x1)) := by ring
  apply disjoint_of_side
  · rw [e3]; linarith
  · rw [e4]; linarith
  · rw [e3, e4]; linarith

/-- The drawing: vertex `a` goes to the point `(qx a, qy a)`. -/
noncomputable def pt (a : ℕ) : ℝ × ℝ := ((qx a : ℝ), (qy a : ℝ))

theorem cross_cast (a b v : ℕ) :
    ((qx b : ℝ) - (qx a : ℝ)) * ((qy v : ℝ) - (qy a : ℝ)) -
      ((qy b : ℝ) - (qy a : ℝ)) * ((qx v : ℝ) - (qx a : ℝ)) =
        (cp a b v : ℝ) - (cn a b v : ℝ) := by
  simp only [cp, cn, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

theorem vert_real (a b v : ℕ) (he : (a, b) ∈ edges) (hv : v < 34)
    (hva : v ≠ a) (hvb : v ≠ b) : pt v ∉ segment ℝ (pt a) (pt b) := by
  show (((qx v : ℝ), (qy v : ℝ)) : ℝ × ℝ) ∉
    segment ℝ (((qx a : ℝ), (qy a : ℝ)) : ℝ × ℝ) ((qx b : ℝ), (qy b : ℝ))
  apply not_mem_segment
  rw [cross_cast]
  intro h
  exact vert_check he hv hva hvb (by exact_mod_cast sub_eq_zero.mp h)

theorem disjoint_of_Side (a b c d : ℕ) (h : Side a b c d) :
    Disjoint (openSegment ℝ (pt a) (pt b)) (openSegment ℝ (pt c) (pt d)) := by
  show Disjoint (openSegment ℝ (((qx a : ℝ), (qy a : ℝ)) : ℝ × ℝ) ((qx b : ℝ), (qy b : ℝ)))
    (openSegment ℝ (((qx c : ℝ), (qy c : ℝ)) : ℝ × ℝ) ((qx d : ℝ), (qy d : ℝ)))
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have g1 : (cn a b c : ℝ) ≤ (cp a b c : ℝ) := by exact_mod_cast h1
    have g2 : (cn a b d : ℝ) ≤ (cp a b d : ℝ) := by exact_mod_cast h2
    have g3 : (cn a b c : ℝ) + (cn a b d : ℝ) < (cp a b c : ℝ) + (cp a b d : ℝ) := by
      exact_mod_cast h3
    apply disjoint_of_side
    · rw [cross_cast]; linarith
    · rw [cross_cast]; linarith
    · rw [cross_cast, cross_cast]; linarith
  · have g1 : (cp a b c : ℝ) ≤ (cn a b c : ℝ) := by exact_mod_cast h1
    have g2 : (cp a b d : ℝ) ≤ (cn a b d : ℝ) := by exact_mod_cast h2
    have g3 : (cp a b c : ℝ) + (cp a b d : ℝ) < (cn a b c : ℝ) + (cn a b d : ℝ) := by
      exact_mod_cast h3
    apply disjoint_of_side_neg
    · rw [cross_cast]; linarith
    · rw [cross_cast]; linarith
    · rw [cross_cast, cross_cast]; linarith

/-- Two different edges, both written with the smaller endpoint first. -/
theorem edge_lt_lt (a b c d : Fin 34) (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : a.val < b.val) (h2 : c.val < d.val) (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (openSegment ℝ (pt a.val) (pt b.val)) (openSegment ℝ (pt c.val) (pt d.val)) := by
  have hne1 : ¬ (a.val = c.val ∧ b.val = d.val) := by
    rintro ⟨e1, e2⟩
    exact hne (by rw [Fin.ext e1, Fin.ext e2])
  rcases sep_check (mem_edges a.isLt b.isLt hab h1) (mem_edges c.isLt d.isLt hcd h2) hne1
    with h | h
  · exact disjoint_of_Side _ _ _ _ h
  · exact (disjoint_of_Side _ _ _ _ h).symm

theorem edge_lt (a b c d : Fin 34) (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : a.val < b.val) (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (openSegment ℝ (pt a.val) (pt b.val)) (openSegment ℝ (pt c.val) (pt d.val)) := by
  rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hcd (Fin.ext h)) with h2 | h2
  · exact edge_lt_lt a b c d hab hcd h1 h2 hne
  · rw [openSegment_symm ℝ (pt c.val) (pt d.val)]
    exact edge_lt_lt a b d c hab hcd.symm h1 h2 (fun h => hne (h.trans Sym2.eq_swap))

theorem planar : IsPlanar G := by
  refine ⟨fun v => pt v.val, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : ((qx a.val : ℕ) : ℝ) = ((qx b.val : ℕ) : ℝ) := congrArg Prod.fst hab
    have h2 : ((qy a.val : ℕ) : ℝ) = ((qy b.val : ℕ) : ℝ) := congrArg Prod.snd hab
    exact Fin.ext (inj_check a.val a.isLt b.val b.isLt (by exact_mod_cast h1)
      (by exact_mod_cast h2))
  · intro a b v hab hva hvb
    show pt v.val ∉ segment ℝ (pt a.val) (pt b.val)
    have hva' : v.val ≠ a.val := fun h => hva (Fin.ext h)
    have hvb' : v.val ≠ b.val := fun h => hvb (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with h | h
    · exact vert_real a.val b.val v.val (mem_edges a.isLt b.isLt hab h) v.isLt hva' hvb'
    · rw [segment_symm ℝ (pt a.val) (pt b.val)]
      exact vert_real b.val a.val v.val (mem_edges b.isLt a.isLt hab.symm h) v.isLt hvb' hva'
  · intro a b c d hab hcd hne
    show Disjoint (openSegment ℝ (pt a.val) (pt b.val)) (openSegment ℝ (pt c.val) (pt d.val))
    rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with h | h
    · exact edge_lt a b c d hab hcd h hne
    · rw [openSegment_symm ℝ (pt a.val) (pt b.val)]
      exact edge_lt b a c d hab.symm hcd h (fun h' => hne (Sym2.eq_swap.trans h'))

/-! ### The graph is not Hamiltonian

`search f vis cur k` looks for a way to extend a path to a Hamiltonian cycle. The path
starts at `S0`, ends at `cur`, has `k` vertices, and `vis` is the bit mask of its vertices.
`f` is the fuel. The answer `false` means that no extension exists.

The kernel evaluates the search, so the definitions use the functions `Nat.land`, `Nat.lor`,
`Nat.xor`, `Nat.beq` and so on directly. The kernel computes these on numerals in one step. -/

/-- The start vertex of the search. -/
def S0 : ℕ := 24

/-- The mask of all 34 vertices. -/
def full : ℕ := 2 ^ 34 - 1

/-- The mask of the single vertex `i`. -/
def bit (i : ℕ) : ℕ := Nat.pow 2 i

/-- Bit `i` of `m`, the same as `m.testBit i` (`tb_eq`). -/
def tb (m i : ℕ) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 0)

/-- At least two bits of `m` are set. -/
def two (m : ℕ) : Bool := !(Nat.beq (Nat.land m (Nat.sub m 1)) 0)

/-- The vertices that are off the path, and `S0`. -/
def free (vis : ℕ) : ℕ := Nat.lor (Nat.xor full vis) (bit S0)

/-- The neighbour `u` of the end of the path allows the move to `w`: it is `w`, or it is on
the path, or two of its neighbours are free. -/
def okNb (vis w u : ℕ) : Bool :=
  Nat.beq u w || (tb vis u || two (Nat.land (nbMask u) (free vis)))

/-- The pruning test for the move from `cur` to `w`. The mask `vis` is the one before the move. -/
def stepOK (vis w cur : ℕ) : Bool := (nb cur).all (okNb vis w)

/-- A vertex of the mask `lm` is off the path. The mask `lm` holds the vertices that are
allowed as the last vertex of the cycle. -/
def s0free (lm vis : ℕ) : Bool := !(Nat.beq (Nat.land lm (Nat.xor full vis)) 0)

def search (lm : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, vis, cur, k =>
    cond (Nat.beq k 34) (tb (nbMask cur) S0)
      (s0free lm vis && (nb cur).any fun w =>
        !tb vis w && (stepOK vis w cur && search lm f (Nat.lor vis (bit w)) w (Nat.succ k)))

/-! A Hamiltonian cycle can be read in both directions. So for the three neighbours of `S0`
the search runs only twice: once with one neighbour as the first step, and once with a
second neighbour as the first step and the third neighbour as the last vertex. -/

/-- First step from `S0` to `31`, any last vertex. -/
theorem root_a : search (nbMask S0) 40 (Nat.lor (bit S0) (bit 31)) 31 2 = false := by
  decide +kernel

/-- First step from `S0` to `28`, last vertex `23`. -/
theorem root_b : search (bit 23) 40 (Nat.lor (bit S0) (bit 28)) 28 2 = false := by
  decide +kernel

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  show (!(Nat.beq (1 &&& m >>> i) 0)) = (1 &&& m >>> i != 0)
  cases h : Nat.beq (1 &&& m >>> i) 0
  · exact (bne_iff_ne.2 (Nat.ne_of_beq_eq_false h)).symm
  · exact (bne_eq_false_iff_eq.2 (Nat.eq_of_beq_eq_true h)).symm

theorem not_beq_zero {X : ℕ} (h : X ≠ 0) : (!(Nat.beq X 0)) = true := by
  cases h' : Nat.beq X 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem ne_zero_of_testBit {m i : ℕ} (hi : m.testBit i = true) : m ≠ 0 := by
  rintro rfl
  simp at hi

theorem full_testBit {z : ℕ} (hz : z < 34) : full.testBit z = true := by
  rw [show full = 2 ^ 34 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hz

/-- Subtracting 1 does not change a bit above another bit that is set. -/
theorem testBit_pred {m i j : ℕ} (hi : m.testBit i = true) (hj : m.testBit j = true)
    (hij : i < j) : (m - 1).testBit j = true := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hr : m % 2 ^ j ≠ 0 := by
    intro h0
    have h1 : (m % 2 ^ j).testBit i = true := by
      rw [Nat.testBit_mod_two_pow, hi]
      simp [hij]
    rw [h0] at h1
    simp at h1
  have key : ∀ P q r : ℕ, 0 < P → r < P → r ≠ 0 → P * q + r = m → (m - 1) / P = q := by
    intro P q r hP hrP hr0 hPm
    have e : m - 1 = P * q + (r - 1) := by omega
    rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (show r - 1 < P by omega), Nat.add_zero]
  have hdiv : (m - 1) / 2 ^ j = m / 2 ^ j :=
    key (2 ^ j) (m / 2 ^ j) (m % 2 ^ j) hpos (Nat.mod_lt m hpos) hr (Nat.div_add_mod m (2 ^ j))
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
  exact hj

theorem two_of_bits {m i j : ℕ} (hi : m.testBit i = true) (hj : m.testBit j = true)
    (hij : i ≠ j) : two m = true := by
  have key : ∀ a b, m.testBit a = true → m.testBit b = true → a < b → two m = true := by
    intro a b ha hb hab
    show (!(Nat.beq (m &&& (m - 1)) 0)) = true
    apply not_beq_zero
    apply ne_zero_of_testBit (i := b)
    rw [Nat.testBit_and, hb, testBit_pred ha hb hab]
    rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h
  · exact key j i hj hi h

/-- A vertex that is off the path, or equal to `S0`, is free. -/
theorem free_testBit (vis z : ℕ) (hz : z < 34) (h : vis.testBit z = false ∨ z = S0) :
    (free vis).testBit z = true := by
  show ((full ^^^ vis) ||| 2 ^ S0).testBit z = true
  rw [Nat.testBit_or, Nat.testBit_xor, full_testBit hz]
  rcases h with h | h
  · rw [h]
    rfl
  · rw [h, Nat.testBit_two_pow_self]
    simp

/-- A Hamiltonian cycle `x 0, x 1, …, x 33, x 34 = x 0` through `S0`, as a sequence. -/
structure Cyc (x : ℕ → ℕ) : Prop where
  lt : ∀ i, x i < 34
  x0 : x 0 = S0
  x34 : x 34 = S0
  adj : ∀ i, i < 34 → (nbMask (x i)).testBit (x (i + 1)) = true
  inj : ∀ i j, i < 34 → j < 34 → x i = x j → i = j
  surj : ∀ v, v < 34 → ∃ i, i < 34 ∧ x i = v

/-- The mask of `x 0, …, x k`. -/
def vm (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => bit (x 0)
  | k + 1 => Nat.lor (vm x k) (bit (x (k + 1)))

theorem vm_testBit (x : ℕ → ℕ) : ∀ k v, (vm x k).testBit v = true ↔ ∃ i, i ≤ k ∧ x i = v
  | 0, v => by
    show (2 ^ x 0).testBit v = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0, le_refl 0, h⟩
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by omega
      rw [hi0]
  | k + 1, v => by
    show (vm x k ||| 2 ^ x (k + 1)).testBit v = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, vm_testBit x k v, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨k + 1, le_refl _, h⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr (by rw [show i = k + 1 by omega])

/-- Later vertices of the cycle are off the path. -/
theorem off_path {x : ℕ → ℕ} (h : Cyc x) {k j : ℕ} (hkj : k < j) (hj : j < 34) :
    (vm x k).testBit (x j) = false := by
  by_contra hb
  rw [Bool.not_eq_false] at hb
  obtain ⟨i, hi, hxi⟩ := (vm_testBit x k (x j)).1 hb
  have := h.inj i j (by omega) hj hxi
  omega

/-- Before the path is complete, the last vertex `x 33` of the cycle is off the path. -/
theorem s0free_ok {x : ℕ → ℕ} (h : Cyc x) {lm : ℕ} (hlm : lm.testBit (x 33) = true) (k : ℕ)
    (hk1 : k + 1 < 34) : s0free lm (vm x k) = true := by
  show (!(Nat.beq (lm &&& (full ^^^ vm x k)) 0)) = true
  apply not_beq_zero
  apply ne_zero_of_testBit (i := x 33)
  rw [Nat.testBit_and, Nat.testBit_xor, full_testBit (h.lt 33), off_path h (by omega) (by omega),
    hlm]
  rfl

/-- The last vertex of the cycle is a neighbour of `S0`. -/
theorem last_adj {x : ℕ → ℕ} (h : Cyc x) : (nbMask S0).testBit (x 33) = true := by
  rw [mask_symm S0 (by decide) (x 33) (h.lt 33)]
  have h1 := h.adj 33 (by omega)
  rwa [h.x34] at h1

/-- Along a Hamiltonian cycle, the next vertex is off the path and passes the pruning test. -/
theorem step_ok {x : ℕ → ℕ} (h : Cyc x) (k : ℕ) (hk1 : k + 1 < 34) :
    tb (vm x k) (x (k + 1)) = false ∧ stepOK (vm x k) (x (k + 1)) (x k) = true := by
  refine ⟨by rw [tb_eq]; exact off_path h (by omega) hk1, ?_⟩
  rw [stepOK, List.all_eq_true]
  intro u hu
  have hu34 : u < 34 := nb_lt _ (h.lt k) u hu
  rw [okNb]
  by_cases huw : u = x (k + 1)
  · rw [huw, Nat.beq_refl]
    rfl
  · by_cases hvu : (vm x k).testBit u = true
    · rw [tb_eq, hvu]
      simp
    · rw [Bool.not_eq_true] at hvu
      obtain ⟨j, hj34, rfl⟩ := h.surj u hu34
      have hkj : k < j := by
        by_contra hle
        have h2 := (vm_testBit x k (x j)).2 ⟨j, by omega, rfl⟩
        rw [hvu] at h2
        exact Bool.false_ne_true h2
      have hj : k + 1 < j := by
        have h3 : j ≠ k + 1 := fun e => huw (by rw [e])
        omega
      -- the two cycle neighbours of `x j` are free
      have hprev : (nbMask (x j)).testBit (x (j - 1)) = true := by
        rw [mask_symm (x j) (h.lt j) (x (j - 1)) (h.lt (j - 1))]
        have h1 := h.adj (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h1
        exact h1
      have hnext : (nbMask (x j)).testBit (x (j + 1)) = true := h.adj j hj34
      have hfprev : (free (vm x k)).testBit (x (j - 1)) = true :=
        free_testBit _ _ (h.lt (j - 1)) (Or.inl (off_path h (by omega) (by omega)))
      have hfnext : (free (vm x k)).testBit (x (j + 1)) = true := by
        apply free_testBit _ _ (h.lt (j + 1))
        by_cases hj1 : j + 1 = 34
        · exact Or.inr (by rw [hj1, h.x34])
        · exact Or.inl (off_path h (by omega) (by omega))
      have hne : x (j - 1) ≠ x (j + 1) := by
        intro he
        by_cases hj1 : j + 1 = 34
        · rw [hj1, h.x34, ← h.x0] at he
          have := h.inj (j - 1) 0 (by omega) (by omega) he
          omega
        · have := h.inj (j - 1) (j + 1) (by omega) (by omega) he
          omega
      have htwo : two (nbMask (x j) &&& free (vm x k)) = true :=
        two_of_bits (i := x (j - 1)) (j := x (j + 1))
          (by rw [Nat.testBit_and, hprev, hfprev]; rfl)
          (by rw [Nat.testBit_and, hnext, hfnext]; rfl) hne
      have htwo' : two (Nat.land (nbMask (x j)) (free (vm x k))) = true := htwo
      rw [htwo']
      simp

/-- The search succeeds from every state on a Hamiltonian cycle whose last vertex is in `lm`. -/
theorem search_sound {x : ℕ → ℕ} (h : Cyc x) {lm : ℕ} (hlm : lm.testBit (x 33) = true) :
    ∀ (f k : ℕ), k < 34 → search lm f (vm x k) (x k) (k + 1) = true := by
  intro f
  induction f with
  | zero =>
    intro k _
    rfl
  | succ f ih =>
    intro k hk
    rw [search]
    by_cases h34 : k + 1 = 34
    · have h1 := h.adj k hk
      rw [h34, h.x34] at h1
      rw [h34, show Nat.beq 34 34 = true from rfl, cond_true, tb_eq]
      exact h1
    · rw [beq_false_of_ne h34, cond_false, Bool.and_eq_true, List.any_eq_true]
      obtain ⟨hnot, hstep⟩ := step_ok h k (by omega)
      refine ⟨s0free_ok h hlm k (by omega), x (k + 1),
        mem_nb _ (h.lt k) _ (h.lt (k + 1)) (h.adj k hk), ?_⟩
      rw [hnot, hstep]
      exact ih (k + 1) (by omega)

/-- A Hamiltonian cycle read backwards. -/
theorem Cyc.rev {x : ℕ → ℕ} (h : Cyc x) : Cyc (fun i => x (34 - i)) where
  lt := fun i => h.lt _
  x0 := h.x34
  x34 := h.x0
  adj := fun i hi => by
    show (nbMask (x (34 - i))).testBit (x (34 - (i + 1))) = true
    rw [mask_symm _ (h.lt _) _ (h.lt _)]
    have h1 := h.adj (34 - (i + 1)) (by omega)
    rw [show 34 - (i + 1) + 1 = 34 - i by omega] at h1
    exact h1
  inj := fun i j hi hj he => by
    have he' : x (34 - i) = x (34 - j) := he
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · omega
      · rw [hi0, show 34 - 0 = 34 from rfl, h.x34, ← h.x0] at he'
        have := h.inj 0 (34 - j) (by omega) (by omega) he'
        omega
    · by_cases hj0 : j = 0
      · rw [hj0, show 34 - 0 = 34 from rfl, h.x34, ← h.x0] at he'
        have := h.inj (34 - i) 0 (by omega) (by omega) he'
        omega
      · have := h.inj (34 - i) (34 - j) (by omega) (by omega) he'
        omega
  surj := fun v hv => by
    obtain ⟨i, hi, hxi⟩ := h.surj v hv
    by_cases hi0 : i = 0
    · refine ⟨0, by omega, ?_⟩
      show x (34 - 0) = v
      rw [show 34 - 0 = 34 from rfl, h.x34, ← h.x0, ← hi0]
      exact hxi
    · refine ⟨34 - i, by omega, ?_⟩
      show x (34 - (34 - i)) = v
      rw [show 34 - (34 - i) = i by omega]
      exact hxi

/-- No Hamiltonian cycle starts at `S0` with the step to `31`, and none starts with the step
to `28` and ends in `23`. -/
theorem no_cyc_or (x : ℕ → ℕ) (h : Cyc x) (ho : x 1 = 31 ∨ (x 1 = 28 ∧ x 33 = 23)) : False := by
  have hv : vm x 1 = Nat.lor (bit S0) (bit (x 1)) := by
    show Nat.lor (bit (x 0)) (bit (x 1)) = _
    rw [h.x0]
  rcases ho with e1 | ⟨e1, e33⟩
  · have ht := search_sound h (last_adj h) 40 1 (by omega)
    rw [hv, e1] at ht
    exact Bool.false_ne_true (root_a.symm.trans ht)
  · have hlm : (bit 23).testBit (x 33) = true := by
      rw [e33]
      decide
    have ht := search_sound h hlm 40 1 (by omega)
    rw [hv, e1] at ht
    exact Bool.false_ne_true (root_b.symm.trans ht)

/-- No sequence is a Hamiltonian cycle of the graph. -/
theorem no_cyc (x : ℕ → ℕ) (h : Cyc x) : False := by
  have hnb : nb S0 = [23, 28, 31] := by decide
  have h1 : x 1 ∈ nb S0 := by
    have h2 := mem_nb _ (h.lt 0) _ (h.lt 1) (h.adj 0 (by omega))
    rwa [h.x0] at h2
  have h33 : x 33 ∈ nb S0 := mem_nb S0 (by decide) _ (h.lt 33) (last_adj h)
  have hne : x 1 ≠ x 33 := by
    intro he
    have := h.inj 1 33 (by omega) (by omega) he
    omega
  rw [hnb] at h1 h33
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h33
  by_cases hgood : x 1 = 31 ∨ (x 1 = 28 ∧ x 33 = 23)
  · exact no_cyc_or x h hgood
  · refine no_cyc_or _ h.rev ?_
    show x (34 - 1) = 31 ∨ (x (34 - 1) = 28 ∧ x (34 - 33) = 23)
    rw [show (34 : ℕ) - 1 = 33 from rfl, show (34 : ℕ) - 33 = 1 from rfl]
    omega

theorem not_hamiltonian : ¬ G.IsHamiltonian := by
  intro hG
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle (⟨S0, by decide⟩ : Fin 34)
  have hlen : p.length = 34 := by
    have h := hp.length_eq
    rwa [Fintype.card_fin] at h
  have hcyc := hp.isCycle
  have hx0 : (p.getVert 0).val = S0 := by rw [Walk.getVert_zero]
  have hx34 : (p.getVert 34).val = S0 := by
    have h : p.getVert 34 = p.getVert p.length := by rw [hlen]
    rw [h, Walk.getVert_length]
  refine no_cyc (fun i => (p.getVert i).val) ⟨fun i => (p.getVert i).isLt, hx0, hx34,
    fun i hi => p.adj_getVert_succ (by omega), ?_, ?_⟩
  · intro i j hi hj h
    exact hcyc.getVert_injOn' (show i ≤ p.length - 1 by omega)
      (show j ≤ p.length - 1 by omega) (Fin.ext h)
  · intro v hv
    obtain ⟨m, hm, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support ⟨v, hv⟩)
    by_cases h34 : m = 34
    · subst h34
      refine ⟨0, by omega, ?_⟩
      show (p.getVert 0).val = v
      rw [hx0, ← hx34, hm]
    · exact ⟨m, by omega, congrArg Fin.val hm⟩

/-! ### Every vertex-deleted subgraph is Hamiltonian -/

/-- A closed chain `a, l, a` in `G` that goes once through each vertex of `s` and through no
other vertex gives a Hamiltonian cycle of the induced subgraph on `s`. -/
theorem induce_isHamiltonian_of_cons {V : Type*} (G : SimpleGraph V) (s : Set V)
    [DecidableEq s] [Fintype s] (a : V) (l : List V)
    (hchain : (a :: (l ++ [a])).IsChain G.Adj) (hnd : (a :: l).Nodup) (hlen : 2 ≤ l.length)
    (hmem : ∀ x, x ∈ a :: l ↔ x ∈ s) : (G.induce s).IsHamiltonian := by
  intro _
  have hne : a :: l ≠ [] := List.cons_ne_nil a l
  have hsplit : a :: (l ++ [a]) = (a :: l) ++ [a] := rfl
  rw [hsplit, List.isChain_append] at hchain
  obtain ⟨hch, -, hlast⟩ := hchain
  have hclose : G.Adj ((a :: l).getLast hne) ((a :: l).head hne) :=
    hlast _ (List.getLast?_eq_some_getLast hne) a rfl
  obtain ⟨q, hqs⟩ : ∃ q : G.Walk ((a :: l).head hne) ((a :: l).getLast hne),
      q.support = a :: l := ⟨_, Walk.support_ofSupport hne hch⟩
  have hw : ∀ x ∈ q.support, x ∈ s := fun x hx => (hmem x).1 (hqs ▸ hx)
  have hadj : (G.induce s).Adj ⟨(a :: l).getLast hne, hw _ q.end_mem_support⟩
      ⟨(a :: l).head hne, hw _ q.start_mem_support⟩ := induce_adj.2 hclose
  have hq : q.IsPath := by
    rw [Walk.isPath_def, hqs]
    exact hnd
  have hpath : (q.induce s hw).IsPath := by
    apply Walk.IsPath.of_map (f := (Embedding.induce s).toHom)
    rw [Walk.map_induce]
    exact hq
  have hlen' : (q.induce s hw).length = l.length := by
    have h := Walk.length_support (q.induce s hw)
    rw [Walk.support_induce, List.length_attachWith, hqs, List.length_cons] at h
    omega
  refine ⟨_, Walk.cons hadj (q.induce s hw), ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  constructor
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).2 hpath
    · rw [Walk.length_cons, hlen']
      omega
  · intro x
    rw [Walk.support_cons, List.tail_cons]
    apply List.count_eq_one_of_mem ((Walk.isPath_def _).1 hpath)
    rw [Walk.support_induce, List.mem_attachWith, hqs]
    exact (hmem x.1).2 x.2

/-- `cycTbl[v]` is a Hamiltonian cycle of the graph without the vertex `v`. -/
def cycTbl : List (List ℕ) :=
  [[1, 4, 7, 16, 9, 15, 27, 19, 3, 6, 5, 14, 8, 17, 28, 12, 21, 30, 25, 29, 32, 22, 33, 23, 24,
    31, 20, 13, 2, 18, 26, 10, 11],
   [0, 5, 6, 17, 8, 14, 26, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 28, 33, 23, 32, 22, 25,
    30, 21, 12, 3, 19, 27, 11, 10],
   [0, 5, 14, 8, 17, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 31, 32, 23, 33, 22, 25,
    29, 13, 20, 26, 18, 1, 11, 10],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22,
    25, 30, 33, 28, 12, 21, 27, 19],
   [0, 5, 6, 3, 12, 21, 30, 25, 22, 32, 29, 13, 20, 31, 24, 23, 33, 28, 17, 8, 14, 26, 10, 11, 1,
    18, 2, 7, 16, 9, 15, 27, 19],
   [0, 10, 11, 1, 4, 7, 2, 18, 26, 14, 8, 17, 6, 3, 12, 21, 30, 25, 22, 32, 23, 33, 28, 24, 31,
    20, 13, 29, 16, 9, 15, 27, 19],
   [0, 5, 14, 8, 17, 28, 12, 3, 19, 27, 21, 30, 25, 22, 33, 23, 24, 31, 32, 29, 13, 20, 26, 18,
    2, 7, 16, 9, 15, 4, 1, 11, 10],
   [0, 5, 6, 3, 12, 21, 30, 25, 22, 32, 29, 16, 9, 15, 4, 1, 18, 2, 13, 20, 31, 24, 23, 33, 28,
    17, 8, 14, 26, 10, 11, 27, 19],
   [0, 5, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25, 30, 33,
    28, 17, 6, 3, 12, 21, 27, 19],
   [0, 5, 6, 3, 12, 21, 30, 25, 22, 33, 23, 24, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31,
    32, 29, 16, 7, 4, 15, 27, 19],
   [0, 5, 6, 3, 12, 21, 30, 9, 15, 4, 7, 16, 29, 25, 22, 32, 31, 24, 23, 33, 28, 17, 8, 14, 26,
    20, 13, 2, 18, 1, 11, 27, 19],
   [0, 5, 6, 3, 19, 27, 15, 9, 16, 7, 4, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 30,
    21, 12, 28, 17, 8, 14, 26, 10],
   [0, 5, 6, 3, 19, 27, 21, 30, 9, 15, 4, 7, 16, 29, 25, 22, 32, 31, 24, 23, 33, 28, 17, 8, 14,
    26, 20, 13, 2, 18, 1, 11, 10],
   [0, 5, 6, 3, 19, 27, 21, 12, 28, 17, 8, 14, 26, 20, 31, 24, 23, 32, 22, 33, 30, 25, 29, 16, 9,
    15, 4, 7, 2, 18, 1, 11, 10],
   [0, 5, 6, 3, 12, 21, 30, 25, 29, 32, 22, 33, 23, 24, 28, 17, 8, 31, 20, 13, 2, 7, 16, 9, 15,
    4, 1, 18, 26, 10, 11, 27, 19],
   [0, 5, 6, 3, 12, 21, 30, 9, 16, 7, 4, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 28,
    17, 8, 14, 26, 10, 11, 27, 19],
   [0, 5, 6, 3, 19, 27, 21, 12, 28, 17, 8, 14, 26, 20, 13, 29, 25, 22, 32, 31, 24, 23, 33, 30, 9,
    15, 4, 7, 2, 18, 1, 11, 10],
   [0, 5, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 23, 33, 22, 25, 29, 32, 31, 8, 14,
    26, 20, 13, 2, 18, 1, 11, 10],
   [0, 5, 6, 3, 12, 21, 30, 9, 16, 7, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 28, 17, 8, 14,
    26, 10, 11, 1, 4, 15, 27, 19],
   [0, 5, 6, 3, 12, 21, 27, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25,
    30, 33, 28, 17, 8, 14, 26, 10],
   [0, 5, 6, 17, 28, 24, 23, 32, 31, 8, 14, 26, 10, 11, 1, 18, 2, 13, 29, 25, 22, 33, 30, 9, 16,
    7, 4, 15, 27, 21, 12, 3, 19],
   [0, 5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33,
    30, 9, 16, 7, 4, 15, 27, 19],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 23, 32, 29, 25, 30, 9, 16,
    7, 4, 15, 27, 21, 12, 3, 19],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 22, 32, 29, 25, 30, 9, 16,
    7, 4, 15, 27, 21, 12, 3, 19],
   [0, 5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 32, 23,
    33, 22, 25, 30, 21, 27, 19],
   [0, 5, 6, 3, 12, 21, 30, 9, 15, 4, 1, 18, 2, 7, 16, 29, 13, 20, 31, 24, 23, 32, 22, 33, 28,
    17, 8, 14, 26, 10, 11, 27, 19],
   [0, 5, 14, 8, 17, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 23, 33, 22, 25, 29, 32,
    31, 20, 13, 2, 18, 1, 11, 10],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 28, 33, 23,
    32, 22, 25, 30, 21, 12, 3, 19],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 30, 9, 16,
    7, 4, 15, 27, 21, 12, 3, 19],
   [0, 5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 23, 32, 22, 25, 30, 9, 16,
    7, 4, 15, 27, 21, 12, 3, 19],
   [0, 5, 14, 8, 17, 6, 3, 19, 27, 21, 12, 28, 24, 31, 32, 23, 33, 22, 25, 29, 13, 20, 26, 18, 2,
    7, 16, 9, 15, 4, 1, 11, 10],
   [0, 5, 14, 8, 17, 6, 3, 19, 27, 21, 12, 28, 24, 23, 32, 22, 33, 30, 25, 29, 13, 20, 26, 18, 2,
    7, 16, 9, 15, 4, 1, 11, 10],
   [0, 5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23,
    33, 22, 25, 30, 21, 27, 19],
   [0, 5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23,
    32, 22, 25, 30, 21, 27, 19]]

def cycN (v : ℕ) : List ℕ := cycTbl.getD v []

def chainN : List ℕ → Bool
  | a :: b :: l => tb (nbMask a) b && chainN (b :: l)
  | _ => true

/-- `scan t m L`: no vertex of the list `L` is in the mask `m` or occurs twice in `L`, and `m`
together with the vertices of `L` is the mask `t`. -/
def scan (t : ℕ) : ℕ → List ℕ → Bool
  | m, [] => Nat.beq m t
  | m, x :: l => !tb m x && scan t (Nat.lor m (bit x)) l

theorem scan_sound (t : ℕ) : ∀ (L : List ℕ) (m : ℕ), scan t m L = true →
    L.Nodup ∧ (∀ x ∈ L, m.testBit x = false) ∧
      ∀ y, t.testBit y = (m.testBit y || decide (y ∈ L))
  | [], m, h => by
    have hm : m = t := Nat.eq_of_beq_eq_true h
    subst hm
    exact ⟨List.nodup_nil, fun x hx => absurd hx List.not_mem_nil, fun y => by simp⟩
  | x :: l, m, h => by
    rw [scan, Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
    obtain ⟨hx, hrest⟩ := h
    obtain ⟨hnd, hoff, hbits⟩ := scan_sound t l (Nat.lor m (bit x)) hrest
    have hoff' : ∀ y ∈ l, m.testBit y = false ∧ y ≠ x := by
      intro y hy
      have h2 : (m ||| 2 ^ x).testBit y = false := hoff y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow,
        decide_eq_false_iff_not] at h2
      exact ⟨h2.1, fun e => h2.2 e.symm⟩
    refine ⟨List.nodup_cons.2 ⟨fun hmem => (hoff' x hmem).2 rfl, hnd⟩, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with e | hy'
      · rw [e]
        exact hx
      · exact (hoff' y hy').1
    · intro y
      have h2 : t.testBit y = ((m ||| 2 ^ x).testBit y || decide (y ∈ l)) := hbits y
      rw [h2, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hyx : y = x
      · simp [hyx]
      · have hxy : ¬ x = y := fun e => hyx e.symm
        simp [hyx, hxy]

/-- The list is a closed chain through every vertex except `v`, each exactly once. -/
def cycOK (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => chainN (a :: (l ++ [a])) &&
      (Nat.ble 2 l.length && scan (Nat.xor full (bit v)) 0 (a :: l))

theorem cyc_ok : ∀ v < 34, cycOK v (cycN v) = true := by
  decide +kernel

theorem val_ofNat {i : ℕ} (h : i < 34) : (Fin.ofNat 34 i).val = i :=
  Nat.mod_eq_of_lt h

theorem chain_map : ∀ L : List ℕ, (∀ x ∈ L, x < 34) → chainN L = true →
    (L.map (Fin.ofNat 34)).IsChain G.Adj
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: l, hlt, h => by
    rw [chainN, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · show (nbMask (Fin.ofNat 34 a).val).testBit (Fin.ofNat 34 b).val = true
      rw [val_ofNat (hlt a (by simp)), val_ofNat (hlt b (by simp)), ← tb_eq]
      exact h.1
    · have h1 := chain_map (b :: l) (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) h.2
      rwa [List.map_cons] at h1

theorem delete_hamiltonian (v : Fin 34) : (G.induce {w | w ≠ v}).IsHamiltonian := by
  have h := cyc_ok v.val v.isLt
  generalize cycN v.val = L at h
  rcases L with _ | ⟨a, l⟩
  · exact absurd h (by simp [cycOK])
  · simp only [cycOK, Bool.and_eq_true] at h
    obtain ⟨hch, hlen', hscan⟩ := h
    have hlen : 2 ≤ l.length := Nat.le_of_ble_eq_true hlen'
    obtain ⟨hnd, -, hbits⟩ := scan_sound _ _ _ hscan
    -- the list holds exactly the vertices other than `v`
    have hmem : ∀ y, y ∈ a :: l ↔ (y < 34 ∧ y ≠ v.val) := by
      intro y
      have h2 : (full ^^^ 2 ^ v.val).testBit y = ((0 : ℕ).testBit y || decide (y ∈ a :: l)) :=
        hbits y
      rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.zero_testBit, Bool.false_or,
        show full = 2 ^ 34 - 1 from rfl, Nat.testBit_two_pow_sub_one] at h2
      constructor
      · intro hy
        rw [decide_eq_true hy] at h2
        by_cases hy34 : y < 34
        · refine ⟨hy34, fun e => ?_⟩
          rw [decide_eq_true hy34, decide_eq_true e.symm] at h2
          exact Bool.false_ne_true h2
        · exfalso
          have hvy : ¬ v.val = y := by
            have := v.isLt
            omega
          rw [decide_eq_false hy34, decide_eq_false hvy] at h2
          exact Bool.false_ne_true h2
      · rintro ⟨hy34, hyv⟩
        rw [decide_eq_true hy34, decide_eq_false (fun e => hyv e.symm)] at h2
        exact of_decide_eq_true h2.symm
    have hlt : ∀ x ∈ a :: l, x < 34 := fun x hx => ((hmem x).1 hx).1
    have hnev : ∀ x ∈ a :: l, x ≠ v.val := fun x hx => ((hmem x).1 hx).2
    have hlt' : ∀ x ∈ a :: (l ++ [a]), x < 34 := by
      intro x hx
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · exact hlt _ List.mem_cons_self
      · exact hlt _ (List.mem_cons_of_mem _ hx)
      · exact hlt _ List.mem_cons_self
    have hch' := chain_map _ hlt' hch
    rw [List.map_cons, List.map_append, List.map_cons, List.map_nil] at hch'
    refine @induce_isHamiltonian_of_cons _ G {w | w ≠ v} _ _ (Fin.ofNat 34 a)
      (l.map (Fin.ofNat 34)) hch' ?_ ?_ ?_
    · rw [← List.map_cons]
      refine List.Nodup.map_on ?_ hnd
      intro x hx y hy hxy
      have h1 := congrArg Fin.val hxy
      rwa [val_ofNat (hlt x hx), val_ofNat (hlt y hy)] at h1
    · rw [List.length_map]
      exact hlen
    · intro x
      rw [← List.map_cons, List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        show Fin.ofNat 34 i ≠ v
        intro h2
        have h1 := congrArg Fin.val h2
        rw [val_ofNat (hlt i hi)] at h1
        exact hnev i hi h1
      · intro hx
        have hxv : x.val ≠ v.val := fun h1 => hx (Fin.ext h1)
        exact ⟨x.val, (hmem x.val).2 ⟨x.isLt, hxv⟩, Fin.ext (val_ofNat x.isLt)⟩

/-- Tsai's graph is planar and hypohamiltonian. -/
theorem planar_hypohamiltonian :
    ∃ G : SimpleGraph (Fin 34), IsPlanar G ∧ IsHypohamiltonian G :=
  ⟨G, planar, by norm_num, not_hamiltonian, delete_hamiltonian⟩

end Tsai34

theorem OMA.solution : OMA.R_arxiv_2610_21210_R1.H1 :=
  Tsai34.planar_hypohamiltonian
