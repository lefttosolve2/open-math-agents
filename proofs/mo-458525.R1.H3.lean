import OMAReductions.R_mo_458525_R1

/-!
# Injection of Catalan Dyck words into 3-connected planar triangulations

We prove hypothesis `H3` of `mo-458525.R1`: for every `n ≥ 4`, there exists an injection from
`{p : DyckWord // p.semilength = n - 4}` into isomorphism classes of 3-connected planar
triangulations (`3 * n - 6` edges) on `Fin n`.

## Proof architecture
1. **Barycentric stellar subdivision engine (`PlaneState`, `subdivideState`):**
   Maintaining a list of pairwise disjoint positively oriented open triangular faces inside a
   straight-line drawing in `ℝ²`, inserting a new vertex at the barycenter `(p a + p b + p c) / 3`
   of an open triangular face `(a, b, c)` preserves `ThreeConnected`, `HasPlaneDrawing`,
   `edgeSet.ncard = 3 * n - 6`, and all open-triangle disjointness invariants.
2. **Verified integer-coordinate base triangulations:**
   A proven-sound `ℤ`-orientation and 3-connectivity checker certifies seven base triangulations:
   `K4` (4 verts), `H6` (octahedron, 6 verts, 7 bounded faces), `H7` (pentagonal bipyramid, 7 verts,
   9 bounded faces), `H8` (snub disphenoid, 8 verts, 11 bounded faces), `H8b` (hexagonal bipyramid,
   8 verts), `H8t` (triakis tetrahedron, 8 verts), and `H9` (9 verts, 13 bounded faces).
3. **Small cases (`4 ≤ n ≤ 10`):**
   Explicit stellar-subdivision specs of sizes `1, 1, 2, 5, 14, 42, 132` from the verified bases,
   separated pairwise by a computable isomorphism-invariant degree/common-neighbor fingerprint.
4. **Large cases (`n ≥ 11`) via 4-core rigidity and Fuss–Catalan ternary trees:**
   For each `K_4`-free min-degree-`≥ 4` base `B ∈ {H6, H7, H8, H9}` on `v ∈ {6, 7, 8, 9}` vertices
   with `f = 2v - 5` bounded faces, stacking an `f`-tuple of rooted ternary trees of total size
   `n - v` preserves the isomorphism-invariant 4-core `core4(G) = V(B)` (so different bases yield
   pairwise non-isomorphic graphs) and every isomorphism class has size `≤ |Aut(B)|` via a unique
   recursive common-neighbor tree decoder. An elementary `5^m` lower bound on ternary tree counts
   plus finite convolution verification shows the total number of isomorphism classes is at least
   `catalan (n - 4)` for every `n ≥ 11`.
-/

-- Step mo-458525.R1.H3: hypothesis H3 of reduction mo-458525.R1
-- Credit: @josephabickel

namespace OMA.P_mo_458525_R1_H3

open MeasureTheory Set Finset
open OMA.S_mo_458525

abbrev P2 := EuclideanSpace ℝ (Fin 2)

/- ## Section 1: 2D orientation, open triangles, and barycentric stellar subdivision -/

private def orient2 (a b c : P2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def openTri (a b c : P2) : Set P2 :=
  {x : P2 | 0 < orient2 a b x ∧ 0 < orient2 b c x ∧ 0 < orient2 c a x}

private lemma orient2_self_left (a b : P2) : orient2 a b a = 0 := by
  unfold orient2; ring

private lemma orient2_self_right (a b : P2) : orient2 a b b = 0 := by
  unfold orient2; ring

private lemma orient2_swap_12 (a b c : P2) : orient2 b a c = -orient2 a b c := by
  unfold orient2; ring

private lemma orient2_cyclic (a b c : P2) : orient2 b c a = orient2 a b c := by
  unfold orient2; ring

private lemma orient2_cyclic' (a b c : P2) : orient2 c a b = orient2 a b c := by
  unfold orient2; ring

private lemma orient2_comb' {a b u v : P2} {s t : ℝ} (hst : s + t = 1) :
    orient2 a b (s • u + t • v) = s * orient2 a b u + t * orient2 a b v := by
  unfold orient2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : s * u 0 + t * v 0 - a 0 = s * (u 0 - a 0) + t * (v 0 - a 0) := by
    linear_combination a 0 * hst
  have h2 : s * u 1 + t * v 1 - a 1 = s * (u 1 - a 1) + t * (v 1 - a 1) := by
    linear_combination a 1 * hst
  rw [h1, h2]
  ring

private noncomputable def bary (a b c : P2) : P2 :=
  (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c

private lemma orient2_bary (a b c : P2) :
    orient2 a b (bary a b c) = orient2 a b c / 3 ∧
    orient2 b c (bary a b c) = orient2 a b c / 3 ∧
    orient2 c a (bary a b c) = orient2 a b c / 3 := by
  unfold orient2 bary
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by ring, by ring, by ring⟩

private lemma orient2_bary_identities (a b c x : P2) :
    orient2 b c x = orient2 a b x + 3 * orient2 b (bary a b c) x ∧
    orient2 c a x = orient2 a b x + 3 * orient2 (bary a b c) a x ∧
    orient2 a b x = orient2 b c x + 3 * orient2 (bary a b c) b x ∧
    orient2 c a x = orient2 b c x + 3 * orient2 c (bary a b c) x ∧
    orient2 a b x = orient2 c a x + 3 * orient2 a (bary a b c) x ∧
    orient2 b c x = orient2 c a x + 3 * orient2 (bary a b c) c x := by
  unfold orient2 bary
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma bary_mem_openTri {a b c : P2} (hpos : 0 < orient2 a b c) :
    bary a b c ∈ openTri a b c := by
  have hb := orient2_bary a b c
  exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩

private lemma openSegment_bary_subset {a b c : P2} (hpos : 0 < orient2 a b c) :
    openSegment ℝ a (bary a b c) ⊆ openTri a b c ∧
    openSegment ℝ b (bary a b c) ⊆ openTri a b c ∧
    openSegment ℝ c (bary a b c) ⊆ openTri a b c := by
  have hb := orient2_bary a b c
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [orient2_comb' hst, orient2_self_left, hb.1]; nlinarith
    · rw [orient2_comb' hst, orient2_cyclic, hb.2.1]; nlinarith
    · rw [orient2_comb' hst, orient2_self_right, hb.2.2]; nlinarith
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [orient2_comb' hst, orient2_self_right, hb.1]; nlinarith
    · rw [orient2_comb' hst, orient2_self_left, hb.2.1]; nlinarith
    · rw [orient2_comb' hst, orient2_cyclic', hb.2.2]; nlinarith
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [orient2_comb' hst, hb.1]; nlinarith
    · rw [orient2_comb' hst, orient2_self_right, hb.2.1]; nlinarith
    · rw [orient2_comb' hst, orient2_self_left, hb.2.2]; nlinarith

private lemma openTri_sub_subset {a b c : P2} :
    openTri a b (bary a b c) ⊆ openTri a b c ∧
    openTri b c (bary a b c) ⊆ openTri a b c ∧
    openTri c a (bary a b c) ⊆ openTri a b c := by
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨h1, h2, h3⟩
    have hi := orient2_bary_identities a b c x
    exact ⟨h1, by linarith [hi.1], by linarith [hi.2.1]⟩
  · intro x ⟨h1, h2, h3⟩
    have hi := orient2_bary_identities a b c x
    exact ⟨by linarith [hi.2.2.1], h1, by linarith [hi.2.2.2.1]⟩
  · intro x ⟨h1, h2, h3⟩
    have hi := orient2_bary_identities a b c x
    exact ⟨by linarith [hi.2.2.2.2.1], by linarith [hi.2.2.2.2.2], h1⟩

private lemma disjoint_sub_tris (a b c : P2) :
    Disjoint (openTri a b (bary a b c)) (openTri b c (bary a b c)) ∧
    Disjoint (openTri b c (bary a b c)) (openTri c a (bary a b c)) ∧
    Disjoint (openTri c a (bary a b c)) (openTri a b (bary a b c)) := by
  refine ⟨Set.disjoint_left.mpr (fun x h1 h2 => ?_),
          Set.disjoint_left.mpr (fun x h1 h2 => ?_),
          Set.disjoint_left.mpr (fun x h1 h2 => ?_)⟩
  · have := orient2_swap_12 b (bary a b c) x; linarith [h1.2.1, h2.2.2]
  · have := orient2_swap_12 c (bary a b c) x; linarith [h1.2.1, h2.2.2]
  · have := orient2_swap_12 a (bary a b c) x; linarith [h1.2.1, h2.2.2]

private lemma orient2_bary_third (a b c : P2) :
    orient2 b (bary a b c) c = -(orient2 a b c / 3) ∧
    orient2 (bary a b c) a c = -(orient2 a b c / 3) ∧
    orient2 c (bary a b c) a = -(orient2 a b c / 3) ∧
    orient2 (bary a b c) b a = -(orient2 a b c / 3) ∧
    orient2 a (bary a b c) b = -(orient2 a b c / 3) ∧
    orient2 (bary a b c) c b = -(orient2 a b c / 3) := by
  unfold orient2 bary
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma disjoint_bary_seg_subtri {a b c : P2} (hpos : 0 < orient2 a b c) :
    Disjoint (openSegment ℝ a (bary a b c)) (openTri a b (bary a b c)) ∧
    Disjoint (openSegment ℝ b (bary a b c)) (openTri a b (bary a b c)) ∧
    Disjoint (openSegment ℝ c (bary a b c)) (openTri a b (bary a b c)) ∧
    Disjoint (openSegment ℝ a (bary a b c)) (openTri b c (bary a b c)) ∧
    Disjoint (openSegment ℝ b (bary a b c)) (openTri b c (bary a b c)) ∧
    Disjoint (openSegment ℝ c (bary a b c)) (openTri b c (bary a b c)) ∧
    Disjoint (openSegment ℝ a (bary a b c)) (openTri c a (bary a b c)) ∧
    Disjoint (openSegment ℝ b (bary a b c)) (openTri c a (bary a b c)) ∧
    Disjoint (openSegment ℝ c (bary a b c)) (openTri c a (bary a b c)) := by
  have ht := orient2_bary_third a b c
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_,
          Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_,
          Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 (bary a b c) a (s • a + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_right, orient2_self_left]; ring
    linarith [htri.2.2]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 b (bary a b c) (s • b + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have hneg : orient2 b (bary a b c) (s • c + t • bary a b c) < 0 := by
      rw [orient2_comb' hst, orient2_self_right, ht.1]; nlinarith
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have hneg : orient2 c (bary a b c) (s • a + t • bary a b c) < 0 := by
      rw [orient2_comb' hst, orient2_self_right, ht.2.2.1]; nlinarith
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 (bary a b c) b (s • b + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_right, orient2_self_left]; ring
    linarith [htri.2.2]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 c (bary a b c) (s • c + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 a (bary a b c) (s • a + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have hneg : orient2 a (bary a b c) (s • b + t • bary a b c) < 0 := by
      rw [orient2_comb' hst, orient2_self_right, ht.2.2.2.2.1]; nlinarith
    linarith [htri.2.1]
  · rintro _ ⟨s, t, hs, ht', hst, rfl⟩ htri
    have h0 : orient2 (bary a b c) c (s • c + t • bary a b c) = 0 := by
      rw [orient2_comb' hst, orient2_self_right, orient2_self_left]; ring
    linarith [htri.2.2]

private lemma disjoint_bary_segs {a b c : P2} (hpos : 0 < orient2 a b c) :
    Disjoint (openSegment ℝ a (bary a b c)) (openSegment ℝ b (bary a b c)) ∧
    Disjoint (openSegment ℝ b (bary a b c)) (openSegment ℝ c (bary a b c)) ∧
    Disjoint (openSegment ℝ c (bary a b c)) (openSegment ℝ a (bary a b c)) := by
  have ht := orient2_bary_third a b c
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro x ⟨s, t, hs, ht', hst, rfl⟩ ⟨s', t', hs', ht'', hst', heq⟩
    have h1 : 0 < orient2 b (bary a b c) (s • a + t • bary a b c) := by
      have : orient2 b (bary a b c) a = orient2 a b c / 3 := by
        rw [orient2_swap_12, ht.2.2.2.1]; ring
      rw [orient2_comb' hst, orient2_self_right, this]; nlinarith
    have h2 : orient2 b (bary a b c) (s' • b + t' • bary a b c) = 0 := by
      rw [orient2_comb' hst', orient2_self_left, orient2_self_right]; ring
    rw [← heq] at h1; linarith
  · rintro x ⟨s, t, hs, ht', hst, rfl⟩ ⟨s', t', hs', ht'', hst', heq⟩
    have h1 : 0 < orient2 c (bary a b c) (s • b + t • bary a b c) := by
      have : orient2 c (bary a b c) b = orient2 a b c / 3 := by
        rw [orient2_swap_12, ht.2.2.2.2.2]; ring
      rw [orient2_comb' hst, orient2_self_right, this]; nlinarith
    have h2 : orient2 c (bary a b c) (s' • c + t' • bary a b c) = 0 := by
      rw [orient2_comb' hst', orient2_self_left, orient2_self_right]; ring
    rw [← heq] at h1; linarith
  · rintro x ⟨s, t, hs, ht', hst, rfl⟩ ⟨s', t', hs', ht'', hst', heq⟩
    have h1 : 0 < orient2 a (bary a b c) (s • c + t • bary a b c) := by
      have : orient2 a (bary a b c) c = orient2 a b c / 3 := by
        rw [orient2_swap_12, ht.2.1]; ring
      rw [orient2_comb' hst, orient2_self_right, this]; nlinarith
    have h2 : orient2 a (bary a b c) (s' • a + t' • bary a b c) = 0 := by
      rw [orient2_comb' hst', orient2_self_left, orient2_self_right]; ring
    rw [← heq] at h1; linarith

private lemma bary_not_mem_bary_seg {a b c : P2} (hpos : 0 < orient2 a b c) :
    bary a b c ∉ openSegment ℝ a (bary a b c) ∧
    bary a b c ∉ openSegment ℝ b (bary a b c) ∧
    bary a b c ∉ openSegment ℝ c (bary a b c) := by
  have hb := orient2_bary a b c
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t, hs, ht, hst, heq⟩
    have h1 := congrArg (orient2 a b) heq
    rw [orient2_comb' hst, orient2_self_left, hb.1] at h1
    nlinarith
  · rintro ⟨s, t, hs, ht, hst, heq⟩
    have h1 := congrArg (orient2 b c) heq
    rw [orient2_comb' hst, orient2_self_left, hb.2.1] at h1
    nlinarith
  · rintro ⟨s, t, hs, ht, hst, heq⟩
    have h1 := congrArg (orient2 c a) heq
    rw [orient2_comb' hst, orient2_self_left, hb.2.2] at h1
    nlinarith

/-- A 3-connected plane triangulation state on `Fin n` with a list of pairwise disjoint
positively oriented open triangular faces ready for barycentric stellar subdivision. -/
private structure PlaneState (n : ℕ) where
  G : SimpleGraph (Fin n)
  pos : Fin n → P2
  faces : List (Fin n × Fin n × Fin n)
  threeConn : ThreeConnected G
  edgeCard : G.edgeSet.ncard = 3 * n - 6
  pos_inj : Function.Injective pos
  no_vert_on_edge : ∀ a b v, G.Adj a b → pos v ∉ openSegment ℝ (pos a) (pos b)
  edges_disjoint : ∀ a b c d, G.Adj a b → G.Adj c d →
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    Disjoint (openSegment ℝ (pos a) (pos b)) (openSegment ℝ (pos c) (pos d))
  face_valid : ∀ f ∈ faces,
    f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 ∧
    G.Adj f.1 f.2.1 ∧ G.Adj f.2.1 f.2.2 ∧ G.Adj f.2.2 f.1 ∧
    0 < orient2 (pos f.1) (pos f.2.1) (pos f.2.2)
  vert_not_in_face : ∀ f ∈ faces, ∀ v : Fin n,
    pos v ∉ openTri (pos f.1) (pos f.2.1) (pos f.2.2)
  edge_disjoint_face : ∀ f ∈ faces, ∀ u w : Fin n, G.Adj u w →
    Disjoint (openSegment ℝ (pos u) (pos w)) (openTri (pos f.1) (pos f.2.1) (pos f.2.2))
  faces_disjoint : faces.Pairwise (fun f₁ f₂ =>
    Disjoint (openTri (pos f₁.1) (pos f₁.2.1) (pos f₁.2.2))
      (openTri (pos f₂.1) (pos f₂.2.1) (pos f₂.2.2)))

private lemma planeState_hasPlaneDrawing {n : ℕ} (S : PlaneState n) :
    HasPlaneDrawing S.G :=
  ⟨⟨S.pos, S.pos_inj⟩, S.no_vert_on_edge, S.edges_disjoint⟩

/-- Pure graph operation: add a new vertex `Fin.last n` adjacent to `a, b, c`. -/
private def addStarGraph {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    match Fin.lastCases none some u, Fin.lastCases none some v with
    | some u', some v' => G.Adj u' v'
    | none, some v' => v' = a ∨ v' = b ∨ v' = c
    | some u', none => u' = a ∨ u' = b ∨ u' = c
    | none, none => False
  symm := ⟨fun u v h => by
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => simp [Fin.lastCases_last] at h ⊢
      | cast v' => simp [Fin.lastCases_last, Fin.lastCases_castSucc] at h ⊢; exact h
    | cast u' =>
      induction v using Fin.lastCases with
      | last => simp [Fin.lastCases_last, Fin.lastCases_castSucc] at h ⊢; exact h
      | cast v' => simp [Fin.lastCases_castSucc] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u => by
    induction u using Fin.lastCases with
    | last => simp [Fin.lastCases_last]
    | cast u' => simp [Fin.lastCases_castSucc]⟩

private lemma addStarGraph_adj_cast {n : ℕ} (G : SimpleGraph (Fin n)) (a b c u v : Fin n) :
    (addStarGraph G a b c).Adj u.castSucc v.castSucc ↔ G.Adj u v := by
  simp [addStarGraph]

private lemma addStarGraph_adj_last_right {n : ℕ} (G : SimpleGraph (Fin n)) (a b c u : Fin n) :
    (addStarGraph G a b c).Adj u.castSucc (Fin.last n) ↔ u = a ∨ u = b ∨ u = c := by
  simp [addStarGraph]

private lemma addStarGraph_adj_last_left {n : ℕ} (G : SimpleGraph (Fin n)) (a b c v : Fin n) :
    (addStarGraph G a b c).Adj (Fin.last n) v.castSucc ↔ v = a ∨ v = b ∨ v = c := by
  simp [addStarGraph]

private lemma addStarGraph_adj_last_last {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    ¬ (addStarGraph G a b c).Adj (Fin.last n) (Fin.last n) := by
  simp [addStarGraph]

private lemma addStarGraph_threeConnected {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (h3 : ThreeConnected G) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ThreeConnected (addStarGraph G a b c) := by
  refine ⟨by omega, fun U hU => ?_⟩
  let U0 : Finset (Fin n) := Finset.univ.filter (fun u => u.castSucc ∈ U)
  have hU0_le : U0.card ≤ U.card := by
    calc U0.card = (U0.image Fin.castSucc).card := (Finset.card_image_of_injective _ (Fin.castSucc_injective n)).symm
      _ ≤ U.card := Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2)
  have hconn0 : (G.induce (U0 : Set (Fin n))ᶜ).Connected := h3.2 U0 (lt_of_le_of_lt hU0_le hU)
  -- Helper: lift reachability from G.induce U0ᶜ to (addStarGraph G a b c).induce Uᶜ
  have hlift : ∀ u v : Fin n, (hu : u.castSucc ∉ U) → (hv : v.castSucc ∉ U) →
      ((addStarGraph G a b c).induce (U : Set (Fin (n + 1)))ᶜ).Reachable
        ⟨u.castSucc, hu⟩ ⟨v.castSucc, hv⟩ := by
    intro u v hu hv
    have hu0 : u ∉ U0 := fun h => hu (Finset.mem_filter.mp h).2
    have hv0 : v ∉ U0 := fun h => hv (Finset.mem_filter.mp h).2
    obtain ⟨w⟩ := hconn0 ⟨u, hu0⟩ ⟨v, hv0⟩
    let fhom : (G.induce (U0 : Set (Fin n))ᶜ) →g
        ((addStarGraph G a b c).induce (U : Set (Fin (n + 1)))ᶜ) :=
      { toFun := fun x => ⟨x.1.castSucc, fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        map_rel' := fun {x y} hxy => by simpa [addStarGraph_adj_cast] using hxy }
    exact ⟨w.map fhom⟩
  -- Prove nonemptiness and pairwise reachability
  have hnonemp0 : Nonempty {x : Fin n // x ∈ (U0 : Set (Fin n))ᶜ} := hconn0.nonempty
  obtain ⟨⟨u₀, hu₀⟩⟩ := hnonemp0
  have hu₀' : u₀.castSucc ∉ U := fun h => hu₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine SimpleGraph.Connected.mk (nonempty := ⟨⟨u₀.castSucc, hu₀'⟩⟩) ?_
  intro ⟨x, hx⟩ ⟨y, hy⟩
  -- It suffices to show every vertex is reachable from ⟨u₀.castSucc, hu₀'⟩
  have hreach_base : ∀ z : Fin (n + 1), (hz : z ∉ U) →
      ((addStarGraph G a b c).induce (U : Set (Fin (n + 1)))ᶜ).Reachable
        ⟨u₀.castSucc, hu₀'⟩ ⟨z, hz⟩ := by
    intro z hz
    induction z using Fin.lastCases with
    | cast z' => exact hlift u₀ z' hu₀' hz
    | last =>
      -- At least one of a, b, c is not in U since U.card < 3
      have hex : ∃ w : Fin n, (w = a ∨ w = b ∨ w = c) ∧ w.castSucc ∉ U := by
        by_contra hall
        push Not at hall
        have hsub : ({a.castSucc, b.castSucc, c.castSucc} : Finset (Fin (n + 1))) ⊆ U := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hall a (Or.inl rfl)
          · exact hall b (Or.inr (Or.inl rfl))
          · exact hall c (Or.inr (Or.inr rfl))
        have hcard3 : ({a.castSucc, b.castSucc, c.castSucc} : Finset (Fin (n + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbc]
          · simp [hab, hca.symm]
        have := Finset.card_le_card hsub
        omega
      obtain ⟨w, hw, hwU⟩ := hex
      have h1 := hlift u₀ w hu₀' hwU
      have hadj : ((addStarGraph G a b c).induce (U : Set (Fin (n + 1)))ᶜ).Adj
          ⟨w.castSucc, hwU⟩ ⟨Fin.last n, hz⟩ := by
        simpa [addStarGraph_adj_last_right] using hw
      exact h1.trans hadj.reachable
  exact (hreach_base x hx).symm.trans (hreach_base y hy)

private lemma addStarGraph_edgeCard {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hcard : G.edgeSet.ncard = 3 * n - 6) (hn : 2 ≤ n) :
    (addStarGraph G a b c).edgeSet.ncard = 3 * (n + 1) - 6 := by
  let oldE : Set (Sym2 (Fin (n + 1))) := Sym2.map Fin.castSucc '' G.edgeSet
  let newE : Set (Sym2 (Fin (n + 1))) :=
    {s(a.castSucc, Fin.last n), s(b.castSucc, Fin.last n), s(c.castSucc, Fin.last n)}
  have hEq : (addStarGraph G a b c).edgeSet = oldE ∪ newE := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, oldE, newE, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last =>
          simp only [addStarGraph_adj_last_last, false_iff, not_or]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro ⟨e', _, he⟩
            induction e' using Sym2.ind with
            | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at he
              rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Fin.castSucc_ne_last _ h1).elim
          · simp [(Fin.castSucc_ne_last _).symm]
          · simp [(Fin.castSucc_ne_last _).symm]
          · simp [(Fin.castSucc_ne_last _).symm]
        | cast v' =>
          rw [addStarGraph_adj_last_left]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl (Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Sym2.eq_swap)))
          · rintro (⟨e', _, he⟩ | h | h | h)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at he
                rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (Fin.castSucc_ne_last _ h1).elim
                · exact (Fin.castSucc_ne_last _ h2).elim
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (Fin.castSucc_ne_last _ h1.symm).elim
              · exact Or.inl (Fin.castSucc_inj.mp h2)
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (Fin.castSucc_ne_last _ h1.symm).elim
              · exact Or.inr (Or.inl (Fin.castSucc_inj.mp h2))
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (Fin.castSucc_ne_last _ h1.symm).elim
              · exact Or.inr (Or.inr (Fin.castSucc_inj.mp h2))
      | cast u' =>
        induction v using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (⟨e', _, he⟩ | h | h | h)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at he
                rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact (Fin.castSucc_ne_last _ h2).elim
                · exact (Fin.castSucc_ne_last _ h1).elim
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl (Fin.castSucc_inj.mp h1)
              · exact (Fin.castSucc_ne_last _ h2.symm).elim
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inl (Fin.castSucc_inj.mp h1))
              · exact (Fin.castSucc_ne_last _ h2.symm).elim
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inr (Fin.castSucc_inj.mp h1))
              · exact (Fin.castSucc_ne_last _ h2.symm).elim
        | cast v' =>
          rw [addStarGraph_adj_cast]
          constructor
          · intro huv; exact Or.inl ⟨s(u', v'), huv, rfl⟩
          · rintro (⟨e', he', he⟩ | h | h | h)
            · induction e' using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Fin.castSucc_inj] at he
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · simp [Fin.castSucc_ne_last] at h
            · simp [Fin.castSucc_ne_last] at h
            · simp [Fin.castSucc_ne_last] at h
  have hdisj : Disjoint oldE newE := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', _, rfl⟩ hnew
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [newE, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.map_mk,
        Sym2.eq_iff, Fin.castSucc_ne_last, and_false, false_and, or_self] at hnew
  have hold_card : oldE.ncard = G.edgeSet.ncard :=
    Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective (Fin.castSucc_injective n))
  have hnew_card : newE.ncard = 3 := by
    dsimp only [newE]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hbc, Fin.castSucc_ne_last]
    · simp [hab, hca.symm, Fin.castSucc_ne_last]
  rw [hEq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hold_card, hnew_card, hcard]
  omega

/-- Cast a face triple from `Fin n` to `Fin (n + 1)`. -/
private def castFace {n : ℕ} (f : Fin n × Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
  (f.1.castSucc, f.2.1.castSucc, f.2.2.castSucc)

/-- Stellar subdivision of face `idx` of a `PlaneState n`, producing `PlaneState (n + 1)`.
The 3 new subfaces are placed at the END of the face list (matching our small-`n` ops)
or at the HEAD via `subdivideHead`. -/
private noncomputable def subdivideState {n : ℕ} (S : PlaneState n) (idx : ℕ)
    (hidx : idx < S.faces.length) : PlaneState (n + 1) := by
  let f := S.faces[idx]
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  have hf_mem : f ∈ S.faces := List.getElem_mem hidx
  have hfv := S.face_valid f hf_mem
  have hab : a ≠ b := hfv.1
  have hbc : b ≠ c := hfv.2.1
  have hca : c ≠ a := hfv.2.2.1
  have hadj_ab : S.G.Adj a b := hfv.2.2.2.1
  have hadj_bc : S.G.Adj b c := hfv.2.2.2.2.1
  have hadj_ca : S.G.Adj c a := hfv.2.2.2.2.2.1
  have hori : 0 < orient2 (S.pos a) (S.pos b) (S.pos c) := hfv.2.2.2.2.2.2
  let w : P2 := bary (S.pos a) (S.pos b) (S.pos c)
  let pos' : Fin (n + 1) → P2 := Fin.lastCases w S.pos
  have hpos'_cast : ∀ u : Fin n, pos' u.castSucc = S.pos u := fun u => by simp [pos']
  have hpos'_last : pos' (Fin.last n) = w := by simp [pos']
  have hw_in : w ∈ openTri (S.pos a) (S.pos b) (S.pos c) := bary_mem_openTri hori
  have hpos'_inj : Function.Injective pos' := by
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v' =>
        rw [hpos'_last, hpos'_cast] at huv
        exact absurd (huv ▸ hw_in) (S.vert_not_in_face f hf_mem v')
    | cast u' =>
      induction v using Fin.lastCases with
      | last =>
        rw [hpos'_cast, hpos'_last] at huv
        exact absurd (huv.symm ▸ hw_in) (S.vert_not_in_face f hf_mem u')
      | cast v' =>
        rw [hpos'_cast, hpos'_cast] at huv
        exact congrArg Fin.castSucc (S.pos_inj huv)
  have hseg_sub := openSegment_bary_subset hori
  have htri_sub := openTri_sub_subset (a := S.pos a) (b := S.pos b) (c := S.pos c)
  have hsub_disj := disjoint_sub_tris (S.pos a) (S.pos b) (S.pos c)
  have hseg_tri := disjoint_bary_seg_subtri hori
  have hseg_seg := disjoint_bary_segs hori
  have hb_not_seg := bary_not_mem_bary_seg hori
  -- Helper: openSegment of any new edge (u.castSucc, last) is ⊆ openTri f
  have hnew_seg_sub : ∀ u : Fin n, (u = a ∨ u = b ∨ u = c) →
      openSegment ℝ (S.pos u) w ⊆ openTri (S.pos a) (S.pos b) (S.pos c) := by
    rintro u (rfl | rfl | rfl)
    · exact hseg_sub.1
    · exact hseg_sub.2.1
    · exact hseg_sub.2.2
  have hnew_seg_no_last : ∀ u : Fin n, (u = a ∨ u = b ∨ u = c) →
      w ∉ openSegment ℝ (S.pos u) w := by
    rintro u (rfl | rfl | rfl)
    · exact hb_not_seg.1
    · exact hb_not_seg.2.1
    · exact hb_not_seg.2.2
  -- Helper: any remaining old face is disjoint from openTri f
  have hrem_disj : ∀ g ∈ S.faces.eraseIdx idx,
      Disjoint (openTri (S.pos g.1) (S.pos g.2.1) (S.pos g.2.2))
        (openTri (S.pos a) (S.pos b) (S.pos c)) := by
    intro g hg
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hg
    have hlen := List.length_eraseIdx_of_lt hidx
    by_cases hji : j < idx
    · rw [List.getElem_eraseIdx_of_lt (by omega) hji] at hj_eq
      rw [← hj_eq]
      exact List.pairwise_iff_getElem.mp S.faces_disjoint j idx (by omega) hidx hji
    · rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)] at hj_eq
      rw [← hj_eq]
      exact (List.pairwise_iff_getElem.mp S.faces_disjoint idx (j + 1) hidx (by omega) (by omega)).symm
  let newFaces : List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    (S.faces.eraseIdx idx).map castFace ++
      [(a.castSucc, b.castSucc, Fin.last n),
       (b.castSucc, c.castSucc, Fin.last n),
       (c.castSucc, a.castSucc, Fin.last n)]
  refine
    { G := addStarGraph S.G a b c
      pos := pos'
      faces := newFaces
      threeConn := addStarGraph_threeConnected S.threeConn hab hbc hca
      edgeCard := addStarGraph_edgeCard hab hbc hca S.edgeCard (by have := S.threeConn.1; omega)
      pos_inj := hpos'_inj
      no_vert_on_edge := ?_
      edges_disjoint := ?_
      face_valid := ?_
      vert_not_in_face := ?_
      edge_disjoint_face := ?_
      faces_disjoint := ?_ }
  · -- no_vert_on_edge
    intro u v z huv hz
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
      | cast v' =>
        rw [addStarGraph_adj_last_left] at huv
        rw [hpos'_last, hpos'_cast, openSegment_symm] at hz
        induction z using Fin.lastCases with
        | last => rw [hpos'_last] at hz; exact hnew_seg_no_last v' huv hz
        | cast z' =>
          rw [hpos'_cast] at hz
          exact S.vert_not_in_face f hf_mem z' (hnew_seg_sub v' huv hz)
    | cast u' =>
      induction v using Fin.lastCases with
      | last =>
        rw [addStarGraph_adj_last_right] at huv
        rw [hpos'_cast, hpos'_last] at hz
        induction z using Fin.lastCases with
        | last => rw [hpos'_last] at hz; exact hnew_seg_no_last u' huv hz
        | cast z' =>
          rw [hpos'_cast] at hz
          exact S.vert_not_in_face f hf_mem z' (hnew_seg_sub u' huv hz)
      | cast v' =>
        rw [addStarGraph_adj_cast] at huv
        rw [hpos'_cast, hpos'_cast] at hz
        induction z using Fin.lastCases with
        | last =>
          rw [hpos'_last] at hz
          exact Set.disjoint_left.mp (S.edge_disjoint_face f hf_mem u' v' huv) hz hw_in
        | cast z' =>
          rw [hpos'_cast] at hz
          exact S.no_vert_on_edge u' v' z' huv hz
  · -- edges_disjoint
    intro u v x y huv hxy hne
    -- Handle cases by whether endpoints are cast or last
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
      | cast v' =>
        rw [addStarGraph_adj_last_left] at huv
        rw [hpos'_last, hpos'_cast, openSegment_symm]
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => exact (addStarGraph_adj_last_last _ _ _ _ hxy).elim
          | cast y' =>
            rw [addStarGraph_adj_last_left] at hxy
            rw [hpos'_last, hpos'_cast, openSegment_symm ℝ w (S.pos y')]
            have hvy : v' ≠ y' := fun h => hne (Or.inl ⟨rfl, congrArg Fin.castSucc h⟩)
            rcases huv with rfl | rfl | rfl <;> rcases hxy with rfl | rfl | rfl
            · exact (hvy rfl).elim
            · exact hseg_seg.1
            · exact hseg_seg.2.2.symm
            · exact hseg_seg.1.symm
            · exact (hvy rfl).elim
            · exact hseg_seg.2.1
            · exact hseg_seg.2.2
            · exact hseg_seg.2.1.symm
            · exact (hvy rfl).elim
        | cast x' =>
          induction y using Fin.lastCases with
          | last =>
            rw [addStarGraph_adj_last_right] at hxy
            rw [hpos'_cast, hpos'_last]
            have hvx : v' ≠ x' := fun h => hne (Or.inr ⟨rfl, congrArg Fin.castSucc h⟩)
            rcases huv with rfl | rfl | rfl <;> rcases hxy with rfl | rfl | rfl
            · exact (hvx rfl).elim
            · exact hseg_seg.1
            · exact hseg_seg.2.2.symm
            · exact hseg_seg.1.symm
            · exact (hvx rfl).elim
            · exact hseg_seg.2.1
            · exact hseg_seg.2.2
            · exact hseg_seg.2.1.symm
            · exact (hvx rfl).elim
          | cast y' =>
            rw [addStarGraph_adj_cast] at hxy
            rw [hpos'_cast, hpos'_cast]
            exact ((S.edge_disjoint_face f hf_mem x' y' hxy).mono_right (hnew_seg_sub v' huv)).symm
    | cast u' =>
      induction v using Fin.lastCases with
      | last =>
        rw [addStarGraph_adj_last_right] at huv
        rw [hpos'_cast, hpos'_last]
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => exact (addStarGraph_adj_last_last _ _ _ _ hxy).elim
          | cast y' =>
            rw [addStarGraph_adj_last_left] at hxy
            rw [hpos'_last, hpos'_cast, openSegment_symm ℝ w (S.pos y')]
            have huy : u' ≠ y' := fun h => hne (Or.inr ⟨congrArg Fin.castSucc h, rfl⟩)
            rcases huv with rfl | rfl | rfl <;> rcases hxy with rfl | rfl | rfl
            · exact (huy rfl).elim
            · exact hseg_seg.1
            · exact hseg_seg.2.2.symm
            · exact hseg_seg.1.symm
            · exact (huy rfl).elim
            · exact hseg_seg.2.1
            · exact hseg_seg.2.2
            · exact hseg_seg.2.1.symm
            · exact (huy rfl).elim
        | cast x' =>
          induction y using Fin.lastCases with
          | last =>
            rw [addStarGraph_adj_last_right] at hxy
            rw [hpos'_cast, hpos'_last]
            have hux : u' ≠ x' := fun h => hne (Or.inl ⟨congrArg Fin.castSucc h, rfl⟩)
            rcases huv with rfl | rfl | rfl <;> rcases hxy with rfl | rfl | rfl
            · exact (hux rfl).elim
            · exact hseg_seg.1
            · exact hseg_seg.2.2.symm
            · exact hseg_seg.1.symm
            · exact (hux rfl).elim
            · exact hseg_seg.2.1
            · exact hseg_seg.2.2
            · exact hseg_seg.2.1.symm
            · exact (hux rfl).elim
          | cast y' =>
            rw [addStarGraph_adj_cast] at hxy
            rw [hpos'_cast, hpos'_cast]
            exact ((S.edge_disjoint_face f hf_mem x' y' hxy).mono_right (hnew_seg_sub u' huv)).symm
      | cast v' =>
        rw [addStarGraph_adj_cast] at huv
        rw [hpos'_cast, hpos'_cast]
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => exact (addStarGraph_adj_last_last _ _ _ _ hxy).elim
          | cast y' =>
            rw [addStarGraph_adj_last_left] at hxy
            rw [hpos'_last, hpos'_cast, openSegment_symm ℝ w (S.pos y')]
            exact (S.edge_disjoint_face f hf_mem u' v' huv).mono_right (hnew_seg_sub y' hxy)
        | cast x' =>
          induction y using Fin.lastCases with
          | last =>
            rw [addStarGraph_adj_last_right] at hxy
            rw [hpos'_cast, hpos'_last]
            exact (S.edge_disjoint_face f hf_mem u' v' huv).mono_right (hnew_seg_sub x' hxy)
          | cast y' =>
            rw [addStarGraph_adj_cast] at hxy
            rw [hpos'_cast, hpos'_cast]
            refine S.edges_disjoint u' v' x' y' huv hxy ?_
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hne (Or.inl ⟨rfl, rfl⟩)
            · exact hne (Or.inr ⟨rfl, rfl⟩)
  · -- face_valid
    intro g hg
    simp only [newFaces, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl | rfl | rfl
    · have hg0v := S.face_valid g0 (List.mem_of_mem_eraseIdx hg0)
      refine ⟨fun h => hg0v.1 (Fin.castSucc_inj.mp h),
              fun h => hg0v.2.1 (Fin.castSucc_inj.mp h),
              fun h => hg0v.2.2.1 (Fin.castSucc_inj.mp h),
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hg0v.2.2.2.1,
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hg0v.2.2.2.2.1,
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hg0v.2.2.2.2.2.1, ?_⟩
      simpa [castFace, hpos'_cast] using hg0v.2.2.2.2.2.2
    · refine ⟨fun h => hab (Fin.castSucc_inj.mp h), Fin.castSucc_ne_last b, (Fin.castSucc_ne_last a).symm,
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hadj_ab,
              (addStarGraph_adj_last_right _ _ _ _ _).mpr (Or.inr (Or.inl rfl)),
              (addStarGraph_adj_last_left _ _ _ _ _).mpr (Or.inl rfl), ?_⟩
      rw [hpos'_cast, hpos'_cast, hpos'_last, (orient2_bary _ _ _).1]; linarith
    · refine ⟨fun h => hbc (Fin.castSucc_inj.mp h), Fin.castSucc_ne_last c, (Fin.castSucc_ne_last b).symm,
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hadj_bc,
              (addStarGraph_adj_last_right _ _ _ _ _).mpr (Or.inr (Or.inr rfl)),
              (addStarGraph_adj_last_left _ _ _ _ _).mpr (Or.inr (Or.inl rfl)), ?_⟩
      rw [hpos'_cast, hpos'_cast, hpos'_last, (orient2_bary _ _ _).2.1]; linarith
    · refine ⟨fun h => hca (Fin.castSucc_inj.mp h), Fin.castSucc_ne_last a, (Fin.castSucc_ne_last c).symm,
              (addStarGraph_adj_cast _ _ _ _ _ _).mpr hadj_ca,
              (addStarGraph_adj_last_right _ _ _ _ _).mpr (Or.inl rfl),
              (addStarGraph_adj_last_left _ _ _ _ _).mpr (Or.inr (Or.inr rfl)), ?_⟩
      rw [hpos'_cast, hpos'_cast, hpos'_last, (orient2_bary _ _ _).2.2]; linarith
  · -- vert_not_in_face
    intro g hg z hz
    simp only [newFaces, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl | rfl | rfl
    · simp only [castFace, hpos'_cast] at hz
      induction z using Fin.lastCases with
      | last =>
        rw [hpos'_last] at hz
        exact Set.disjoint_left.mp (hrem_disj g0 hg0) hz hw_in
      | cast z' =>
        rw [hpos'_cast] at hz
        exact S.vert_not_in_face g0 (List.mem_of_mem_eraseIdx hg0) z' hz
    · simp only [hpos'_cast, hpos'_last] at hz
      induction z using Fin.lastCases with
      | last => rw [hpos'_last] at hz; have := hz.2.1; rw [orient2_self_right] at this; linarith
      | cast z' => rw [hpos'_cast] at hz; exact S.vert_not_in_face f hf_mem z' (htri_sub.1 hz)
    · simp only [hpos'_cast, hpos'_last] at hz
      induction z using Fin.lastCases with
      | last => rw [hpos'_last] at hz; have := hz.2.1; rw [orient2_self_right] at this; linarith
      | cast z' => rw [hpos'_cast] at hz; exact S.vert_not_in_face f hf_mem z' (htri_sub.2.1 hz)
    · simp only [hpos'_cast, hpos'_last] at hz
      induction z using Fin.lastCases with
      | last => rw [hpos'_last] at hz; have := hz.2.1; rw [orient2_self_right] at this; linarith
      | cast z' => rw [hpos'_cast] at hz; exact S.vert_not_in_face f hf_mem z' (htri_sub.2.2 hz)
  · -- edge_disjoint_face
    intro g hg u v huv
    simp only [newFaces, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    -- Helper: new edges disjoint from sub-tris and from rem faces
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl | rfl | rfl
    · simp only [castFace, hpos'_cast]
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
        | cast v' =>
          rw [addStarGraph_adj_last_left] at huv
          rw [hpos'_last, hpos'_cast, openSegment_symm]
          exact ((hrem_disj g0 hg0).mono_right (hnew_seg_sub v' huv)).symm
      | cast u' =>
        induction v using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right] at huv
          rw [hpos'_cast, hpos'_last]
          exact ((hrem_disj g0 hg0).mono_right (hnew_seg_sub u' huv)).symm
        | cast v' =>
          rw [addStarGraph_adj_cast] at huv
          rw [hpos'_cast, hpos'_cast]
          exact S.edge_disjoint_face g0 (List.mem_of_mem_eraseIdx hg0) u' v' huv
    · simp only [hpos'_cast, hpos'_last]
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
        | cast v' =>
          rw [addStarGraph_adj_last_left] at huv
          rw [hpos'_last, hpos'_cast, openSegment_symm]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.1
          · exact hseg_tri.2.1
          · exact hseg_tri.2.2.1
      | cast u' =>
        induction v using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right] at huv
          rw [hpos'_cast, hpos'_last]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.1
          · exact hseg_tri.2.1
          · exact hseg_tri.2.2.1
        | cast v' =>
          rw [addStarGraph_adj_cast] at huv
          rw [hpos'_cast, hpos'_cast]
          exact (S.edge_disjoint_face f hf_mem u' v' huv).mono_right htri_sub.1
    · simp only [hpos'_cast, hpos'_last]
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
        | cast v' =>
          rw [addStarGraph_adj_last_left] at huv
          rw [hpos'_last, hpos'_cast, openSegment_symm]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.2.2.2.1
          · exact hseg_tri.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.1
      | cast u' =>
        induction v using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right] at huv
          rw [hpos'_cast, hpos'_last]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.2.2.2.1
          · exact hseg_tri.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.1
        | cast v' =>
          rw [addStarGraph_adj_cast] at huv
          rw [hpos'_cast, hpos'_cast]
          exact (S.edge_disjoint_face f hf_mem u' v' huv).mono_right htri_sub.2.1
    · simp only [hpos'_cast, hpos'_last]
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => exact (addStarGraph_adj_last_last _ _ _ _ huv).elim
        | cast v' =>
          rw [addStarGraph_adj_last_left] at huv
          rw [hpos'_last, hpos'_cast, openSegment_symm]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.2.2.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.2.2.2
      | cast u' =>
        induction v using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right] at huv
          rw [hpos'_cast, hpos'_last]
          rcases huv with rfl | rfl | rfl
          · exact hseg_tri.2.2.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.2.2.1
          · exact hseg_tri.2.2.2.2.2.2.2.2
        | cast v' =>
          rw [addStarGraph_adj_cast] at huv
          rw [hpos'_cast, hpos'_cast]
          exact (S.edge_disjoint_face f hf_mem u' v' huv).mono_right htri_sub.2.2
  · -- faces_disjoint
    dsimp only [newFaces]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (S.faces_disjoint.sublist (List.eraseIdx_sublist _ _)).imp (fun {f₁ f₂} h => ?_)
      simpa [castFace, hpos'_cast] using h
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true,
        hpos'_cast, hpos'_last]
      exact ⟨⟨hsub_disj.1, hsub_disj.2.2.symm⟩, hsub_disj.2.1⟩
    · intro g₁ hg₁ g₂ hg₂
      rcases List.mem_map.mp hg₁ with ⟨g0, hg0, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl | rfl <;> simp only [castFace, hpos'_cast, hpos'_last]
      · exact (hrem_disj g0 hg0).mono_right htri_sub.1
      · exact (hrem_disj g0 hg0).mono_right htri_sub.2.1
      · exact (hrem_disj g0 hg0).mono_right htri_sub.2.2

/-- Drop the head face of a `PlaneState` (keeping all vertices, edges, and remaining faces). -/
private def dropHeadFace {n : ℕ} (S : PlaneState n) : PlaneState n where
  G := S.G
  pos := S.pos
  faces := S.faces.tail
  threeConn := S.threeConn
  edgeCard := S.edgeCard
  pos_inj := S.pos_inj
  no_vert_on_edge := S.no_vert_on_edge
  edges_disjoint := S.edges_disjoint
  face_valid := fun f hf => S.face_valid f (List.mem_of_mem_tail hf)
  vert_not_in_face := fun f hf => S.vert_not_in_face f (List.mem_of_mem_tail hf)
  edge_disjoint_face := fun f hf => S.edge_disjoint_face f (List.mem_of_mem_tail hf)
  faces_disjoint := S.faces_disjoint.sublist (List.tail_sublist _)

/-- Subdivide the head face and put the 3 new subfaces at the HEAD (for `TTree` recursion). -/
private noncomputable def subdivideHead {n : ℕ} (S : PlaneState n) (hne : 0 < S.faces.length) :
    PlaneState (n + 1) := by
  let S' := subdivideState S 0 hne
  let f := S.faces[0]
  let rem := (S.faces.eraseIdx 0).map castFace
  let tri3 : List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    [(f.1.castSucc, f.2.1.castSucc, Fin.last n),
     (f.2.1.castSucc, f.2.2.castSucc, Fin.last n),
     (f.2.2.castSucc, f.1.castSucc, Fin.last n)]
  have hS'_faces : S'.faces = rem ++ tri3 := rfl
  refine
    { G := S'.G
      pos := S'.pos
      faces := tri3 ++ rem
      threeConn := S'.threeConn
      edgeCard := S'.edgeCard
      pos_inj := S'.pos_inj
      no_vert_on_edge := S'.no_vert_on_edge
      edges_disjoint := S'.edges_disjoint
      face_valid := fun g hg => S'.face_valid g (by
        rw [hS'_faces, List.mem_append]; rw [List.mem_append] at hg; exact hg.symm)
      vert_not_in_face := fun g hg => S'.vert_not_in_face g (by
        rw [hS'_faces, List.mem_append]; rw [List.mem_append] at hg; exact hg.symm)
      edge_disjoint_face := fun g hg => S'.edge_disjoint_face g (by
        rw [hS'_faces, List.mem_append]; rw [List.mem_append] at hg; exact hg.symm)
      faces_disjoint := ?_ }
  have hp := S'.faces_disjoint
  rw [hS'_faces, List.pairwise_append] at hp
  rw [List.pairwise_append]
  exact ⟨hp.2.1, hp.1, fun a ha b hb => (hp.2.2 b hb a ha).symm⟩

/- ## Section 2: Verified integer-coordinate base checker and the 7 base triangulations -/

private structure BaseSpec (v : ℕ) where
  edges : List (Fin v × Fin v)
  faces : List (Fin v × Fin v × Fin v)
  pts : Fin v → ℤ × ℤ

private def toP2 (p : ℤ × ℤ) : P2 := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

private def orientZ (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def dotZ (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.1 - p.1) + (q.2 - p.2) * (r.2 - p.2)

private lemma orient2_toP2 (p q r : ℤ × ℤ) :
    orient2 (toP2 p) (toP2 q) (toP2 r) = (orientZ p q r : ℝ) := by
  unfold orient2 toP2 orientZ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul]

private def baseAdj {v : ℕ} (B : BaseSpec v) (x y : Fin v) : Bool :=
  B.edges.any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

private def reachStep {v : ℕ} (adj : Fin v → Fin v → Bool) (a b : Fin v)
    (vis : List (Fin v)) : List (Fin v) :=
  (List.finRange v).filter (fun u =>
    vis.any (fun w => w == u) || (u != a && u != b && vis.any (fun w => adj w u)))

private def reachN {v : ℕ} (adj : Fin v → Fin v → Bool) (a b : Fin v) :
    ℕ → List (Fin v) → List (Fin v)
  | 0, vis => vis
  | k + 1, vis => reachN adj a b k (reachStep adj a b vis)

private def checkThreeConn {v : ℕ} (B : BaseSpec v) : Bool :=
  decide (3 < v) &&
  (List.finRange v).all fun a =>
    (List.finRange v).all fun b =>
      match (List.finRange v).find? (fun u => u != a && u != b) with
      | none => false
      | some s =>
        let r := reachN (baseAdj B) a b v [s]
        (List.finRange v).all (fun u => u == a || u == b || r.any (fun w => w == u))

private def segSepZ (p0 p1 q0 q1 : ℤ × ℤ) : Bool :=
  let o0 := orientZ p0 p1 q0
  let o1 := orientZ p0 p1 q1
  (decide (0 ≤ o0 ∧ 0 ≤ o1 ∧ (0 < o0 ∨ 0 < o1))) ||
  (decide (o0 ≤ 0 ∧ o1 ≤ 0 ∧ (o0 < 0 ∨ o1 < 0)))

private def checkEdgePairDisj {v : ℕ} (pts : Fin v → ℤ × ℤ) (a b c d : Fin v) : Bool :=
  if a == c then
    decide (orientZ (pts a) (pts b) (pts d) ≠ 0 ∨ dotZ (pts a) (pts b) (pts d) ≤ 0)
  else if a == d then
    decide (orientZ (pts a) (pts b) (pts c) ≠ 0 ∨ dotZ (pts a) (pts b) (pts c) ≤ 0)
  else if b == c then
    decide (orientZ (pts b) (pts a) (pts d) ≠ 0 ∨ dotZ (pts b) (pts a) (pts d) ≤ 0)
  else if b == d then
    decide (orientZ (pts b) (pts a) (pts c) ≠ 0 ∨ dotZ (pts b) (pts a) (pts c) ≤ 0)
  else
    segSepZ (pts a) (pts b) (pts c) (pts d) || segSepZ (pts c) (pts d) (pts a) (pts b)

private def checkFacePairDisj {v : ℕ} (pts : Fin v → ℤ × ℤ)
    (f1 f2 : Fin v × Fin v × Fin v) : Bool :=
  let s1 := [(f1.1, f1.2.1), (f1.2.1, f1.2.2), (f1.2.2, f1.1)]
  let s2 := [(f2.1, f2.2.1), (f2.2.1, f2.2.2), (f2.2.2, f2.1)]
  let v1 := [f1.1, f1.2.1, f1.2.2]
  let v2 := [f2.1, f2.2.1, f2.2.2]
  s1.any (fun s => v2.all (fun u => decide (orientZ (pts s.1) (pts s.2) (pts u) ≤ 0))) ||
  s2.any (fun s => v1.all (fun u => decide (orientZ (pts s.1) (pts s.2) (pts u) ≤ 0)))

private def checkPairwise {α : Type*} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && checkPairwise p xs

private def checkBaseSpec {v : ℕ} (B : BaseSpec v) : Bool :=
  -- 1. loopless and exact undirected edge count 3v - 6
  B.edges.all (fun e => e.1 != e.2) &&
  decide (((List.finRange v).flatMap (fun u => (List.finRange v).filter (fun w => u < w && baseAdj B u w))).length = 3 * v - 6) &&
  -- 2. 3-connected
  checkThreeConn B &&
  -- 3. distinct integer points
  (List.finRange v).all (fun u => (List.finRange v).all (fun w => u == w || decide (B.pts u ≠ B.pts w))) &&
  -- 4. no vertex on open segment of any edge
  B.edges.all (fun e => (List.finRange v).all (fun u =>
    decide (orientZ (B.pts e.1) (B.pts e.2) (B.pts u) ≠ 0 ∨
      dotZ (B.pts e.1) (B.pts e.2) (B.pts u) ≤ 0 ∨
      dotZ (B.pts e.2) (B.pts e.1) (B.pts u) ≤ 0))) &&
  -- 5. pairwise disjoint open segments of distinct edges
  B.edges.all (fun e1 => B.edges.all (fun e2 =>
    (e1.1 == e2.1 && e1.2 == e2.2) || (e1.1 == e2.2 && e1.2 == e2.1) ||
      checkEdgePairDisj B.pts e1.1 e1.2 e2.1 e2.2)) &&
  -- 6. face validity, vertices outside faces, edges disjoint from faces, pairwise disjoint faces
  B.faces.all (fun f =>
    f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1 &&
    baseAdj B f.1 f.2.1 && baseAdj B f.2.1 f.2.2 && baseAdj B f.2.2 f.1 &&
    decide (0 < orientZ (B.pts f.1) (B.pts f.2.1) (B.pts f.2.2)) &&
    (List.finRange v).all (fun u =>
      decide (orientZ (B.pts f.1) (B.pts f.2.1) (B.pts u) ≤ 0 ∨
        orientZ (B.pts f.2.1) (B.pts f.2.2) (B.pts u) ≤ 0 ∨
        orientZ (B.pts f.2.2) (B.pts f.1) (B.pts u) ≤ 0)) &&
    B.edges.all (fun e =>
      let sides := [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
      let verts := [f.1, f.2.1, f.2.2]
      sides.any (fun s => decide (orientZ (B.pts s.1) (B.pts s.2) (B.pts e.1) ≤ 0 ∧
        orientZ (B.pts s.1) (B.pts s.2) (B.pts e.2) ≤ 0)) ||
      verts.all (fun z => decide (0 ≤ orientZ (B.pts e.1) (B.pts e.2) (B.pts z))) ||
      verts.all (fun z => decide (orientZ (B.pts e.1) (B.pts e.2) (B.pts z) ≤ 0)))) &&
  checkPairwise (checkFacePairDisj B.pts) B.faces

private def baseGraph {v : ℕ} (B : BaseSpec v) (hloop : B.edges.all (fun e => e.1 != e.2) = true) :
    SimpleGraph (Fin v) where
  Adj x y := baseAdj B x y = true
  symm := ⟨fun x y h => by
    unfold baseAdj at h ⊢
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨e, he, hcond⟩
    refine ⟨e, he, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond ⊢
    exact hcond.symm⟩
  loopless := ⟨fun x h => by
    unfold baseAdj at h
    rw [List.any_eq_true] at h
    rcases h with ⟨e, he, hcond⟩
    have hne := List.all_eq_true.mp hloop e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond hne
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.trans h2.symm)
    · exact hne (h1.trans h2.symm)⟩

private lemma openSegment_disjoint_of_orient_sep {a b c d : ℤ × ℤ}
    (h : segSepZ a b c d = true) :
    Disjoint (openSegment ℝ (toP2 a) (toP2 b)) (openSegment ℝ (toP2 c) (toP2 d)) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', heq⟩
  have h0 : orient2 (toP2 a) (toP2 b) (s • toP2 a + t • toP2 b) = 0 := by
    rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
  have h1 : orient2 (toP2 a) (toP2 b) (s' • toP2 c + t' • toP2 d) =
      s' * (orientZ a b c : ℝ) + t' * (orientZ a b d : ℝ) := by
    rw [orient2_comb' hst', orient2_toP2, orient2_toP2]
  rw [← heq] at h0
  rw [h1] at h0
  unfold segSepZ at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hge1, hge2, hgt1 | hgt2⟩ | ⟨hle1, hle2, hlt1 | hlt2⟩
  · have : (0 : ℝ) ≤ (orientZ a b c : ℝ) := by exact_mod_cast hge1
    have : (0 : ℝ) ≤ (orientZ a b d : ℝ) := by exact_mod_cast hge2
    have : (0 : ℝ) < (orientZ a b c : ℝ) := by exact_mod_cast hgt1
    nlinarith
  · have : (0 : ℝ) ≤ (orientZ a b c : ℝ) := by exact_mod_cast hge1
    have : (0 : ℝ) ≤ (orientZ a b d : ℝ) := by exact_mod_cast hge2
    have : (0 : ℝ) < (orientZ a b d : ℝ) := by exact_mod_cast hgt2
    nlinarith
  · have : (orientZ a b c : ℝ) ≤ 0 := by exact_mod_cast hle1
    have : (orientZ a b d : ℝ) ≤ 0 := by exact_mod_cast hle2
    have : (orientZ a b c : ℝ) < 0 := by exact_mod_cast hlt1
    nlinarith
  · have : (orientZ a b c : ℝ) ≤ 0 := by exact_mod_cast hle1
    have : (orientZ a b d : ℝ) ≤ 0 := by exact_mod_cast hle2
    have : (orientZ a b d : ℝ) < 0 := by exact_mod_cast hlt2
    nlinarith

private lemma openSegment_disjoint_shared {s u w : ℤ × ℤ} (hsu : s ≠ u)
    (h : orientZ s u w ≠ 0 ∨ dotZ s u w ≤ 0) :
    Disjoint (openSegment ℝ (toP2 s) (toP2 u)) (openSegment ℝ (toP2 s) (toP2 w)) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, heq⟩
  rcases h with ho | hdot
  · have h1 : orient2 (toP2 s) (toP2 u) (a • toP2 s + b • toP2 u) = 0 := by
      rw [orient2_comb' hab, orient2_self_left, orient2_self_right]; ring
    have h2 : orient2 (toP2 s) (toP2 u) (c • toP2 s + d • toP2 w) = d * (orientZ s u w : ℝ) := by
      rw [orient2_comb' hcd, orient2_self_left, orient2_toP2]; ring
    rw [← heq, h2] at h1
    have hne : (orientZ s u w : ℝ) ≠ 0 := by exact_mod_cast ho
    exact hne ((mul_eq_zero.mp h1).resolve_left (ne_of_gt hd))
  · have h0 : (a • toP2 s + b • toP2 u) 0 - (toP2 s) 0 = b * ((u.1 : ℝ) - (s.1 : ℝ)) := by
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      linear_combination (s.1 : ℝ) * hab
    have h1 : (a • toP2 s + b • toP2 u) 1 - (toP2 s) 1 = b * ((u.2 : ℝ) - (s.2 : ℝ)) := by
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (s.2 : ℝ) * hab
    have h0' : (c • toP2 s + d • toP2 w) 0 - (toP2 s) 0 = d * ((w.1 : ℝ) - (s.1 : ℝ)) := by
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      linear_combination (s.1 : ℝ) * hcd
    have h1' : (c • toP2 s + d • toP2 w) 1 - (toP2 s) 1 = d * ((w.2 : ℝ) - (s.2 : ℝ)) := by
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (s.2 : ℝ) * hcd
    have he0 : b * ((u.1 : ℝ) - (s.1 : ℝ)) = d * ((w.1 : ℝ) - (s.1 : ℝ)) := by
      rw [← h0, ← h0', heq]
    have he1 : b * ((u.2 : ℝ) - (s.2 : ℝ)) = d * ((w.2 : ℝ) - (s.2 : ℝ)) := by
      rw [← h1, ← h1', heq]
    have hdotR : ((u.1 : ℝ) - (s.1 : ℝ)) * ((w.1 : ℝ) - (s.1 : ℝ)) +
        ((u.2 : ℝ) - (s.2 : ℝ)) * ((w.2 : ℝ) - (s.2 : ℝ)) ≤ 0 := by
      have : (dotZ s u w : ℝ) ≤ 0 := by exact_mod_cast hdot
      unfold dotZ at this; push_cast at this; exact this
    have hsq : (b * ((u.1 : ℝ) - (s.1 : ℝ))) ^ 2 + (b * ((u.2 : ℝ) - (s.2 : ℝ))) ^ 2 ≤ 0 := by
      have hmul : (b * ((u.1 : ℝ) - (s.1 : ℝ))) * (d * ((w.1 : ℝ) - (s.1 : ℝ))) +
          (b * ((u.2 : ℝ) - (s.2 : ℝ))) * (d * ((w.2 : ℝ) - (s.2 : ℝ))) ≤ 0 := by
        have : (b * ((u.1 : ℝ) - (s.1 : ℝ))) * (d * ((w.1 : ℝ) - (s.1 : ℝ))) +
            (b * ((u.2 : ℝ) - (s.2 : ℝ))) * (d * ((w.2 : ℝ) - (s.2 : ℝ))) =
            (b * d) * (((u.1 : ℝ) - (s.1 : ℝ)) * ((w.1 : ℝ) - (s.1 : ℝ)) +
              ((u.2 : ℝ) - (s.2 : ℝ)) * ((w.2 : ℝ) - (s.2 : ℝ))) := by ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hb hd)) hdotR
      rw [← he0, ← he1] at hmul; linarith
    have hz1 : b * ((u.1 : ℝ) - (s.1 : ℝ)) = 0 := by
      nlinarith [sq_nonneg (b * ((u.1 : ℝ) - (s.1 : ℝ))), sq_nonneg (b * ((u.2 : ℝ) - (s.2 : ℝ)))]
    have hz2 : b * ((u.2 : ℝ) - (s.2 : ℝ)) = 0 := by
      nlinarith [sq_nonneg (b * ((u.1 : ℝ) - (s.1 : ℝ))), sq_nonneg (b * ((u.2 : ℝ) - (s.2 : ℝ)))]
    have hu1 : (u.1 : ℝ) = (s.1 : ℝ) := by linarith [(mul_eq_zero.mp hz1).resolve_left (ne_of_gt hb)]
    have hu2 : (u.2 : ℝ) = (s.2 : ℝ) := by linarith [(mul_eq_zero.mp hz2).resolve_left (ne_of_gt hb)]
    exact hsu (Prod.ext (by exact_mod_cast hu1.symm) (by exact_mod_cast hu2.symm))

private lemma not_mem_openSegment_of_orient_or_dot {a b u : ℤ × ℤ} (hab : a ≠ b)
    (h : orientZ a b u ≠ 0 ∨ dotZ a b u ≤ 0 ∨ dotZ b a u ≤ 0) :
    toP2 u ∉ openSegment ℝ (toP2 a) (toP2 b) := by
  rintro ⟨s, t, hs, ht, hst, heq⟩
  rcases h with ho | hd1 | hd2
  · have h1 := congrArg (orient2 (toP2 a) (toP2 b)) heq
    rw [orient2_comb' hst, orient2_self_left, orient2_self_right, orient2_toP2] at h1
    have hne : (orientZ a b u : ℝ) ≠ 0 := by exact_mod_cast ho
    apply hne; linarith
  · have h0 : (u.1 : ℝ) - (a.1 : ℝ) = t * ((b.1 : ℝ) - (a.1 : ℝ)) := by
      have := congrArg (fun p : P2 => p 0) heq
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      linear_combination -this + (a.1 : ℝ) * hst
    have h1 : (u.2 : ℝ) - (a.2 : ℝ) = t * ((b.2 : ℝ) - (a.2 : ℝ)) := by
      have := congrArg (fun p : P2 => p 1) heq
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linear_combination -this + (a.2 : ℝ) * hst
    have hdotR : ((b.1 : ℝ) - (a.1 : ℝ)) * ((u.1 : ℝ) - (a.1 : ℝ)) +
        ((b.2 : ℝ) - (a.2 : ℝ)) * ((u.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := by
      have : (dotZ a b u : ℝ) ≤ 0 := by exact_mod_cast hd1
      unfold dotZ at this; push_cast at this; exact this
    rw [h0, h1] at hdotR
    have hsq : ((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2 ≤ 0 := by nlinarith
    have ha1 : (a.1 : ℝ) = (b.1 : ℝ) := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - (a.1 : ℝ)), sq_nonneg ((b.2 : ℝ) - (a.2 : ℝ))]
    have ha2 : (a.2 : ℝ) = (b.2 : ℝ) := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - (a.1 : ℝ)), sq_nonneg ((b.2 : ℝ) - (a.2 : ℝ))]
    exact hab (Prod.ext (by exact_mod_cast ha1) (by exact_mod_cast ha2))
  · have h0 : (u.1 : ℝ) - (b.1 : ℝ) = s * ((a.1 : ℝ) - (b.1 : ℝ)) := by
      have := congrArg (fun p : P2 => p 0) heq
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      linear_combination -this + (b.1 : ℝ) * hst
    have h1 : (u.2 : ℝ) - (b.2 : ℝ) = s * ((a.2 : ℝ) - (b.2 : ℝ)) := by
      have := congrArg (fun p : P2 => p 1) heq
      simp only [toP2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linear_combination -this + (b.2 : ℝ) * hst
    have hdotR : ((a.1 : ℝ) - (b.1 : ℝ)) * ((u.1 : ℝ) - (b.1 : ℝ)) +
        ((a.2 : ℝ) - (b.2 : ℝ)) * ((u.2 : ℝ) - (b.2 : ℝ)) ≤ 0 := by
      have : (dotZ b a u : ℝ) ≤ 0 := by exact_mod_cast hd2
      unfold dotZ at this; push_cast at this; exact this
    rw [h0, h1] at hdotR
    have hsq : ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2 ≤ 0 := by nlinarith
    have ha1 : (a.1 : ℝ) = (b.1 : ℝ) := by
      nlinarith [sq_nonneg ((a.1 : ℝ) - (b.1 : ℝ)), sq_nonneg ((a.2 : ℝ) - (b.2 : ℝ))]
    have ha2 : (a.2 : ℝ) = (b.2 : ℝ) := by
      nlinarith [sq_nonneg ((a.1 : ℝ) - (b.1 : ℝ)), sq_nonneg ((a.2 : ℝ) - (b.2 : ℝ))]
    exact hab (Prod.ext (by exact_mod_cast ha1) (by exact_mod_cast ha2))

/-- Barycentric expansion of `orient2 u w x` in terms of a positively oriented triangle `(a, b, c)`. -/
private lemma orient2_bary_expand (u w a b c x : P2) :
    orient2 a b c * orient2 u w x =
      orient2 b c x * orient2 u w a +
      orient2 c a x * orient2 u w b +
      orient2 a b x * orient2 u w c := by
  unfold orient2; ring

private lemma orient2_not_all_zero {u w a b c : P2} (huw : u ≠ w) (hpos : 0 < orient2 a b c)
    (ha : orient2 u w a = 0) (hb : orient2 u w b = 0) (hc : orient2 u w c = 0) : False := by
  have h1 : (w 0 - u 0) * orient2 a b c = 0 := by
    have : (w 0 - u 0) * orient2 a b c =
        (c 0 - b 0) * orient2 u w a + (a 0 - c 0) * orient2 u w b + (b 0 - a 0) * orient2 u w c := by
      unfold orient2; ring
    rw [this, ha, hb, hc]; ring
  have h2 : (w 1 - u 1) * orient2 a b c = 0 := by
    have : (w 1 - u 1) * orient2 a b c =
        (c 1 - b 1) * orient2 u w a + (a 1 - c 1) * orient2 u w b + (b 1 - a 1) * orient2 u w c := by
      unfold orient2; ring
    rw [this, ha, hb, hc]; ring
  have h0 : w 0 = u 0 := by linarith [(mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos)]
  have h1' : w 1 = u 1 := by linarith [(mul_eq_zero.mp h2).resolve_right (ne_of_gt hpos)]
  apply huw
  ext i
  fin_cases i
  · exact h0.symm
  · exact h1'.symm

private lemma openTri_disjoint_of_side_sep {a1 b1 c1 a2 b2 c2 : P2}
    (hpos2 : 0 < orient2 a2 b2 c2)
    (hsep : (orient2 a1 b1 a2 ≤ 0 ∧ orient2 a1 b1 b2 ≤ 0 ∧ orient2 a1 b1 c2 ≤ 0) ∨
            (orient2 b1 c1 a2 ≤ 0 ∧ orient2 b1 c1 b2 ≤ 0 ∧ orient2 b1 c1 c2 ≤ 0) ∨
            (orient2 c1 a1 a2 ≤ 0 ∧ orient2 c1 a1 b2 ≤ 0 ∧ orient2 c1 a1 c2 ≤ 0)) :
    Disjoint (openTri a1 b1 c1) (openTri a2 b2 c2) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases hsep with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have h := orient2_bary_expand a1 b1 a2 b2 c2 x
    nlinarith [hx1.1, hx2.1, hx2.2.1, hx2.2.2]
  · have h := orient2_bary_expand b1 c1 a2 b2 c2 x
    nlinarith [hx1.2.1, hx2.1, hx2.2.1, hx2.2.2]
  · have h := orient2_bary_expand c1 a1 a2 b2 c2 x
    nlinarith [hx1.2.2, hx2.1, hx2.2.1, hx2.2.2]

private lemma openSegment_disjoint_openTri_of_sep {u w a b c : P2}
    (huw : u ≠ w) (hpos : 0 < orient2 a b c)
    (hsep : ((orient2 a b u ≤ 0 ∧ orient2 a b w ≤ 0) ∨
             (orient2 b c u ≤ 0 ∧ orient2 b c w ≤ 0) ∨
             (orient2 c a u ≤ 0 ∧ orient2 c a w ≤ 0)) ∨
            (0 ≤ orient2 u w a ∧ 0 ≤ orient2 u w b ∧ 0 ≤ orient2 u w c) ∨
            (orient2 u w a ≤ 0 ∧ orient2 u w b ≤ 0 ∧ orient2 u w c ≤ 0)) :
    Disjoint (openSegment ℝ u w) (openTri a b c) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, t, hs, ht, hst, rfl⟩ htri
  rcases hsep with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have := orient2_comb' (a := a) (b := b) (u := u) (v := w) hst
    nlinarith [htri.1]
  · have := orient2_comb' (a := b) (b := c) (u := u) (v := w) hst
    nlinarith [htri.2.1]
  · have := orient2_comb' (a := c) (b := a) (u := u) (v := w) hst
    nlinarith [htri.2.2]
  · have h0 : orient2 u w (s • u + t • w) = 0 := by
      rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
    have hexp := orient2_bary_expand u w a b c (s • u + t • w)
    rw [h0, mul_zero] at hexp
    have ha0 : orient2 u w a = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    have hb0 : orient2 u w b = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    have hc0 : orient2 u w c = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    exact orient2_not_all_zero huw hpos ha0 hb0 hc0
  · have h0 : orient2 u w (s • u + t • w) = 0 := by
      rw [orient2_comb' hst, orient2_self_left, orient2_self_right]; ring
    have hexp := orient2_bary_expand u w a b c (s • u + t • w)
    rw [h0, mul_zero] at hexp
    have ha0 : orient2 u w a = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    have hb0 : orient2 u w b = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    have hc0 : orient2 u w c = 0 := by nlinarith [htri.1, htri.2.1, htri.2.2]
    exact orient2_not_all_zero huw hpos ha0 hb0 hc0

private lemma reachN_sound {v : ℕ} (G : SimpleGraph (Fin v)) (adj : Fin v → Fin v → Bool)
    (hadj : ∀ x y, adj x y = true ↔ G.Adj x y) (a b s : Fin v) (hs : s ≠ a ∧ s ≠ b) :
    ∀ k (vis : List (Fin v)),
      (∀ u ∈ vis, ∃ hu : u ∈ ({a, b} : Set (Fin v))ᶜ,
        (G.induce ({a, b} : Set (Fin v))ᶜ).Reachable ⟨s, by simp [hs.1, hs.2]⟩ ⟨u, hu⟩) →
      ∀ u ∈ reachN adj a b k vis,
        ∃ hu : u ∈ ({a, b} : Set (Fin v))ᶜ,
          (G.induce ({a, b} : Set (Fin v))ᶜ).Reachable ⟨s, by simp [hs.1, hs.2]⟩ ⟨u, hu⟩ := by
  intro k
  induction k with
  | zero => intro vis hvis u hu; exact hvis u hu
  | succ k ih =>
    intro vis hvis u hu
    apply ih (reachStep adj a b vis) _ u hu
    intro x hx
    unfold reachStep at hx
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true,
      bne_iff_ne, List.any_eq_true, beq_iff_eq] at hx
    rcases hx with ⟨w, hmw, rfl⟩ | ⟨⟨hxa, hxb⟩, ⟨w, hmw, hwx⟩⟩
    · exact hvis w hmw
    · obtain ⟨hw, hrw⟩ := hvis w hmw
      have hxmem : x ∈ ({a, b} : Set (Fin v))ᶜ := by simp [hxa, hxb]
      refine ⟨hxmem, hrw.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact (hadj w x).mp hwx

private lemma threeConnected_of_check {v : ℕ} (B : BaseSpec v)
    (hloop : B.edges.all (fun e => e.1 != e.2) = true)
    (h3 : checkThreeConn B = true) : ThreeConnected (baseGraph B hloop) := by
  unfold checkThreeConn at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h3
  rcases h3 with ⟨hv3, hall⟩
  refine ⟨hv3, fun S hS => ?_⟩
  -- For any a b, every u, w ∉ {a, b} are reachable in G.induce {a, b}ᶜ
  have hpair : ∀ (a b u w : Fin v) (hu : u ∉ ({a, b} : Set (Fin v))) (hw : w ∉ ({a, b} : Set (Fin v))),
      ((baseGraph B hloop).induce ({a, b} : Set (Fin v))ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro a b u w hu hw
    have hab := hall a b
    cases hfind : (List.finRange v).find? (fun x => x != a && x != b) with
    | none => rw [hfind] at hab; simp at hab
    | some s =>
      rw [hfind] at hab
      have hs_prop := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne] at hs_prop
      simp only [List.all_eq_true, List.mem_finRange, forall_const] at hab
      have hu_r : u ∈ reachN (baseAdj B) a b v [s] := by
        have hx := hab u
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hx
        rcases hx with (rfl | rfl) | ⟨y, hy, rfl⟩
        · exact (hu (Set.mem_insert _ _)).elim
        · exact (hu (Set.mem_insert_of_mem _ (Set.mem_singleton _))).elim
        · exact hy
      have hw_r : w ∈ reachN (baseAdj B) a b v [s] := by
        have hx := hab w
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hx
        rcases hx with (rfl | rfl) | ⟨y, hy, rfl⟩
        · exact (hw (Set.mem_insert _ _)).elim
        · exact (hw (Set.mem_insert_of_mem _ (Set.mem_singleton _))).elim
        · exact hy
      have hbase : ∀ x ∈ ([s] : List (Fin v)), ∃ hx : x ∈ ({a, b} : Set (Fin v))ᶜ,
          ((baseGraph B hloop).induce ({a, b} : Set (Fin v))ᶜ).Reachable
            ⟨s, by simp [hs_prop.1, hs_prop.2]⟩ ⟨x, hx⟩ := by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact ⟨by simp [hs_prop.1, hs_prop.2], SimpleGraph.Reachable.refl _⟩
      obtain ⟨_, hru⟩ := reachN_sound (baseGraph B hloop) (baseAdj B) (fun _ _ => Iff.rfl)
        a b s hs_prop v _ hbase u hu_r
      obtain ⟨_, hrw⟩ := reachN_sound (baseGraph B hloop) (baseAdj B) (fun _ _ => Iff.rfl)
        a b s hs_prop v _ hbase w hw_r
      exact hru.symm.trans hrw
  -- Nonempty Sᶜ since S.card < 3 < v
  have hS_ne : (Sᶜ : Finset (Fin v)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : S.card = v := by
      have := Finset.card_compl S
      rw [hemp, Finset.card_empty, Fintype.card_fin] at this
      omega
    omega
  obtain ⟨u₀, hu₀⟩ := hS_ne
  refine SimpleGraph.Connected.mk (nonempty := ⟨⟨u₀, Finset.mem_compl.mp hu₀⟩⟩) ?_
  intro ⟨u, hu⟩ ⟨w, hw⟩
  -- Find a, b such that S ⊆ {a, b} and u, w ∉ {a, b}
  have hex : ∃ a b : Fin v, (∀ x ∈ S, x = a ∨ x = b) ∧ u ∉ ({a, b} : Set (Fin v)) ∧
      w ∉ ({a, b} : Set (Fin v)) := by
    have hSc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hSc with h0 | h1 | h2
    · rw [Finset.card_eq_zero] at h0; subst h0
      have hne : (({u, w} : Finset (Fin v))ᶜ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 := Finset.card_compl ({u, w} : Finset (Fin v))
        rw [hemp, Finset.card_empty, Fintype.card_fin] at h1
        have h2 : ({u, w} : Finset (Fin v)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨a, ha⟩ := hne
      have ha' := Finset.mem_compl.mp ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
      exact ⟨a, a, fun _ h => (Finset.notMem_empty _ h).elim,
        by simp [Ne.symm ha'.1], by simp [Ne.symm ha'.2]⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hne : (({a, u, w} : Finset (Fin v))ᶜ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := Finset.card_compl ({a, u, w} : Finset (Fin v))
        rw [hemp, Finset.card_empty, Fintype.card_fin] at hc
        have hc3 : ({a, u, w} : Finset (Fin v)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
        omega
      obtain ⟨b, hb⟩ := hne
      have hb' := Finset.mem_compl.mp hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
      have hua : u ≠ a := fun h => hu (by simp [h])
      have hwa : w ≠ a := fun h => hw (by simp [h])
      exact ⟨a, b, fun x hx => Or.inl (Finset.mem_singleton.mp hx),
        by simp [hua, Ne.symm hb'.2.1], by simp [hwa, Ne.symm hb'.2.2]⟩
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      have hu' : u ≠ a ∧ u ≠ b := by
        constructor <;> intro h <;> apply hu <;> simp [h]
      have hw' : w ≠ a ∧ w ≠ b := by
        constructor <;> intro h <;> apply hw <;> simp [h]
      exact ⟨a, b, fun x hx => Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp,
        by simp [hu'.1, hu'.2], by simp [hw'.1, hw'.2]⟩
  obtain ⟨a, b, hSab, huab, hwab⟩ := hex
  obtain ⟨p⟩ := hpair a b u w huab hwab
  let fhom : ((baseGraph B hloop).induce ({a, b} : Set (Fin v))ᶜ) →g
      ((baseGraph B hloop).induce (S : Set (Fin v))ᶜ) :=
    { toFun := fun x => ⟨x.1, fun hxS => by
        rcases hSab x.1 hxS with h1 | h2
        · exact x.2 (by simp [h1])
        · exact x.2 (by simp [h2])⟩
      map_rel' := fun h => h }
  exact ⟨p.map fhom⟩

private lemma edgeCard_of_check {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (m : ℕ)
    (h : ((List.finRange v).flatMap (fun u =>
      (List.finRange v).filter (fun w => decide (u < w) && decide (G.Adj u w)))).length = m) :
    G.edgeSet.ncard = m := by
  let L := (List.finRange v).flatMap (fun u =>
    (List.finRange v).filter (fun w => decide (u < w) && decide (G.Adj u w)))
  -- Easier: use ordered pairs (u, w) in Fin v × Fin v
  let P : Finset (Fin v × Fin v) := Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hP_card : P.card = m := by
    -- Bijection with List.finRange v flatMap
    have hnd : ((List.finRange v).flatMap (fun u =>
        ((List.finRange v).filter (fun w => decide (u < w) && decide (G.Adj u w))).map (fun w => (u, w)))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => (List.Nodup.filter _ (List.nodup_finRange v)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange v).imp_of_mem (fun {u₁ u₂} _ _ hne => ?_)
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have hlen : ((List.finRange v).flatMap (fun u =>
        ((List.finRange v).filter (fun w => decide (u < w) && decide (G.Adj u w))).map (fun w => (u, w)))).length = m := by
      rw [← h, List.length_flatMap, List.length_flatMap]
      congr 1; ext u; simp
    have hset : ((List.finRange v).flatMap (fun u =>
        ((List.finRange v).filter (fun w => decide (u < w) && decide (G.Adj u w))).map (fun w => (u, w)))).toFinset = P := by
      ext ⟨u, w⟩
      simp [P, List.mem_flatMap, List.mem_filter, List.mem_map]
    rw [← hset, List.toFinset_card_of_nodup hnd, hlen]
  have himg : (fun p : Fin v × Fin v => s(p.1, p.2)) '' (P : Set (Fin v × Fin v)) = G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [Set.mem_image, Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨_, hxy⟩, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact hxy.symm
      · intro huw
        have hne : u ≠ w := G.ne_of_adj huw
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, w), ⟨hlt, huw⟩, rfl⟩
        · exact ⟨(w, u), ⟨hgt, huw.symm⟩, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun p : Fin v × Fin v => s(p.1, p.2)) (P : Set (Fin v × Fin v)) := by
    rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans h1.1 h2.1) (lt_irrefl _)
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, hP_card]

private lemma pairwise_of_checkPairwise {α : Type*} {p : α → α → Bool} {R : α → α → Prop}
    (himp : ∀ x y, p x y = true → R x y) :
    ∀ L : List α, checkPairwise p L = true → L.Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [checkPairwise, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun y hy => himp x y (h.1 y hy)) (pairwise_of_checkPairwise himp xs h.2)

/-- Soundness of `checkBaseSpec`: every verified `BaseSpec v` yields a `PlaneState v`. -/
private noncomputable def baseSpec_to_planeState {v : ℕ} (B : BaseSpec v)
    (h : checkBaseSpec B = true) : PlaneState v := by
  have hall :
      (((((((B.edges.all (fun e => e.1 != e.2) = true ∧
      decide (((List.finRange v).flatMap (fun u => (List.finRange v).filter (fun w => u < w && baseAdj B u w))).length = 3 * v - 6) = true) ∧
      checkThreeConn B = true) ∧
      (List.finRange v).all (fun u => (List.finRange v).all (fun w => u == w || decide (B.pts u ≠ B.pts w))) = true) ∧
      B.edges.all (fun e => (List.finRange v).all (fun u =>
        decide (orientZ (B.pts e.1) (B.pts e.2) (B.pts u) ≠ 0 ∨
          dotZ (B.pts e.1) (B.pts e.2) (B.pts u) ≤ 0 ∨
          dotZ (B.pts e.2) (B.pts e.1) (B.pts u) ≤ 0))) = true) ∧
      B.edges.all (fun e1 => B.edges.all (fun e2 =>
        (e1.1 == e2.1 && e1.2 == e2.2) || (e1.1 == e2.2 && e1.2 == e2.1) ||
          checkEdgePairDisj B.pts e1.1 e1.2 e2.1 e2.2)) = true) ∧
      B.faces.all (fun f =>
        f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1 &&
        baseAdj B f.1 f.2.1 && baseAdj B f.2.1 f.2.2 && baseAdj B f.2.2 f.1 &&
        decide (0 < orientZ (B.pts f.1) (B.pts f.2.1) (B.pts f.2.2)) &&
        (List.finRange v).all (fun u =>
          decide (orientZ (B.pts f.1) (B.pts f.2.1) (B.pts u) ≤ 0 ∨
            orientZ (B.pts f.2.1) (B.pts f.2.2) (B.pts u) ≤ 0 ∨
            orientZ (B.pts f.2.2) (B.pts f.1) (B.pts u) ≤ 0)) &&
        B.edges.all (fun e =>
          let sides := [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
          let verts := [f.1, f.2.1, f.2.2]
          sides.any (fun s => decide (orientZ (B.pts s.1) (B.pts s.2) (B.pts e.1) ≤ 0 ∧
            orientZ (B.pts s.1) (B.pts s.2) (B.pts e.2) ≤ 0)) ||
          verts.all (fun z => decide (0 ≤ orientZ (B.pts e.1) (B.pts e.2) (B.pts z))) ||
          verts.all (fun z => decide (orientZ (B.pts e.1) (B.pts e.2) (B.pts z) ≤ 0)))) = true) ∧
      checkPairwise (checkFacePairDisj B.pts) B.faces = true) := by
    unfold checkBaseSpec at h
    simpa only [Bool.and_eq_true] using h
  have hloop := hall.1.1.1.1.1.1.1
  have hedge_len := hall.1.1.1.1.1.1.2
  have h3 := hall.1.1.1.1.1.2
  have hpts_inj := hall.1.1.1.1.2
  have hno_vert := hall.1.1.1.2
  have hed_disj := hall.1.1.2
  have hfaces := hall.1.2
  have hfpw := hall.2
  letI : DecidableRel (baseGraph B hloop).Adj :=
    fun x y => inferInstanceAs (Decidable (baseAdj B x y = true))
  have hpts_ne : Function.Injective B.pts := by
    intro u w huw
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hpts_inj
    rcases hpts_inj u w with rfl | hne
    · rfl
    · exact (hne huw).elim
  have htoP2_inj : Function.Injective toP2 := by
    intro p q hpq
    have h0 := congrArg (fun x : P2 => x 0) hpq
    have h1 := congrArg (fun x : P2 => x 1) hpq
    simp only [toP2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
  have hpos_inj : Function.Injective (fun u : Fin v => toP2 (B.pts u)) :=
    htoP2_inj.comp hpts_ne
  refine
    { G := baseGraph B hloop
      pos := fun u => toP2 (B.pts u)
      faces := B.faces
      threeConn := threeConnected_of_check B hloop h3
      edgeCard := ?_
      pos_inj := hpos_inj
      no_vert_on_edge := ?_
      edges_disjoint := ?_
      face_valid := ?_
      vert_not_in_face := ?_
      edge_disjoint_face := ?_
      faces_disjoint := ?_ }
  · rw [decide_eq_true_eq] at hedge_len
    have hb : ∀ a w : Fin v, decide ((baseGraph B hloop).Adj a w) = baseAdj B a w := fun a w => by
      change decide (baseAdj B a w = true) = baseAdj B a w
      cases baseAdj B a w <;> rfl
    exact edgeCard_of_check (baseGraph B hloop) (3 * v - 6) (by
      simpa [hb] using hedge_len)
  · intro a b u hab
    have hab' : baseAdj B a b = true := hab
    unfold baseAdj at hab'
    rw [List.any_eq_true] at hab'
    rcases hab' with ⟨e, he, hcond⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    have he_ok := List.all_eq_true.mp (List.all_eq_true.mp hno_vert e he) u (List.mem_finRange _)
    rw [decide_eq_true_eq] at he_ok
    have he_ne : B.pts e.1 ≠ B.pts e.2 := by
      have hne := List.all_eq_true.mp hloop e he
      rw [bne_iff_ne] at hne
      exact fun h => hne (hpts_ne h)
    have hnot : toP2 (B.pts u) ∉ openSegment ℝ (toP2 (B.pts e.1)) (toP2 (B.pts e.2)) :=
      not_mem_openSegment_of_orient_or_dot he_ne he_ok
    rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot
    · rw [openSegment_symm]; exact hnot
  · intro a b c d hab hcd hne
    have hab' : baseAdj B a b = true := hab
    have hcd' : baseAdj B c d = true := hcd
    unfold baseAdj at hab' hcd'
    rw [List.any_eq_true] at hab' hcd'
    rcases hab' with ⟨e1, he1, hc1⟩
    rcases hcd' with ⟨e2, he2, hc2⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc1 hc2
    have hseg1 : openSegment ℝ (toP2 (B.pts a)) (toP2 (B.pts b)) =
        openSegment ℝ (toP2 (B.pts e1.1)) (toP2 (B.pts e1.2)) := by
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    have hseg2 : openSegment ℝ (toP2 (B.pts c)) (toP2 (B.pts d)) =
        openSegment ℝ (toP2 (B.pts e2.1)) (toP2 (B.pts e2.2)) := by
      rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    rw [hseg1, hseg2]
    have hne_e : ¬ ((e1.1 = e2.1 ∧ e1.2 = e2.2) ∨ (e1.1 = e2.2 ∧ e1.2 = e2.1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (Or.inl ⟨h1, h2⟩)
        · exact hne (Or.inr ⟨h1, h2⟩)
        · exact hne (Or.inr ⟨h2, h1⟩)
        · exact hne (Or.inl ⟨h2, h1⟩)
      · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (Or.inr ⟨h1, h2⟩)
        · exact hne (Or.inl ⟨h1, h2⟩)
        · exact hne (Or.inl ⟨h2, h1⟩)
        · exact hne (Or.inr ⟨h2, h1⟩)
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp hed_disj e1 he1) e2 he2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    have hchk : checkEdgePairDisj B.pts e1.1 e1.2 e2.1 e2.2 = true := by
      rcases h2 with (hEq1 | hEq2) | hok
      · exact (hne_e (Or.inl hEq1)).elim
      · exact (hne_e (Or.inr hEq2)).elim
      · exact hok
    have he1_ne : B.pts e1.1 ≠ B.pts e1.2 := by
      have h1 := List.all_eq_true.mp hloop e1 he1
      rw [bne_iff_ne] at h1
      exact fun h => h1 (hpts_ne h)
    unfold checkEdgePairDisj at hchk
    by_cases hac : e1.1 = e2.1
    · have h1 : (e1.1 == e2.1) = true := beq_iff_eq.mpr hac
      simp only [h1, ↓reduceIte, decide_eq_true_eq] at hchk
      rw [← hac]
      exact openSegment_disjoint_shared he1_ne hchk
    · have h1 : (e1.1 == e2.1) = false := beq_false_of_ne hac
      by_cases had : e1.1 = e2.2
      · have h2 : (e1.1 == e2.2) = true := beq_iff_eq.mpr had
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
        rw [← had, openSegment_symm ℝ (toP2 (B.pts e2.1))]
        exact openSegment_disjoint_shared he1_ne hchk
      · have h2 : (e1.1 == e2.2) = false := beq_false_of_ne had
        by_cases hbc : e1.2 = e2.1
        · have h3 : (e1.2 == e2.1) = true := beq_iff_eq.mpr hbc
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
          rw [← hbc, openSegment_symm ℝ (toP2 (B.pts e1.1))]
          exact openSegment_disjoint_shared he1_ne.symm hchk
        · have h3 : (e1.2 == e2.1) = false := beq_false_of_ne hbc
          by_cases hbd : e1.2 = e2.2
          · have h4 : (e1.2 == e2.2) = true := beq_iff_eq.mpr hbd
            simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
            rw [← hbd, openSegment_symm ℝ (toP2 (B.pts e1.1)), openSegment_symm ℝ (toP2 (B.pts e2.1))]
            exact openSegment_disjoint_shared he1_ne.symm hchk
          · have h4 : (e1.2 == e2.2) = false := beq_false_of_ne hbd
            simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk
            rcases hchk with hsep1 | hsep2
            · exact openSegment_disjoint_of_orient_sep hsep1
            · exact (openSegment_disjoint_of_orient_sep hsep2).symm
  · intro f hf
    have hfa := List.all_eq_true.mp hfaces f hf
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hfa
    refine ⟨hfa.1.1.1.1.1.1.1.1, hfa.1.1.1.1.1.1.1.2, hfa.1.1.1.1.1.1.2,
            hfa.1.1.1.1.1.2, hfa.1.1.1.1.2, hfa.1.1.1.2, ?_⟩
    rw [orient2_toP2]
    exact_mod_cast hfa.1.1.2
  · intro f hf u hu
    have hfa := List.all_eq_true.mp hfaces f hf
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
      decide_eq_true_eq] at hfa
    have hle := hfa.1.2 u
    rcases hle with h1 | h2 | h3
    · have : orient2 (toP2 (B.pts f.1)) (toP2 (B.pts f.2.1)) (toP2 (B.pts u)) ≤ 0 := by
        rw [orient2_toP2]; exact_mod_cast h1
      linarith [hu.1]
    · have : orient2 (toP2 (B.pts f.2.1)) (toP2 (B.pts f.2.2)) (toP2 (B.pts u)) ≤ 0 := by
        rw [orient2_toP2]; exact_mod_cast h2
      linarith [hu.2.1]
    · have : orient2 (toP2 (B.pts f.2.2)) (toP2 (B.pts f.1)) (toP2 (B.pts u)) ≤ 0 := by
        rw [orient2_toP2]; exact_mod_cast h3
      linarith [hu.2.2]
  · intro f hf u w huw
    have hfa := List.all_eq_true.mp hfaces f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
    have hpos : 0 < orient2 (toP2 (B.pts f.1)) (toP2 (B.pts f.2.1)) (toP2 (B.pts f.2.2)) := by
      rw [orient2_toP2]; exact_mod_cast hfa.1.1.2
    have huw' : baseAdj B u w = true := huw
    unfold baseAdj at huw'
    rw [List.any_eq_true] at huw'
    rcases huw' with ⟨e, he, hcond⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    have hseg : openSegment ℝ (toP2 (B.pts u)) (toP2 (B.pts w)) =
        openSegment ℝ (toP2 (B.pts e.1)) (toP2 (B.pts e.2)) := by
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    rw [hseg]
    have hchk := List.all_eq_true.mp hfa.2 e he
    simp only [Bool.or_eq_true, List.any_eq_true,
      List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hchk
    have he_ne : toP2 (B.pts e.1) ≠ toP2 (B.pts e.2) := by
      have h1 := List.all_eq_true.mp hloop e he
      rw [bne_iff_ne] at h1
      exact fun h => h1 (hpos_inj h)
    refine openSegment_disjoint_openTri_of_sep he_ne hpos ?_
    rcases hchk with (⟨s, hs, hsu, hsw⟩ | hge) | hle
    · refine Or.inl ?_
      rcases hs with rfl | rfl | rfl
      · exact Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hsu, by rw [orient2_toP2]; exact_mod_cast hsw⟩
      · exact Or.inr (Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hsu, by rw [orient2_toP2]; exact_mod_cast hsw⟩)
      · exact Or.inr (Or.inr ⟨by rw [orient2_toP2]; exact_mod_cast hsu, by rw [orient2_toP2]; exact_mod_cast hsw⟩)
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · rw [orient2_toP2]; exact_mod_cast hge f.1 (Or.inl rfl)
      · rw [orient2_toP2]; exact_mod_cast hge f.2.1 (Or.inr (Or.inl rfl))
      · rw [orient2_toP2]; exact_mod_cast hge f.2.2 (Or.inr (Or.inr rfl))
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · rw [orient2_toP2]; exact_mod_cast hle f.1 (Or.inl rfl)
      · rw [orient2_toP2]; exact_mod_cast hle f.2.1 (Or.inr (Or.inl rfl))
      · rw [orient2_toP2]; exact_mod_cast hle f.2.2 (Or.inr (Or.inr rfl))
  · have hpos_all : ∀ f ∈ B.faces, 0 < orient2 (toP2 (B.pts f.1)) (toP2 (B.pts f.2.1)) (toP2 (B.pts f.2.2)) := by
      intro f hf
      have hfa := List.all_eq_true.mp hfaces f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
      rw [orient2_toP2]; exact_mod_cast hfa.1.1.2
    have hpw := pairwise_of_checkPairwise (R := fun f1 f2 => checkFacePairDisj B.pts f1 f2 = true)
      (fun _ _ h => h) B.faces hfpw
    refine hpw.imp_of_mem (fun {f1 f2} hf1 hf2 hchk => ?_)
    unfold checkFacePairDisj at hchk
    simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hchk
    rcases hchk with ⟨s, hs, hall⟩ | ⟨s, hs, hall⟩
    · refine openTri_disjoint_of_side_sep (hpos_all f2 hf2) ?_
      rcases hs with rfl | rfl | rfl
      · exact Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hall f2.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.2 (Or.inr (Or.inr rfl))⟩
      · exact Or.inr (Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hall f2.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.2 (Or.inr (Or.inr rfl))⟩)
      · exact Or.inr (Or.inr ⟨by rw [orient2_toP2]; exact_mod_cast hall f2.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f2.2.2 (Or.inr (Or.inr rfl))⟩)
    · refine (openTri_disjoint_of_side_sep (hpos_all f1 hf1) ?_).symm
      rcases hs with rfl | rfl | rfl
      · exact Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hall f1.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.2 (Or.inr (Or.inr rfl))⟩
      · exact Or.inr (Or.inl ⟨by rw [orient2_toP2]; exact_mod_cast hall f1.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.2 (Or.inr (Or.inr rfl))⟩)
      · exact Or.inr (Or.inr ⟨by rw [orient2_toP2]; exact_mod_cast hall f1.1 (Or.inl rfl),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.1 (Or.inr (Or.inl rfl)),
          by rw [orient2_toP2]; exact_mod_cast hall f1.2.2 (Or.inr (Or.inr rfl))⟩)

private lemma baseSpec_to_planeState_adj {v : ℕ} (B : BaseSpec v)
    (h : checkBaseSpec B = true) (u w : Fin v) :
    (baseSpec_to_planeState B h).G.Adj u w ↔ baseAdj B u w = true := by
  unfold baseSpec_to_planeState
  dsimp only [baseGraph]
  rfl

private lemma baseSpec_to_planeState_faces {v : ℕ} (B : BaseSpec v)
    (h : checkBaseSpec B = true) :
    (baseSpec_to_planeState B h).faces = B.faces := by
  unfold baseSpec_to_planeState
  rfl

/- ### The 7 verified base triangulations -/

private def K4Spec : BaseSpec 4 where
  edges := [(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)]
  faces := [(0,1,3),(1,2,3),(2,0,3)]
  pts := ![(0,0),(6,0),(3,6),(3,2)]

private def H6Spec : BaseSpec 6 where
  edges := [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(0,5),(1,3),(1,4),(2,4),(2,5)]
  faces := [(0,1,3),(1,4,3),(1,2,4),(2,5,4),(2,0,5),(0,3,5),(3,4,5)]
  pts := ![(0,0),(12,0),(6,12),(6,2),(8,6),(4,6)]

private def H7Spec : BaseSpec 7 where
  edges := [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(3,4),(4,5),(5,6),(6,2)]
  faces := [(0,4,3),(0,5,4),(0,6,5),(0,2,6),(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,2)]
  pts := ![(0,0),(11,6),(20,0),(10,20),(6,10),(5,6),(7,3)]

private def H8Spec : BaseSpec 8 where
  edges := [(0,2),(0,3),(0,4),(0,7),(7,2),(7,4),(7,5),(7,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(3,4),(4,5),(5,6),(6,2)]
  faces := [(0,4,3),(0,7,4),(0,2,7),(7,5,4),(7,6,5),(7,2,6),(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,2)]
  pts := ![(0,0),(11,6),(20,0),(10,20),(6,10),(5,6),(7,3),(3,3)]

private def H8bSpec : BaseSpec 8 where
  edges := [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(3,4),(4,5),(5,6),(6,7),(7,2)]
  faces := [(0,4,3),(0,5,4),(0,6,5),(0,7,6),(0,2,7),(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(1,7,2)]
  pts := ![(0,0),(14,8),(24,0),(12,24),(8,14),(6,10),(6,6),(8,3)]

private def H8tSpec : BaseSpec 8 where
  edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,0),(4,1),(4,2),(5,0),(5,1),(5,3),(6,0),(6,2),(6,3),(7,1),(7,2),(7,3)]
  faces := [(0,2,4),(1,4,2),(0,1,5),(0,5,3),(1,3,5),(0,6,2),(0,3,6),(2,6,3),(1,2,7),(1,7,3),(2,3,7)]
  pts := ![(0,0),(24,0),(12,14),(12,5),(13,24),(11,2),(8,6),(16,6)]

private def H9Spec : BaseSpec 9 where
  edges := [(0,2),(0,3),(0,4),(0,7),(7,2),(7,4),(7,5),(7,6),(1,2),(1,3),(1,4),(1,8),(8,2),(8,4),(8,5),(8,6),(2,3),(3,4),(4,5),(5,6),(6,2)]
  faces := [(0,4,3),(0,7,4),(0,2,7),(7,5,4),(7,6,5),(7,2,6),(1,2,3),(1,3,4),(1,4,8),(1,8,2),(8,4,5),(8,5,6),(8,6,2)]
  pts := ![(0,0),(13,10),(20,0),(10,20),(6,10),(5,6),(7,3),(3,3),(10,5)]

private lemma K4Spec_ok : checkBaseSpec K4Spec = true := by decide
private lemma H6Spec_ok : checkBaseSpec H6Spec = true := by decide
private lemma H7Spec_ok : checkBaseSpec H7Spec = true := by decide
private lemma H8Spec_ok : checkBaseSpec H8Spec = true := by decide
private lemma H8bSpec_ok : checkBaseSpec H8bSpec = true := by decide
private lemma H8tSpec_ok : checkBaseSpec H8tSpec = true := by decide
private lemma H9Spec_ok : checkBaseSpec H9Spec = true := by decide

/- ## Section 3: Isomorphism-invariant degree fingerprint and small cases (n = 4..10) -/

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private lemma insertNat_perm (x : ℕ) : ∀ l : List ℕ, (insertNat x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertNat
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma sortNat_perm : ∀ l : List ℕ, (sortNat l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x (sortNat xs)).trans ((sortNat_perm xs).cons x)

private lemma insertNat_pairwise (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (insertNat x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    unfold insertNat
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact le_trans hxy (h.1 z hzs), List.pairwise_cons.mpr h⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertNat_pairwise x h.2⟩
      have hmem := (insertNat_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzs
      · omega
      · exact h.1 z hzs

private lemma sortNat_pairwise : ∀ l : List ℕ, (sortNat l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertNat_pairwise x (sortNat_pairwise xs)

private lemma sortNat_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    sortNat l₁ = sortNat l₂ := by
  have hp : (sortNat l₁).Perm (sortNat l₂) :=
    (sortNat_perm l₁).trans (h.trans (sortNat_perm l₂).symm)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortNat_pairwise l₁) (sortNat_pairwise l₂)

private def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && listLt as bs)

private lemma listLt_irrefl : ∀ l : List ℕ, listLt l l = false
  | [] => rfl
  | a :: as => by simp [listLt, listLt_irrefl as]

private lemma listLt_trans :
    ∀ l₁ l₂ l₃ : List ℕ, listLt l₁ l₂ = true → listLt l₂ l₃ = true → listLt l₁ l₃ = true
  | [], [], _, h12, _ => by simp [listLt] at h12
  | [], _ :: _, [], _, h23 => by simp [listLt] at h23
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h12, _ => by simp [listLt] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [listLt] at h23
  | a :: as, b :: bs, c :: cs, h12, h23 => by
    simp only [listLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h12 h23 ⊢
    rcases h12 with hab | ⟨rfl, hlt1⟩
    · rcases h23 with hbc | ⟨rfl, _⟩
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl hab
    · rcases h23 with hbc | ⟨rfl, hlt2⟩
      · exact Or.inl hbc
      · exact Or.inr ⟨rfl, listLt_trans as bs cs hlt1 hlt2⟩

private def isStrictlySorted : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => listLt a b && isStrictlySorted (b :: rest)

private lemma pairwise_listLt_of_isStrictlySorted :
    ∀ L : List (List ℕ), isStrictlySorted L = true → L.Pairwise (fun a b => listLt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    have htail := pairwise_listLt_of_isStrictlySorted (b :: rest) h.2
    rw [List.pairwise_cons] at htail
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr htail⟩
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact h.1
    · exact listLt_trans a b x h.1 (htail.1 x hxr)

private lemma isStrictlySorted_append :
    ∀ {L₁ L₂ : List (List ℕ)},
      isStrictlySorted L₁ = true → isStrictlySorted L₂ = true →
      (match L₁.getLast?, L₂.head? with
        | some a, some b => listLt a b
        | _, _ => true) = true →
      isStrictlySorted (L₁ ++ L₂) = true
  | [], _, _, h2, _ => h2
  | [a], [], h1, _, _ => h1
  | [a], b :: rest, _, h2, hlink => by
    simp only [List.getLast?_singleton, List.head?_cons] at hlink
    simp [isStrictlySorted, hlink, h2]
  | a :: b :: rest, L₂, h1, h2, hlink => by
    simp only [isStrictlySorted, Bool.and_eq_true] at h1
    have hlast : (a :: b :: rest).getLast? = (b :: rest).getLast? := by simp
    rw [hlast] at hlink
    simp only [List.cons_append, isStrictlySorted, Bool.and_eq_true]
    exact ⟨h1.1, isStrictlySorted_append h1.2 h2 hlink⟩

private lemma nodup_of_isStrictlySorted {L : List (List ℕ)} (h : isStrictlySorted L = true) :
    L.Nodup :=
  (pairwise_listLt_of_isStrictlySorted L h).imp (fun hlt heq => by
    subst heq; simp [listLt_irrefl] at hlt)

/-- Graph degree and neighborhood-degree code on `SimpleGraph (Fin n)`. -/
private def degG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ((List.finRange n).filter (fun w => decide (G.Adj u w))).length

private def vKeyG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  (sortNat (((List.finRange n).filter (fun w => decide (G.Adj u w))).map (degG G))).foldl
    (fun acc d => acc * 16 + d) (degG G u)

private def graphCodeG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  sortNat ((List.finRange n).map (vKeyG G))

private lemma list_finRange_map_perm {n : ℕ} (e : Fin n ≃ Fin n) :
    ((List.finRange n).map e).Perm (List.finRange n) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective) (List.nodup_finRange n)]
  intro x
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

private lemma graphCodeG_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    graphCodeG G₁ = graphCodeG G₂ := by
  have hnbr_perm : ∀ u : Fin n,
      (((List.finRange n).filter (fun w => decide (G₁.Adj u w))).map e).Perm
        ((List.finRange n).filter (fun w => decide (G₂.Adj (e u) w))) := by
    intro u
    have hnd1 : (((List.finRange n).filter (fun w => decide (G₁.Adj u w))).map e).Nodup :=
      ((List.nodup_finRange n).filter _).map e.injective
    have hnd2 : ((List.finRange n).filter (fun w => decide (G₂.Adj (e u) w))).Nodup :=
      (List.nodup_finRange n).filter _
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact e.map_rel_iff.mpr hw
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      exact e.map_rel_iff.mp (by simpa using hx)
  have hdeg : ∀ u : Fin n, degG G₂ (e u) = degG G₁ u := by
    intro u
    unfold degG
    rw [← (hnbr_perm u).length_eq, List.length_map]
  have hvkey : ∀ u : Fin n, vKeyG G₂ (e u) = vKeyG G₁ u := by
    intro u
    unfold vKeyG
    rw [hdeg u]
    congr 1
    apply sortNat_eq_of_perm
    have h1 := (hnbr_perm u).map (degG G₂)
    rw [List.map_map] at h1
    have h2 : (degG G₂ ∘ e) = degG G₁ := funext hdeg
    rw [h2] at h1
    exact h1.symm
  unfold graphCodeG
  apply sortNat_eq_of_perm
  have h1 := (list_finRange_map_perm e.toEquiv).map (vKeyG G₂)
  rw [List.map_map] at h1
  have h2 : (vKeyG G₂ ∘ (e.toEquiv : Fin n → Fin n)) = vKeyG G₁ := funext hvkey
  rw [h2] at h1
  exact h1

/-- Base identifiers for small-`n` witness construction. -/
private inductive BaseId | k4 | h6 | h7 | h8 | h8b | h8t | h9
  deriving DecidableEq

private def baseV : BaseId → ℕ
  | .k4 => 4 | .h6 => 6 | .h7 => 7 | .h8 => 8 | .h8b => 8 | .h8t => 8 | .h9 => 9

private def baseSpecOf : (id : BaseId) → BaseSpec (baseV id)
  | .k4 => K4Spec | .h6 => H6Spec | .h7 => H7Spec | .h8 => H8Spec
  | .h8b => H8bSpec | .h8t => H8tSpec | .h9 => H9Spec

private lemma baseSpecOf_ok : ∀ id : BaseId, checkBaseSpec (baseSpecOf id) = true
  | .k4 => K4Spec_ok | .h6 => H6Spec_ok | .h7 => H7Spec_ok | .h8 => H8Spec_ok
  | .h8b => H8bSpec_ok | .h8t => H8tSpec_ok | .h9 => H9Spec_ok

private noncomputable def baseState (id : BaseId) : PlaneState (baseV id) :=
  baseSpec_to_planeState (baseSpecOf id) (baseSpecOf_ok id)

private structure OpsState where
  n : ℕ
  nbrs : List (List ℕ)
  faces : List (ℕ × ℕ × ℕ)

private def consAt : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | _, _, [] => []
  | 0, x, l :: ls => (x :: l) :: ls
  | i + 1, x, l :: ls => l :: consAt i x ls

private lemma consAt_length (i x : ℕ) : ∀ L : List (List ℕ), (consAt i x L).length = L.length
  | [] => by cases i <;> rfl
  | _ :: ls => by
    cases i with
    | zero => rfl
    | succ i' => simp [consAt, consAt_length i' x ls]

private lemma consAt_getD (i x : ℕ) :
    ∀ (L : List (List ℕ)) (j : ℕ),
      (consAt i x L).getD j [] = if j = i ∧ j < L.length then x :: L.getD j [] else L.getD j []
  | [], j => by simp [consAt]
  | l :: ls, j => by
    cases i with
    | zero =>
      cases j with
      | zero => simp [consAt]
      | succ j' => simp [consAt]
    | succ i' =>
      cases j with
      | zero => simp [consAt]
      | succ j' =>
        simp only [consAt, List.getD_cons_succ, List.length_cons, Nat.succ_inj,
          Nat.succ_lt_succ_iff]
        exact consAt_getD i' x ls j'

private def initOps (id : BaseId) : OpsState :=
  let v := baseV id
  let B := baseSpecOf id
  { n := v
    nbrs := (List.finRange v).map (fun u =>
      ((List.finRange v).filter (fun w => baseAdj B u w)).map Fin.val)
    faces := B.faces.map (fun f => (f.1.1, f.2.1.1, f.2.2.1)) }

private def stepOps (st : OpsState) (idx : ℕ) : OpsState :=
  match st.faces[idx]? with
  | none => st
  | some (a, b, c) =>
    let nbrs1 := consAt c st.n (consAt b st.n (consAt a st.n st.nbrs))
    { n := st.n + 1
      nbrs := nbrs1 ++ [[a, b, c]]
      faces := st.faces.eraseIdx idx ++ [(a, b, st.n), (b, c, st.n), (c, a, st.n)] }

private def opsValid : OpsState → List ℕ → Bool
  | _, [] => true
  | st, idx :: rest => decide (idx < st.faces.length) && opsValid (stepOps st idx) rest

private def runOps (id : BaseId) (ops : List ℕ) : OpsState :=
  ops.foldl stepOps (initOps id)

private def MatchesState {n : ℕ} (st : OpsState) (S : PlaneState n) : Prop :=
  st.n = n ∧
  st.nbrs.length = n ∧
  st.faces = S.faces.map (fun f => (f.1.1, f.2.1.1, f.2.2.1)) ∧
  ∀ u : Fin n,
    (st.nbrs.getD u.1 []).Nodup ∧
    (∀ x ∈ st.nbrs.getD u.1 [], x < n) ∧
    (∀ w : Fin n, w.1 ∈ st.nbrs.getD u.1 [] ↔ S.G.Adj u w)

private lemma initOps_matches (id : BaseId) : MatchesState (initOps id) (baseState id) := by
  let v := baseV id
  let B := baseSpecOf id
  have hS_G : ∀ u w : Fin v, (baseState id).G.Adj u w ↔ baseAdj B u w = true :=
    baseSpec_to_planeState_adj (baseSpecOf id) (baseSpecOf_ok id)
  have hS_F : (baseState id).faces = B.faces :=
    baseSpec_to_planeState_faces (baseSpecOf id) (baseSpecOf_ok id)
  refine ⟨rfl, by simp [initOps], by rw [hS_F]; rfl, fun u => ?_⟩
  have hget : (initOps id).nbrs.getD u.1 [] =
      ((List.finRange v).filter (fun w => baseAdj B u w)).map Fin.val := by
    have hlt : u.1 < (List.finRange v).length := by rw [List.length_finRange]; exact u.2
    rw [List.getD_eq_getElem?_getD]
    dsimp only [initOps]
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
      List.getElem_finRange]
    rfl
  rw [hget]
  refine ⟨((List.nodup_finRange v).filter _).map Fin.val_injective, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    exact w.2
  · intro w
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, hS_G]
    constructor
    · rintro ⟨w', hw', hval⟩
      have : w' = w := Fin.ext hval
      subst this; exact hw'
    · intro hw; exact ⟨w, hw, rfl⟩

private lemma stepOps_matches {n : ℕ} {st : OpsState} {S : PlaneState n}
    (hm : MatchesState st S) {idx : ℕ} (hidx : idx < st.faces.length) :
    MatchesState (stepOps st idx) (subdivideState S idx (by
      have := hm.2.2.1; rw [this, List.length_map] at hidx; exact hidx)) := by
  rcases hm with ⟨hn, hlen, hfaces, hnbr⟩
  have hidxS : idx < S.faces.length := by rw [hfaces, List.length_map] at hidx; exact hidx
  let f := S.faces[idx]
  let a := f.1; let b := f.2.1; let c := f.2.2
  have hfv := S.face_valid f (List.getElem_mem hidxS)
  have hab : a ≠ b := hfv.1
  have hbc : b ≠ c := hfv.2.1
  have hca : c ≠ a := hfv.2.2.1
  have hgetF : st.faces[idx]? = some (a.1, b.1, c.1) := by
    rw [hfaces, List.getElem?_map, List.getElem?_eq_getElem hidxS]; rfl
  have hst' : stepOps st idx =
      { n := n + 1
        nbrs := consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs)) ++ [[a.1, b.1, c.1]]
        faces := st.faces.eraseIdx idx ++ [(a.1, b.1, n), (b.1, c.1, n), (c.1, a.1, n)] } := by
    unfold stepOps; rw [hgetF, hn]
  rw [hst']
  have hlen1 : (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs))).length = n := by
    rw [consAt_length, consAt_length, consAt_length, hlen]
  refine ⟨rfl, by simp [hlen1], ?_, ?_⟩
  · change st.faces.eraseIdx idx ++ [(a.1, b.1, n), (b.1, c.1, n), (c.1, a.1, n)] =
      ((S.faces.eraseIdx idx).map castFace ++
        [(a.castSucc, b.castSucc, Fin.last n),
         (b.castSucc, c.castSucc, Fin.last n),
         (c.castSucc, a.castSucc, Fin.last n)]).map (fun g => (g.1.1, g.2.1.1, g.2.2.1))
    rw [List.map_append, List.map_map, hfaces, List.eraseIdx_map]
    rfl
  · intro u
    induction u using Fin.lastCases with
    | last =>
      have hgetL : (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs)) ++ [[a.1, b.1, c.1]]).getD
          (Fin.last n).1 [] = [a.1, b.1, c.1] := by
        rw [Fin.val_last, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs))).length ≤ n),
          hlen1, Nat.sub_self]
        rfl
      rw [hgetL]
      refine ⟨?_, ?_, ?_⟩
      · simp [Fin.val_inj, hab, hbc, hca.symm]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · intro w
        change w.1 ∈ [a.1, b.1, c.1] ↔ (addStarGraph S.G a b c).Adj (Fin.last n) w
        induction w using Fin.lastCases with
        | last =>
          simp only [addStarGraph_adj_last_last, iff_false, List.mem_cons, List.not_mem_nil,
            or_false, Fin.val_last, not_or]
          exact ⟨by omega, by omega, by omega⟩
        | cast w' =>
          rw [addStarGraph_adj_last_left]
          simp [Fin.val_castSucc, Fin.ext_iff]
    | cast u' =>
      have hgetC : (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs)) ++ [[a.1, b.1, c.1]]).getD
          u'.castSucc.1 [] =
          (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs))).getD u'.1 [] := by
        simp only [Fin.val_castSucc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : u'.1 < (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs))).length)]
      rw [hgetC]
      have hget_eval :
          (consAt c.1 n (consAt b.1 n (consAt a.1 n st.nbrs))).getD u'.1 [] =
          if u' = a ∨ u' = b ∨ u' = c then n :: st.nbrs.getD u'.1 [] else st.nbrs.getD u'.1 [] := by
        rw [consAt_getD, consAt_getD, consAt_getD]
        simp only [consAt_length, hlen, u'.2, and_true, Fin.val_inj]
        by_cases hu_c : u' = c
        · subst hu_c
          simp [hca, hbc.symm]
        · by_cases hu_b : u' = b
          · subst hu_b
            simp [hab.symm, hu_c]
          · by_cases hu_a : u' = a
            · subst hu_a
              simp [hu_b, hu_c]
            · simp [hu_a, hu_b, hu_c]
      rw [hget_eval]
      obtain ⟨hnd, hlt, hadj⟩ := hnbr u'
      have hn_not : n ∉ st.nbrs.getD u'.1 [] := fun hmem => Nat.lt_irrefl n (hlt n hmem)
      split_ifs with hmem_abc
      · refine ⟨List.nodup_cons.mpr ⟨hn_not, hnd⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_succ_of_lt (hlt x hx')
        · intro w
          change w.1 ∈ n :: st.nbrs.getD u'.1 [] ↔ (addStarGraph S.G a b c).Adj u'.castSucc w
          induction w using Fin.lastCases with
          | last =>
            rw [addStarGraph_adj_last_right]
            simp [Fin.val_last, hmem_abc]
          | cast w' =>
            rw [addStarGraph_adj_cast, List.mem_cons, Fin.val_castSucc]
            have hne : w'.1 ≠ n := by omega
            simp only [hne, false_or]
            exact hadj w'
      · refine ⟨hnd, fun x hx => Nat.lt_succ_of_lt (hlt x hx), ?_⟩
        intro w
        change w.1 ∈ st.nbrs.getD u'.1 [] ↔ (addStarGraph S.G a b c).Adj u'.castSucc w
        induction w using Fin.lastCases with
        | last =>
          rw [addStarGraph_adj_last_right]
          simp only [Fin.val_last, hmem_abc, iff_false]
          exact hn_not
        | cast w' =>
          rw [addStarGraph_adj_cast]
          exact hadj w'

private def castPlaneState {n m : ℕ} (h : n = m) (S : PlaneState n) : PlaneState m := by
  subst h; exact S

private lemma matchesState_castPlaneState {n m : ℕ} (h : n = m) {st : OpsState} {S : PlaneState n}
    (hm : MatchesState st S) : MatchesState st (castPlaneState h S) := by
  subst h; exact hm

private lemma runOps_exists_state :
    ∀ (ops : List ℕ) {n : ℕ} (st : OpsState) (S : PlaneState n),
      MatchesState st S → opsValid st ops = true →
      ∃ S' : PlaneState (n + ops.length), MatchesState (ops.foldl stepOps st) S'
  | [], _, st, S, hm, _ => ⟨S, hm⟩
  | idx :: rest, n, st, S, hm, hval => by
    simp only [opsValid, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hm1 := stepOps_matches hm hval.1
    obtain ⟨S', hm'⟩ := runOps_exists_state rest (stepOps st idx) _ hm1 hval.2
    have heq : n + 1 + rest.length = n + (idx :: rest).length := by simp; omega
    exact ⟨castPlaneState heq S', matchesState_castPlaneState heq hm'⟩

private def graphCodeOps (st : OpsState) : List ℕ :=
  let degs := st.nbrs.map List.length
  let vKey (l : List ℕ) : ℕ :=
    (sortNat (l.map (fun w => degs.getD w 0))).foldl (fun acc d => acc * 16 + d) l.length
  sortNat (st.nbrs.map vKey)

private lemma graphCodeOps_eq_graphCodeG {n : ℕ} {st : OpsState} {S : PlaneState n}
    [DecidableRel S.G.Adj] (hm : MatchesState st S) :
    graphCodeOps st = graphCodeG S.G := by
  rcases hm with ⟨_, hlen, _, hnbr⟩
  have hlist_perm : ∀ u : Fin n,
      (st.nbrs.getD u.1 []).Perm
        (((List.finRange n).filter (fun w => decide (S.G.Adj u w))).map Fin.val) := by
    intro u
    obtain ⟨hnd, hlt, hadj⟩ := hnbr u
    have hnd2 : (((List.finRange n).filter (fun w => decide (S.G.Adj u w))).map Fin.val).Nodup :=
      ((List.nodup_finRange n).filter _).map Fin.val_injective
    rw [List.perm_ext_iff_of_nodup hnd hnd2]
    intro x
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨⟨x, hlt x hx⟩, (hadj ⟨x, hlt x hx⟩).mp hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hadj w).mpr hw
  have hdeg_eq : ∀ u : Fin n, (st.nbrs.map List.length).getD u.1 0 = degG S.G u := by
    intro u
    have hu : u.1 < st.nbrs.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu,
      Option.map_some, Option.getD_some]
    have h1 := (hlist_perm u).length_eq
    rw [List.length_map] at h1
    have hget : st.nbrs.getD u.1 [] = st.nbrs[u.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [← hget]
    exact h1
  unfold graphCodeOps graphCodeG
  dsimp only
  apply sortNat_eq_of_perm
  have hmap_eq : st.nbrs.map (fun l =>
      (sortNat (l.map (fun w => (st.nbrs.map List.length).getD w 0))).foldl
        (fun acc d => acc * 16 + d) l.length) =
      (List.finRange n).map (vKeyG S.G) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_map, hlen] at hi1
      simp only [List.getElem_map, List.getElem_finRange]
      let u : Fin n := ⟨i, hi1⟩
      have hget : st.nbrs[i] = st.nbrs.getD u.1 [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < st.nbrs.length), u]
      rw [hget]
      unfold vKeyG
      have hlen_u : (st.nbrs.getD u.1 []).length = degG S.G u := by
        have := (hlist_perm u).length_eq; rw [List.length_map] at this; exact this
      rw [hlen_u]
      congr 1
      apply sortNat_eq_of_perm
      have hp := (hlist_perm u).map (fun w => (st.nbrs.map List.length).getD w 0)
      rw [List.map_map] at hp
      have hfun : ((fun w => (st.nbrs.map List.length).getD w 0) ∘ Fin.val) = degG S.G :=
        funext hdeg_eq
      rw [hfun] at hp
      exact hp
  rw [hmap_eq]

private def checkWitnessList (n k : ℕ) (ws : List (BaseId × List ℕ)) : Bool :=
  decide (ws.length = k) &&
  ws.all (fun w => decide (baseV w.1 + w.2.length = n) && opsValid (initOps w.1) w.2) &&
  isStrictlySorted (ws.map (fun w => graphCodeOps (runOps w.1 w.2)))

private lemma hasGraphInjection_of_witnessList {n k : ℕ} (ws : List (BaseId × List ℕ))
    (hk : catalan (n - 4) = k)
    (hchk : checkWitnessList n k ws = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n - 4} n (fun e => e = 3 * n - 6) := by
  unfold checkWitnessList at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hall⟩, hsorted⟩
  have hnd_codes : (ws.map (fun w => graphCodeOps (runOps w.1 w.2))).Nodup :=
    nodup_of_isStrictlySorted hsorted
  have hst : ∀ i : Fin ws.length,
      ∃ S : PlaneState n, MatchesState (runOps (ws[i]).1 (ws[i]).2) S := by
    intro i
    have hi := hall ws[i] (List.getElem_mem i.2)
    obtain ⟨S', hm'⟩ := runOps_exists_state (ws[i]).2 (initOps (ws[i]).1)
      (baseState (ws[i]).1) (initOps_matches (ws[i]).1) hi.2
    exact ⟨castPlaneState hi.1 S', matchesState_castPlaneState hi.1 hm'⟩
  choose S_of hS_of using hst
  have hcard : Fintype.card {p : DyckWord // p.semilength = n - 4} = Fintype.card (Fin ws.length) := by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan, hk, Fintype.card_fin, hlen]
  let equiv := Fintype.equivOfCardEq hcard
  refine ⟨fun p => (S_of (equiv p)).G, ?_, ?_⟩
  · intro p
    exact ⟨(S_of (equiv p)).threeConn, planeState_hasPlaneDrawing (S_of (equiv p)), (S_of (equiv p)).edgeCard⟩
  · intro p₁ p₂ ⟨iso⟩
    classical
    have hc1 := graphCodeOps_eq_graphCodeG (hS_of (equiv p₁))
    have hc2 := graphCodeOps_eq_graphCodeG (hS_of (equiv p₂))
    have hcode_eq : graphCodeOps (runOps (ws[equiv p₁]).1 (ws[equiv p₁]).2) =
        graphCodeOps (runOps (ws[equiv p₂]).1 (ws[equiv p₂]).2) := by
      rw [hc1, hc2]; exact graphCodeG_iso iso
    have hinj : equiv p₁ = equiv p₂ := by
      have hi1 : (equiv p₁).1 < (ws.map (fun w => graphCodeOps (runOps w.1 w.2))).length := by
        simp [(equiv p₁).2]
      have hi2 : (equiv p₂).1 < (ws.map (fun w => graphCodeOps (runOps w.1 w.2))).length := by
        simp [(equiv p₂).2]
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hnd_codes (i := (equiv p₁).1) (j := (equiv p₂).1)
        (hi := hi1) (hj := hi2)).mp (by simpa using hcode_eq)
    exact equiv.injective hinj

private def witnesses4 : List (BaseId × List ℕ) := [
  (BaseId.k4, [])
]

private def witnesses5 : List (BaseId × List ℕ) := [
  (BaseId.k4, [0])
]

private def witnesses6 : List (BaseId × List ℕ) := [
  (BaseId.k4, [0, 0]), (BaseId.h6, [])
]

private def witnesses7 : List (BaseId × List ℕ) := [
  (BaseId.k4, [0, 0, 1]), (BaseId.k4, [0, 0, 2]), (BaseId.h6, [0]), (BaseId.k4, [0, 0, 0]),
  (BaseId.h7, [])
]

private def witnesses8 : List (BaseId × List ℕ) := [
  (BaseId.k4, [0, 0, 1, 4]), (BaseId.k4, [0, 0, 1, 3]), (BaseId.k4, [0, 0, 1, 5]), (BaseId.k4, [0, 0, 0, 0]),
  (BaseId.h6, [0, 6]), (BaseId.k4, [0, 0, 0, 1]), (BaseId.k4, [0, 0, 2, 5]), (BaseId.h6, [0, 2]),
  (BaseId.h6, [0, 1]), (BaseId.h7, [0]), (BaseId.h6, [0, 0]), (BaseId.h8t, []),
  (BaseId.h8b, []), (BaseId.h8, [])
]

private def witnesses9 : List (BaseId × List ℕ) := [
  (BaseId.k4, [0, 0, 1, 4, 7]), (BaseId.k4, [0, 0, 1, 3, 7]), (BaseId.k4, [0, 0, 1, 4, 5]), (BaseId.k4, [0, 0, 0, 1, 10]),
  (BaseId.k4, [0, 0, 0, 0, 9]), (BaseId.h6, [0, 6, 9]), (BaseId.k4, [0, 0, 1, 3, 6]), (BaseId.k4, [0, 0, 1, 3, 5]),
  (BaseId.k4, [0, 0, 0, 1, 9]), (BaseId.k4, [0, 0, 0, 0, 3]), (BaseId.h6, [0, 2, 5]), (BaseId.h6, [0, 1, 7]),
  (BaseId.h7, [0, 9]), (BaseId.k4, [0, 0, 0, 0, 2]), (BaseId.k4, [0, 0, 0, 0, 4]), (BaseId.h6, [0, 1, 5]),
  (BaseId.h6, [0, 0, 5]), (BaseId.h7, [0, 8]), (BaseId.k4, [0, 0, 0, 1, 3]), (BaseId.k4, [0, 0, 0, 1, 7]),
  (BaseId.k4, [0, 0, 1, 5, 5]), (BaseId.k4, [0, 0, 0, 0, 8]), (BaseId.h6, [0, 0, 6]), (BaseId.h8t, [0]),
  (BaseId.h6, [0, 6, 8]), (BaseId.k4, [0, 0, 0, 1, 4]), (BaseId.k4, [0, 0, 0, 1, 8]), (BaseId.h7, [0, 6]),
  (BaseId.h6, [0, 0, 1]), (BaseId.h8, [0]), (BaseId.h7, [0, 1]), (BaseId.h8b, [0]),
  (BaseId.h6, [0, 1, 2]), (BaseId.h7, [0, 3]), (BaseId.h8, [1]), (BaseId.k4, [0, 0, 0, 0, 0]),
  (BaseId.h6, [0, 0, 0]), (BaseId.h6, [0, 6, 6]), (BaseId.h7, [0, 0]), (BaseId.k4, [0, 0, 0, 1, 1]),
  (BaseId.h7, [0, 4]), (BaseId.h9, [])
]

private def witnesses10a : List (BaseId × List ℕ) := [
  (BaseId.h6, [0, 6, 9, 11]), (BaseId.k4, [0, 0, 0, 0, 2, 9]), (BaseId.h6, [0, 2, 5, 11]), (BaseId.h6, [0, 1, 7, 11]),
  (BaseId.h6, [0, 1, 5, 12]), (BaseId.h6, [0, 0, 5, 12]), (BaseId.h7, [0, 9, 11]), (BaseId.h7, [0, 8, 11]),
  (BaseId.k4, [0, 0, 0, 0, 2, 8]), (BaseId.h6, [0, 1, 5, 11]), (BaseId.h6, [0, 0, 5, 11]), (BaseId.h6, [0, 0, 6, 11]),
  (BaseId.h8t, [0, 11]), (BaseId.h6, [0, 6, 9, 12]), (BaseId.h7, [0, 8, 12]), (BaseId.h6, [0, 6, 8, 11]),
  (BaseId.h6, [0, 2, 5, 7]), (BaseId.h6, [0, 2, 5, 8]), (BaseId.h6, [0, 1, 7, 8]), (BaseId.h6, [0, 1, 5, 8]),
  (BaseId.h7, [0, 6, 8]), (BaseId.h7, [0, 1, 8]), (BaseId.h6, [0, 0, 1, 10]), (BaseId.h8, [0, 12]),
  (BaseId.h8b, [0, 11]), (BaseId.h6, [0, 0, 5, 8]), (BaseId.k4, [0, 0, 0, 0, 2, 5]), (BaseId.h6, [0, 0, 1, 4]),
  (BaseId.h7, [0, 6, 7]), (BaseId.h7, [0, 6, 9]), (BaseId.h6, [0, 1, 2, 5]), (BaseId.h6, [0, 0, 1, 11]),
  (BaseId.h7, [0, 3, 7]), (BaseId.h6, [0, 0, 0, 6]), (BaseId.h7, [0, 3, 8]), (BaseId.k4, [0, 0, 0, 0, 3, 3]),
  (BaseId.k4, [0, 0, 0, 0, 0, 4]), (BaseId.h7, [0, 0, 8]), (BaseId.h6, [0, 6, 6, 9]), (BaseId.h8, [0, 10]),
  (BaseId.h8, [1, 12]), (BaseId.h8, [1, 10]), (BaseId.h6, [0, 1, 5, 7]), (BaseId.h6, [0, 1, 5, 9])
]

private def witnesses10b : List (BaseId × List ℕ) := [
  (BaseId.h6, [0, 0, 5, 7]), (BaseId.k4, [0, 0, 0, 0, 2, 7]), (BaseId.h6, [0, 0, 5, 9]), (BaseId.h7, [0, 1, 7]),
  (BaseId.h7, [0, 1, 9]), (BaseId.k4, [0, 0, 0, 0, 0, 2]), (BaseId.k4, [0, 0, 0, 0, 0, 6]), (BaseId.k4, [0, 0, 0, 0, 0, 1]),
  (BaseId.h6, [0, 0, 0, 4]), (BaseId.h7, [0, 0, 9]), (BaseId.h6, [0, 6, 6, 8]), (BaseId.h6, [0, 6, 9, 10]),
  (BaseId.h8b, [0, 10]), (BaseId.k4, [0, 0, 0, 0, 2, 4]), (BaseId.h8t, [0, 3]), (BaseId.h6, [0, 2, 5, 10]),
  (BaseId.h6, [0, 0, 1, 9]), (BaseId.h6, [0, 0, 1, 5]), (BaseId.h6, [0, 1, 7, 10]), (BaseId.h6, [0, 0, 1, 7]),
  (BaseId.h6, [0, 1, 2, 4]), (BaseId.h7, [0, 3, 9]), (BaseId.h6, [0, 0, 0, 8]), (BaseId.h7, [0, 4, 7]),
  (BaseId.h7, [0, 4, 8]), (BaseId.h7, [0, 9, 10]), (BaseId.h8, [1, 11]), (BaseId.h8t, [0, 1]),
  (BaseId.h8t, [0, 2]), (BaseId.h6, [0, 1, 5, 10]), (BaseId.h6, [0, 0, 0, 7]), (BaseId.h6, [0, 0, 0, 5]),
  (BaseId.h6, [0, 0, 5, 10]), (BaseId.h6, [0, 6, 6, 7]), (BaseId.k4, [0, 0, 0, 0, 0, 5]), (BaseId.h7, [0, 0, 7]),
  (BaseId.h7, [0, 8, 10]), (BaseId.h8t, [0, 4]), (BaseId.h6, [0, 0, 6, 9]), (BaseId.k4, [0, 0, 0, 0, 0, 3]),
  (BaseId.h6, [0, 0, 6, 10]), (BaseId.h8t, [0, 10]), (BaseId.h6, [0, 6, 8, 10]), (BaseId.h6, [0, 2, 5, 5])
]

private def witnesses10c : List (BaseId × List ℕ) := [
  (BaseId.h8, [0, 3]), (BaseId.h8, [0, 4]), (BaseId.h7, [0, 0, 6]), (BaseId.h9, [4]),
  (BaseId.h8b, [0, 7]), (BaseId.h8b, [0, 8]), (BaseId.h7, [0, 1, 2]), (BaseId.h6, [0, 1, 5, 6]),
  (BaseId.h8, [0, 2]), (BaseId.h7, [0, 1, 3]), (BaseId.h9, [0]), (BaseId.h8b, [0, 1]),
  (BaseId.h8b, [0, 2]), (BaseId.h6, [0, 1, 5, 5]), (BaseId.h7, [0, 0, 1]), (BaseId.h6, [0, 6, 8, 8]),
  (BaseId.h8, [1, 5]), (BaseId.h8, [1, 9]), (BaseId.h7, [0, 0, 2]), (BaseId.h8, [0, 1]),
  (BaseId.h6, [0, 0, 0, 1]), (BaseId.h7, [0, 1, 4]), (BaseId.h6, [0, 0, 0, 0]), (BaseId.h6, [0, 6, 9, 9]),
  (BaseId.h8b, [0, 4]), (BaseId.h8, [1, 6]), (BaseId.h8, [1, 4]), (BaseId.h7, [0, 8, 8]),
  (BaseId.h8, [0, 0]), (BaseId.h9, [3]), (BaseId.h9, [1]), (BaseId.h7, [0, 0, 0]),
  (BaseId.h7, [0, 8, 9]), (BaseId.h8b, [0, 0]), (BaseId.h6, [0, 0, 5, 5]), (BaseId.h6, [0, 0, 0, 3]),
  (BaseId.h6, [0, 0, 5, 6]), (BaseId.h8, [1, 2]), (BaseId.h7, [0, 0, 3]), (BaseId.h8t, [0, 0]),
  (BaseId.h6, [0, 0, 1, 1]), (BaseId.h8b, [0, 5]), (BaseId.h8, [1, 1]), (BaseId.h6, [0, 6, 6, 6])
]

private lemma checkWitnessList_append {n k₁ k₂ : ℕ} {w₁ w₂ : List (BaseId × List ℕ)}
    (h1 : checkWitnessList n k₁ w₁ = true) (h2 : checkWitnessList n k₂ w₂ = true)
    (hlink : (match (w₁.map (fun w => graphCodeOps (runOps w.1 w.2))).getLast?,
                    (w₂.map (fun w => graphCodeOps (runOps w.1 w.2))).head? with
              | some a, some b => listLt a b
              | _, _ => true) = true) :
    checkWitnessList n (k₁ + k₂) (w₁ ++ w₂) = true := by
  unfold checkWitnessList at h1 h2 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.all_append,
    List.map_append] at h1 h2 ⊢
  exact ⟨⟨by omega, ⟨h1.1.2, h2.1.2⟩⟩, isStrictlySorted_append h1.2 h2.2 hlink⟩

private lemma catalan_val_0 : catalan 0 = 1 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_1 : catalan 1 = 1 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_2 : catalan 2 = 2 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_3 : catalan 3 = 5 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_4 : catalan 4 = 14 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_5 : catalan 5 = 42 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide
private lemma catalan_val_6 : catalan 6 = 132 := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide

private lemma small_case_4 : HasGraphInjection {p : DyckWord // p.semilength = 4 - 4} 4 (fun e => e = 3 * 4 - 6) :=
  hasGraphInjection_of_witnessList witnesses4 catalan_val_0 (by decide)
private lemma small_case_5 : HasGraphInjection {p : DyckWord // p.semilength = 5 - 4} 5 (fun e => e = 3 * 5 - 6) :=
  hasGraphInjection_of_witnessList witnesses5 catalan_val_1 (by decide)
private lemma small_case_6 : HasGraphInjection {p : DyckWord // p.semilength = 6 - 4} 6 (fun e => e = 3 * 6 - 6) :=
  hasGraphInjection_of_witnessList witnesses6 catalan_val_2 (by decide)
private lemma small_case_7 : HasGraphInjection {p : DyckWord // p.semilength = 7 - 4} 7 (fun e => e = 3 * 7 - 6) :=
  hasGraphInjection_of_witnessList witnesses7 catalan_val_3 (by decide)
private lemma small_case_8 : HasGraphInjection {p : DyckWord // p.semilength = 8 - 4} 8 (fun e => e = 3 * 8 - 6) :=
  hasGraphInjection_of_witnessList witnesses8 catalan_val_4 (by decide)
private lemma small_case_9 : HasGraphInjection {p : DyckWord // p.semilength = 9 - 4} 9 (fun e => e = 3 * 9 - 6) :=
  hasGraphInjection_of_witnessList witnesses9 catalan_val_5 (by decide)
private lemma small_case_10 : HasGraphInjection {p : DyckWord // p.semilength = 10 - 4} 10 (fun e => e = 3 * 10 - 6) := by
  have hab : checkWitnessList 10 (44 + 44) (witnesses10a ++ witnesses10b) = true :=
    checkWitnessList_append (by decide) (by decide) (by decide)
  have habc : checkWitnessList 10 (44 + 44 + 44) ((witnesses10a ++ witnesses10b) ++ witnesses10c) = true :=
    checkWitnessList_append hab (by decide) (by decide)
  exact hasGraphInjection_of_witnessList ((witnesses10a ++ witnesses10b) ++ witnesses10c) catalan_val_6 habc

/- ## Section 4: Ternary tree stacking, 4-core rigidity, unique decoder, and automorphism bounds -/

private inductive TTree : Type
  | leaf : TTree
  | node : TTree → TTree → TTree → TTree
  deriving DecidableEq

private def TTree.size : TTree → ℕ
  | .leaf => 0
  | .node t₁ t₂ t₃ => 1 + t₁.size + t₂.size + t₃.size

private lemma map_finRange_val (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private lemma map_finRange_eq_map_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i => f i.1) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

private lemma flatMap_finRange_eq_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.1) = (List.range n).flatMap f := by
  have h : ∀ L : List (Fin n), L.flatMap (fun i => f i.1) = (L.map Fin.val).flatMap f := by
    intro L; induction L with | nil => rfl | cons x xs ih => simp [ih]
  rw [h, map_finRange_val]

private def T_rec : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    ((List.finRange (m + 1)).map fun a =>
      ((List.finRange (m + 1 - a.1)).map fun b =>
        T_rec a.1 * T_rec b.1 * T_rec (m - a.1 - b.1)).sum).sum
termination_by m => m
decreasing_by
  · exact a.2
  · have := a.2; have := b.2; omega
  · have := a.2; have := b.2; omega

private lemma T_rec_succ (m : ℕ) :
    T_rec (m + 1) =
    ((List.range (m + 1)).map fun a =>
      ((List.range (m + 1 - a)).map fun b =>
        T_rec a * T_rec b * T_rec (m - a - b)).sum).sum := by
  rw [T_rec]
  congr 1
  rw [map_finRange_eq_map_range (m + 1) (fun a =>
    ((List.finRange (m + 1 - a)).map fun b => T_rec a * T_rec b.1 * T_rec (m - a - b.1)).sum)]
  apply List.map_congr_left
  intro a _
  congr 1
  exact map_finRange_eq_map_range (m + 1 - a) (fun b => T_rec a * T_rec b * T_rec (m - a - b))

private def F_rec : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | f + 1, m =>
    ((List.range (m + 1)).map fun k => T_rec k * F_rec f (m - k)).sum

private def allTrees : ℕ → List TTree
  | 0 => [.leaf]
  | m + 1 =>
    (List.finRange (m + 1)).flatMap fun a =>
      (List.finRange (m + 1 - a.1)).flatMap fun b =>
        (allTrees a.1).flatMap fun t₁ =>
          (allTrees b.1).flatMap fun t₂ =>
            (allTrees (m - a.1 - b.1)).map fun t₃ => TTree.node t₁ t₂ t₃
termination_by m => m
decreasing_by
  · have := a.2; have := b.2; omega
  · have := a.2; have := b.2; omega
  · exact a.2

private lemma allTrees_succ (m : ℕ) :
    allTrees (m + 1) =
    (List.range (m + 1)).flatMap fun a =>
      (List.range (m + 1 - a)).flatMap fun b =>
        (allTrees a).flatMap fun t₁ =>
          (allTrees b).flatMap fun t₂ =>
            (allTrees (m - a - b)).map fun t₃ => TTree.node t₁ t₂ t₃ := by
  rw [allTrees]
  rw [flatMap_finRange_eq_flatMap_range (m + 1) (fun a =>
    (List.finRange (m + 1 - a)).flatMap fun b =>
      (allTrees a).flatMap fun t₁ =>
        (allTrees b.1).flatMap fun t₂ =>
          (allTrees (m - a - b.1)).map fun t₃ => TTree.node t₁ t₂ t₃)]
  congr 1
  funext a
  exact flatMap_finRange_eq_flatMap_range (m + 1 - a) (fun b =>
    (allTrees a).flatMap fun t₁ =>
      (allTrees b).flatMap fun t₂ =>
        (allTrees (m - a - b)).map fun t₃ => TTree.node t₁ t₂ t₃)

private lemma allTrees_mem : ∀ (m : ℕ) (t : TTree), t ∈ allTrees m ↔ t.size = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      intro t
      cases t <;> simp [allTrees, TTree.size]
    | succ m =>
      intro t
      rw [allTrees_succ]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, b, hb, t₁, ht₁, t₂, ht₂, t₃, ht₃, rfl⟩
        have h1 := (ih a (by omega) t₁).mp ht₁
        have h2 := (ih b (by omega) t₂).mp ht₂
        have h3 := (ih (m - a - b) (by omega) t₃).mp ht₃
        simp only [TTree.size]; omega
      · intro hsz
        cases t with
        | leaf => simp [TTree.size] at hsz
        | node t₁ t₂ t₃ =>
          simp only [TTree.size] at hsz
          refine ⟨t₁.size, by omega, t₂.size, by omega,
            t₁, (ih t₁.size (by omega) t₁).mpr rfl,
            t₂, (ih t₂.size (by omega) t₂).mpr rfl,
            t₃, (ih (m - t₁.size - t₂.size) (by omega) t₃).mpr (by omega), rfl⟩

private lemma allTrees_nodup : ∀ m : ℕ, (allTrees m).Nodup := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [allTrees]
    | succ m =>
      rw [allTrees_succ]
      rw [List.nodup_flatMap]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [List.mem_range] at ha
        rw [List.nodup_flatMap]
        refine ⟨fun b hb => ?_, ?_⟩
        · rw [List.mem_range] at hb
          rw [List.nodup_flatMap]
          refine ⟨fun t₁ ht₁ => ?_, ?_⟩
          · rw [List.nodup_flatMap]
            refine ⟨fun t₂ ht₂ => ?_, ?_⟩
            · exact (ih (m - a - b) (by omega)).map (fun _ _ h => by cases h; rfl)
            · refine (ih b (by omega)).imp_of_mem (fun {t₂ t₂'} _ _ hne => ?_)
              change List.Disjoint _ _; rw [List.disjoint_left]
              intro x hx1 hx2
              rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
              rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
              cases heq; exact hne rfl
          · refine (ih a (by omega)).imp_of_mem (fun {t₁ t₁'} _ _ hne => ?_)
            change List.Disjoint _ _; rw [List.disjoint_left]
            intro x hx1 hx2
            rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1'⟩
            rcases List.mem_map.mp hx1' with ⟨_, _, rfl⟩
            rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2'⟩
            rcases List.mem_map.mp hx2' with ⟨_, _, heq⟩
            cases heq; exact hne rfl
        · refine (List.nodup_range (n := m + 1 - a)).imp_of_mem (fun {b b'} hb hb' hne => ?_)
          change List.Disjoint _ _; rw [List.disjoint_left]
          intro x hx1 hx2
          rcases List.mem_flatMap.mp hx1 with ⟨t₁, _, hx1'⟩
          rcases List.mem_flatMap.mp hx1' with ⟨t₂, ht₂, hx1''⟩
          rcases List.mem_map.mp hx1'' with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2'⟩
          rcases List.mem_flatMap.mp hx2' with ⟨t₂', ht₂', hx2''⟩
          rcases List.mem_map.mp hx2'' with ⟨_, _, heq⟩
          cases heq
          have h1 := (allTrees_mem b t₂).mp ht₂
          have h2 := (allTrees_mem b' t₂).mp ht₂'
          exact hne (by omega)
      · refine (List.nodup_range (n := m + 1)).imp_of_mem (fun {a a'} ha ha' hne => ?_)
        change List.Disjoint _ _; rw [List.disjoint_left]
        intro x hx1 hx2
        rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1'⟩
        rcases List.mem_flatMap.mp hx1' with ⟨t₁, ht₁, hx1''⟩
        rcases List.mem_flatMap.mp hx1'' with ⟨_, _, hx1'''⟩
        rcases List.mem_map.mp hx1''' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2'⟩
        rcases List.mem_flatMap.mp hx2' with ⟨t₁', ht₁', hx2''⟩
        rcases List.mem_flatMap.mp hx2'' with ⟨_, _, hx2'''⟩
        rcases List.mem_map.mp hx2''' with ⟨_, _, heq⟩
        cases heq
        have h1 := (allTrees_mem a t₁).mp ht₁
        have h2 := (allTrees_mem a' t₁).mp ht₁'
        exact hne (by omega)

private lemma allTrees_length : ∀ m : ℕ, (allTrees m).length = T_rec m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [allTrees, T_rec]
    | succ m =>
      rw [allTrees_succ, T_rec_succ, List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.mem_range] at ha
      rw [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [List.mem_range] at hb
      rw [List.length_flatMap]
      have hconst : ∀ t₁ ∈ allTrees a,
          ((allTrees b).flatMap fun t₂ =>
            (allTrees (m - a - b)).map fun t₃ => TTree.node t₁ t₂ t₃).length =
            T_rec b * T_rec (m - a - b) := by
        intro t₁ _
        rw [List.length_flatMap]
        have hconst2 : ∀ t₂ ∈ allTrees b,
            ((allTrees (m - a - b)).map fun t₃ => TTree.node t₁ t₂ t₃).length =
              T_rec (m - a - b) := by
          intro t₂ _
          rw [List.length_map, ih (m - a - b) (by omega)]
        rw [List.map_congr_left hconst2, List.map_const', List.sum_replicate, smul_eq_mul,
          ih b (by omega)]
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul,
        ih a (by omega), Nat.mul_assoc]

private def allTuples : ℕ → ℕ → List (List TTree)
  | 0, m => if m = 0 then [[]] else []
  | f + 1, m =>
    (List.range (m + 1)).flatMap fun k =>
      (allTrees k).flatMap fun t =>
        (allTuples f (m - k)).map fun rest => t :: rest

private lemma allTuples_mem : ∀ (f m : ℕ) (τ : List TTree),
    τ ∈ allTuples f m ↔ τ.length = f ∧ (τ.map TTree.size).sum = m
  | 0, m, τ => by
    unfold allTuples
    split_ifs with hm
    · subst hm; cases τ <;> simp
    · cases τ <;> simp [Ne.symm hm]
  | f + 1, m, τ => by
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, t, ht, rest, hrest, rfl⟩
      have ht_sz := (allTrees_mem k t).mp ht
      have hrest_m := (allTuples_mem f (m - k) rest).mp hrest
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      exact ⟨by omega, by omega⟩
    · rintro ⟨hlen, hsum⟩
      cases τ with
      | nil => simp at hlen
      | cons t rest =>
        simp only [List.length_cons, Nat.succ_inj, List.map_cons, List.sum_cons] at hlen hsum
        refine ⟨t.size, by omega, t, (allTrees_mem t.size t).mpr rfl,
          rest, (allTuples_mem f (m - t.size) rest).mpr ⟨hlen, by omega⟩, rfl⟩

private lemma allTuples_nodup : ∀ (f m : ℕ), (allTuples f m).Nodup
  | 0, m => by unfold allTuples; split_ifs <;> simp
  | f + 1, m => by
    rw [allTuples, List.nodup_flatMap]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun t _ => (allTuples_nodup f (m - k)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine (allTrees_nodup k).imp_of_mem (fun {t t'} _ _ hne => ?_)
      change List.Disjoint _ _; rw [List.disjoint_left]
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm
    · refine (List.nodup_range (n := m + 1)).imp_of_mem (fun {k k'} _ _ hne => ?_)
      change List.Disjoint _ _; rw [List.disjoint_left]
      intro x hx1 hx2
      rcases List.mem_flatMap.mp hx1 with ⟨t, ht, hx1'⟩
      rcases List.mem_map.mp hx1' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hx2 with ⟨t', ht', hx2'⟩
      rcases List.mem_map.mp hx2' with ⟨_, _, heq⟩
      have ht_eq := (List.cons.inj heq).1
      rw [ht_eq] at ht'
      have h1 := (allTrees_mem k t).mp ht
      have h2 := (allTrees_mem k' t).mp ht'
      exact hne (by omega)

private lemma allTuples_length : ∀ (f m : ℕ), (allTuples f m).length = F_rec f m
  | 0, m => by unfold allTuples F_rec; split_ifs <;> rfl
  | f + 1, m => by
    rw [allTuples, F_rec, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [List.length_flatMap]
    have hconst : ∀ t ∈ allTrees k,
        ((allTuples f (m - k)).map fun rest => t :: rest).length = F_rec f (m - k) := by
      intro t _
      rw [List.length_map, allTuples_length f (m - k)]
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul,
      allTrees_length k]

private abbrev TTuple (f m : ℕ) := { τ : List TTree // τ ∈ allTuples f m }

private lemma card_TTuple (f m : ℕ) : Fintype.card (TTuple f m) = F_rec f m := by
  classical
  have h1 : Fintype.card (TTuple f m) = (allTuples f m).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨τ, hτ⟩ => ⟨τ, List.mem_toFinset.mpr hτ⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨τ, List.mem_toFinset.mp hτ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, List.toFinset_card_of_nodup (allTuples_nodup f m), allTuples_length]

/- ### 4-core and its invariance under graph isomorphisms and stellar subdivisions -/

private def core4 {V : Type*} (G : SimpleGraph V) : Set V :=
  { v | ∃ S : Set V, v ∈ S ∧ ∀ u ∈ S, 4 ≤ (S ∩ G.neighborSet u).ncard }

private lemma core4_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (v : V) : v ∈ core4 G₁ ↔ e v ∈ core4 G₂ := by
  constructor
  · rintro ⟨S, hvS, hdeg⟩
    refine ⟨e '' S, ⟨v, hvS, rfl⟩, ?_⟩
    rintro _ ⟨u, huS, rfl⟩
    have heq : (e '' S) ∩ G₂.neighborSet (e u) = e '' (S ∩ G₁.neighborSet u) := by
      ext y
      constructor
      · rintro ⟨⟨z, hzS, rfl⟩, hy⟩; exact ⟨z, ⟨hzS, e.map_rel_iff.mp hy⟩, rfl⟩
      · rintro ⟨z, ⟨hzS, hzu⟩, rfl⟩; exact ⟨⟨z, hzS, rfl⟩, e.map_rel_iff.mpr hzu⟩
    rw [heq, Set.ncard_image_of_injective _ e.injective]
    exact hdeg u huS
  · rintro ⟨S, hvS, hdeg⟩
    refine ⟨e.symm '' S, ⟨e v, hvS, e.symm_apply_apply v⟩, ?_⟩
    rintro _ ⟨u, huS, rfl⟩
    have heq : (e.symm '' S) ∩ G₁.neighborSet (e.symm u) = e.symm '' (S ∩ G₂.neighborSet u) := by
      ext y
      constructor
      · rintro ⟨⟨z, hzS, rfl⟩, hy⟩; exact ⟨z, ⟨hzS, e.symm.map_rel_iff.mp hy⟩, rfl⟩
      · rintro ⟨z, ⟨hzS, hzu⟩, rfl⟩; exact ⟨⟨z, hzS, rfl⟩, e.symm.map_rel_iff.mpr hzu⟩
    rw [heq, Set.ncard_image_of_injective _ e.symm.injective]
    exact hdeg u huS

private lemma core4_iso_image {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : e '' core4 G₁ = core4 G₂ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (core4_iso e x).mp hx
  · intro hy; exact ⟨e.symm y, (core4_iso e (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩

private lemma core4_addStarGraph {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    core4 (addStarGraph G a b c) = Fin.castSucc '' core4 G := by
  ext x
  constructor
  · rintro ⟨S, hxS, hdeg⟩
    have hlast_not : Fin.last n ∉ S := by
      intro hmem
      have h4 := hdeg (Fin.last n) hmem
      have hsub : S ∩ (addStarGraph G a b c).neighborSet (Fin.last n) ⊆
          ({a.castSucc, b.castSucc, c.castSucc} : Set (Fin (n + 1))) := by
        intro y ⟨_, hy⟩
        induction y using Fin.lastCases with
        | last => exact (addStarGraph_adj_last_last G a b c hy).elim
        | cast y' =>
          rw [SimpleGraph.mem_neighborSet, addStarGraph_adj_last_left] at hy
          rcases hy with rfl | rfl | rfl <;> simp
      have hle1 : (S ∩ (addStarGraph G a b c).neighborSet (Fin.last n)).ncard ≤
          ({a.castSucc, b.castSucc, c.castSucc} : Set (Fin (n + 1))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 : ({a.castSucc, b.castSucc, c.castSucc} : Set (Fin (n + 1))).ncard ≤ 3 := by
        calc ({a.castSucc, b.castSucc, c.castSucc} : Set (Fin (n + 1))).ncard
            ≤ ({b.castSucc, c.castSucc} : Set (Fin (n + 1))).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ (({c.castSucc} : Set (Fin (n + 1))).ncard + 1) + 1 :=
              Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
          _ = 3 := by simp
      omega
    induction x using Fin.lastCases with
    | last => exact (hlast_not hxS).elim
    | cast x' =>
      refine ⟨x', ?_, rfl⟩
      let S₀ : Set (Fin n) := { u | u.castSucc ∈ S }
      refine ⟨S₀, hxS, fun u hu => ?_⟩
      have h4 := hdeg u.castSucc hu
      have heq : S ∩ (addStarGraph G a b c).neighborSet u.castSucc =
          Fin.castSucc '' (S₀ ∩ G.neighborSet u) := by
        ext y
        induction y using Fin.lastCases with
        | last =>
          simp only [Set.mem_inter_iff, hlast_not, false_and, Set.mem_image,
            Fin.castSucc_ne_last, and_false, exists_false]
        | cast y' =>
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, addStarGraph_adj_cast,
            Set.mem_image, Fin.castSucc_inj, exists_eq_right, S₀, Set.mem_ofPred_eq]
      rw [heq, Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at h4
      exact h4
  · rintro ⟨x', ⟨S₀, hx'S, hdeg⟩, rfl⟩
    refine ⟨Fin.castSucc '' S₀, ⟨x', hx'S, rfl⟩, ?_⟩
    rintro _ ⟨u, huS, rfl⟩
    have hsub : Fin.castSucc '' (S₀ ∩ G.neighborSet u) ⊆
        (Fin.castSucc '' S₀) ∩ (addStarGraph G a b c).neighborSet u.castSucc := by
      rintro _ ⟨w, ⟨hwS, huw⟩, rfl⟩
      exact ⟨⟨w, hwS, rfl⟩, (addStarGraph_adj_cast G a b c u w).mpr huw⟩
    calc 4 ≤ (S₀ ∩ G.neighborSet u).ncard := hdeg u huS
      _ = (Fin.castSucc '' (S₀ ∩ G.neighborSet u)).ncard :=
          (Set.ncard_image_of_injective _ (Fin.castSucc_injective n)).symm
      _ ≤ ((Fin.castSucc '' S₀) ∩ (addStarGraph G a b c).neighborSet u.castSucc).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma core4_univ_of_minDeg4 {v : ℕ} {G : SimpleGraph (Fin v)}
    (hmin : ∀ u : Fin v, 4 ≤ (G.neighborSet u).ncard) : core4 G = Set.univ := by
  ext u
  simp only [Set.mem_univ, iff_true]
  exact ⟨Set.univ, Set.mem_univ u, fun w _ => by simpa using hmin w⟩

/- ### Stacking `TTree` and `List TTree` onto a `PlaneState` -/

private structure AnyState where
  n : ℕ
  S : PlaneState n

private def castFaceLE {n m : ℕ} (h : n ≤ m) (f : Fin n × Fin n × Fin n) :
    Fin m × Fin m × Fin m :=
  (Fin.castLE h f.1, Fin.castLE h f.2.1, Fin.castLE h f.2.2)

private lemma castFaceLE_comp {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) (f : Fin n × Fin n × Fin n) :
    castFaceLE h2 (castFaceLE h1 f) = castFaceLE (le_trans h1 h2) f := by
  rcases f with ⟨a, b, c⟩; rfl

private lemma castFace_eq_castFaceLE {n : ℕ} (f : Fin n × Fin n × Fin n) :
    castFace f = castFaceLE (Nat.le_succ n) f := by
  rcases f with ⟨a, b, c⟩; rfl

private lemma subdivideHead_G {n : ℕ} (S : PlaneState n) (hne : 0 < S.faces.length) :
    (subdivideHead S hne).G = addStarGraph S.G (S.faces[0]).1 (S.faces[0]).2.1 (S.faces[0]).2.2 :=
  rfl

private lemma subdivideHead_faces {n : ℕ} (S : PlaneState n) (hne : 0 < S.faces.length) :
    (subdivideHead S hne).faces =
      [((S.faces[0]).1.castSucc, (S.faces[0]).2.1.castSucc, Fin.last n),
       ((S.faces[0]).2.1.castSucc, (S.faces[0]).2.2.castSucc, Fin.last n),
       ((S.faces[0]).2.2.castSucc, (S.faces[0]).1.castSucc, Fin.last n)] ++
        S.faces.tail.map (castFaceLE (Nat.le_succ n)) := by
  unfold subdivideHead
  simp only [List.eraseIdx_zero]
  rfl

private noncomputable def stackTree :
    (t : TTree) → (A : AnyState) → (0 < A.S.faces.length) →
    { A' : AnyState //
      A'.n = A.n + t.size ∧
      ∃ hle : A.n ≤ A'.n, A'.S.faces = A.S.faces.tail.map (castFaceLE hle) }
  | .leaf, A, _ =>
    ⟨⟨A.n, dropHeadFace A.S⟩, by simp [TTree.size],
     ⟨le_refl A.n, by
       change A.S.faces.tail = A.S.faces.tail.map (castFaceLE (le_refl A.n))
       have hId : castFaceLE (le_refl A.n) = id := by funext ⟨a, b, c⟩; rfl
       rw [hId, List.map_id]⟩⟩
  | .node t₁ t₂ t₃, A, h => by
    let A₁ : AnyState := ⟨A.n + 1, subdivideHead A.S h⟩
    have hf₁ : A₁.S.faces =
        [((A.S.faces[0]).1.castSucc, (A.S.faces[0]).2.1.castSucc, Fin.last A.n),
         ((A.S.faces[0]).2.1.castSucc, (A.S.faces[0]).2.2.castSucc, Fin.last A.n),
         ((A.S.faces[0]).2.2.castSucc, (A.S.faces[0]).1.castSucc, Fin.last A.n)] ++
          A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n)) :=
      subdivideHead_faces A.S h
    have hlenA₁ : A₁.S.faces.length = 3 + A.S.faces.tail.length := by rw [hf₁]; simp; omega
    have h1 : 0 < A₁.S.faces.length := by omega
    let r₂ := stackTree t₁ A₁ h1
    have hlen₂ : r₂.1.S.faces.length = 2 + A.S.faces.tail.length := by
      rcases r₂.2.2 with ⟨_, hf₂⟩
      rw [hf₂, List.length_map, List.length_tail, hlenA₁]; omega
    have h2 : 0 < r₂.1.S.faces.length := by omega
    let r₃ := stackTree t₂ r₂.1 h2
    have hlen₃ : r₃.1.S.faces.length = 1 + A.S.faces.tail.length := by
      rcases r₃.2.2 with ⟨_, hf₃⟩
      rw [hf₃, List.length_map, List.length_tail, hlen₂]; omega
    have h3 : 0 < r₃.1.S.faces.length := by omega
    let r₄ := stackTree t₃ r₃.1 h3
    refine ⟨r₄.1, ?_, ?_⟩
    · have := r₂.2.1; have := r₃.2.1; have := r₄.2.1
      simp only [TTree.size, A₁] at *; omega
    · rcases r₂.2.2 with ⟨hle₂, hf₂⟩
      rcases r₃.2.2 with ⟨hle₃, hf₃⟩
      rcases r₄.2.2 with ⟨hle₄, hf₄⟩
      have hle : A.n ≤ r₄.1.n := le_trans (Nat.le_succ A.n) (le_trans hle₂ (le_trans hle₃ hle₄))
      refine ⟨hle, ?_⟩
      calc r₄.1.S.faces
          = r₃.1.S.faces.tail.map (castFaceLE hle₄) := hf₄
        _ = (r₂.1.S.faces.tail.map (castFaceLE hle₃)).tail.map (castFaceLE hle₄) := by
              exact congrArg (fun L => L.tail.map (castFaceLE hle₄)) hf₃
        _ = ((A₁.S.faces.tail.map (castFaceLE hle₂)).tail.map (castFaceLE hle₃)).tail.map (castFaceLE hle₄) := by
              exact congrArg (fun L => ((L.tail.map (castFaceLE hle₃)).tail.map (castFaceLE hle₄))) hf₂
        _ = ((([((A.S.faces[0]).1.castSucc, (A.S.faces[0]).2.1.castSucc, Fin.last A.n),
                ((A.S.faces[0]).2.1.castSucc, (A.S.faces[0]).2.2.castSucc, Fin.last A.n),
                ((A.S.faces[0]).2.2.castSucc, (A.S.faces[0]).1.castSucc, Fin.last A.n)] ++
                A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n))).tail.map (castFaceLE hle₂)).tail.map (castFaceLE hle₃)).tail.map (castFaceLE hle₄) := by
              exact congrArg (fun L => ((L.tail.map (castFaceLE hle₂)).tail.map (castFaceLE hle₃)).tail.map (castFaceLE hle₄)) hf₁
        _ = A.S.faces.tail.map (castFaceLE hle) := by
              simp only [List.cons_append, List.tail_cons, List.map_cons, List.nil_append, List.map_map]
              apply List.map_congr_left
              intro f _; simp only [Function.comp_apply, castFaceLE_comp]

private noncomputable def stackTuple :
    (τ : List TTree) → (A : AnyState) → (τ.length ≤ A.S.faces.length) →
    { A' : AnyState //
      A'.n = A.n + (τ.map TTree.size).sum ∧
      ∃ hle : A.n ≤ A'.n, A'.S.faces = (A.S.faces.drop τ.length).map (castFaceLE hle) }
  | [], A, _ =>
    ⟨A, by simp, ⟨le_refl A.n, by
      have hId : castFaceLE (le_refl A.n) = id := by funext ⟨a, b, c⟩; rfl
      simp only [List.length_nil, List.drop_zero, hId, List.map_id]⟩⟩
  | t :: rest, A, hlen => by
    have h0 : 0 < A.S.faces.length := by simp at hlen; omega
    let r₁ := stackTree t A h0
    have hlen₁ : rest.length ≤ r₁.1.S.faces.length := by
      rcases r₁.2.2 with ⟨_, hf₁⟩
      rw [hf₁, List.length_map, List.length_tail]
      simp at hlen; omega
    let r₂ := stackTuple rest r₁.1 hlen₁
    refine ⟨r₂.1, ?_, ?_⟩
    · have := r₁.2.1; have := r₂.2.1
      simp only [List.map_cons, List.sum_cons]; omega
    · rcases r₁.2.2 with ⟨hle₁, hf₁⟩
      rcases r₂.2.2 with ⟨hle₂, hf₂⟩
      refine ⟨le_trans hle₁ hle₂, ?_⟩
      calc r₂.1.S.faces
          = (r₁.1.S.faces.drop rest.length).map (castFaceLE hle₂) := hf₂
        _ = ((A.S.faces.tail.map (castFaceLE hle₁)).drop rest.length).map (castFaceLE hle₂) := by
              exact congrArg (fun L => (L.drop rest.length).map (castFaceLE hle₂)) hf₁
        _ = (A.S.faces.tail.drop rest.length).map (castFaceLE (le_trans hle₁ hle₂)) := by
              rw [← List.map_drop, List.map_map]
              apply List.map_congr_left; intro f _; simp only [Function.comp_apply, castFaceLE_comp]
        _ = (A.S.faces.drop (t :: rest).length).map (castFaceLE (le_trans hle₁ hle₂)) := by
              congr 1
              apply List.ext_getElem
              · simp [List.length_drop]
              · intro i hi1 hi2
                simp only [List.getElem_drop, List.getElem_tail, List.length_cons]
                congr 1; omega

/-- Structural graph invariants of `stackTree`: induced old subgraph, 4-core preservation,
and boundary localization (every new vertex only connects to old vertices in `{a, b, c}`). -/
private lemma stackTree_props :
    ∀ (t : TTree) (A : AnyState) (h : 0 < A.S.faces.length),
      let r := stackTree t A h
      let hle : A.n ≤ r.1.n := by have := r.2.1; omega
      (∀ u w : Fin A.n, r.1.S.G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ A.S.G.Adj u w) ∧
      (core4 r.1.S.G = Fin.castLE hle '' core4 A.S.G) ∧
      (∀ (z : Fin r.1.n) (u : Fin A.n), A.n ≤ z.1 →
        r.1.S.G.Adj z (Fin.castLE hle u) →
        u = (A.S.faces[0]).1 ∨ u = (A.S.faces[0]).2.1 ∨ u = (A.S.faces[0]).2.2)
  | .leaf, A, h => by
    refine ⟨fun u w => Iff.rfl, ?_, fun z u hz => by have := z.2; change z.1 < A.n at this; omega⟩
    have hId : Fin.castLE (le_refl A.n) = id := by funext x; rfl
    change core4 A.S.G = Fin.castLE (le_refl A.n) '' core4 A.S.G
    rw [hId, Set.image_id]
  | .node t₁ t₂ t₃, A, h => by
    let a := (A.S.faces[0]).1
    let b := (A.S.faces[0]).2.1
    let c := (A.S.faces[0]).2.2
    let A₁ : AnyState := ⟨A.n + 1, subdivideHead A.S h⟩
    have hf₁ := subdivideHead_faces A.S h
    have hlenA₁ : A₁.S.faces.length = 3 + A.S.faces.tail.length := by rw [hf₁]; simp; omega
    have h1 : 0 < A₁.S.faces.length := by omega
    let r₂ := stackTree t₁ A₁ h1
    have hlen₂ : r₂.1.S.faces.length = 2 + A.S.faces.tail.length := by
      rcases r₂.2.2 with ⟨_, hf₂⟩; rw [hf₂, List.length_map, List.length_tail, hlenA₁]; omega
    have h2 : 0 < r₂.1.S.faces.length := by omega
    let r₃ := stackTree t₂ r₂.1 h2
    have hlen₃ : r₃.1.S.faces.length = 1 + A.S.faces.tail.length := by
      rcases r₃.2.2 with ⟨_, hf₃⟩; rw [hf₃, List.length_map, List.length_tail, hlen₂]; omega
    have h3 : 0 < r₃.1.S.faces.length := by omega
    let r₄ := stackTree t₃ r₃.1 h3
    have hle₁ : A.n ≤ A₁.n := Nat.le_succ A.n
    have hle₂ : A₁.n ≤ r₂.1.n := by have := r₂.2.1; omega
    have hle₃ : r₂.1.n ≤ r₃.1.n := by have := r₃.2.1; omega
    have hle₄ : r₃.1.n ≤ r₄.1.n := by have := r₄.2.1; omega
    have hle : A.n ≤ r₄.1.n := le_trans hle₁ (le_trans hle₂ (le_trans hle₃ hle₄))
    obtain ⟨h1_ind, h1_c4, h1_bd⟩ := stackTree_props t₁ A₁ h1
    obtain ⟨h2_ind, h2_c4, h2_bd⟩ := stackTree_props t₂ r₂.1 h2
    obtain ⟨h3_ind, h3_c4, h3_bd⟩ := stackTree_props t₃ r₃.1 h3
    have hG₁ : A₁.S.G = addStarGraph A.S.G a b c := subdivideHead_G A.S h
    -- Explicit head faces of A₁, r₂.1, r₃.1
    have hhead₁ : A₁.S.faces[0] = (a.castSucc, b.castSucc, Fin.last A.n) := by
      have : A₁.S.faces[0]? = some (a.castSucc, b.castSucc, Fin.last A.n) := by
        rw [hf₁]; rfl
      rw [List.getElem?_eq_getElem h1] at this; exact Option.some.inj this
    have hhead₂ : r₂.1.S.faces[0] =
        (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := by
      rcases r₂.2.2 with ⟨hle₂', hf₂⟩
      have : r₂.1.S.faces[0]? = some (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := by
        calc r₂.1.S.faces[0]? = (A₁.S.faces.tail.map (castFaceLE hle₂'))[0]? := congrArg (·[0]?) hf₂
          _ = ((([(a.castSucc, b.castSucc, Fin.last A.n), (b.castSucc, c.castSucc, Fin.last A.n),
                (c.castSucc, a.castSucc, Fin.last A.n)] ++ A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n))).tail).map (castFaceLE hle₂'))[0]? :=
              congrArg (fun L => (L.tail.map (castFaceLE hle₂'))[0]?) hf₁
          _ = some (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := rfl
      rw [List.getElem?_eq_getElem h2] at this; exact Option.some.inj this
    have hhead₃ : r₃.1.S.faces[0] =
        (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
         Fin.castLE (le_trans hle₂ hle₃) a.castSucc,
         Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := by
      rcases r₂.2.2 with ⟨hle₂', hf₂⟩
      rcases r₃.2.2 with ⟨hle₃', hf₃⟩
      have : r₃.1.S.faces[0]? = some (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
          Fin.castLE (le_trans hle₂ hle₃) a.castSucc, Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := by
        calc r₃.1.S.faces[0]? = (r₂.1.S.faces.tail.map (castFaceLE hle₃'))[0]? := congrArg (·[0]?) hf₃
          _ = ((A₁.S.faces.tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]? :=
              congrArg (fun L => (L.tail.map (castFaceLE hle₃'))[0]?) hf₂
          _ = ((([(a.castSucc, b.castSucc, Fin.last A.n), (b.castSucc, c.castSucc, Fin.last A.n),
                (c.castSucc, a.castSucc, Fin.last A.n)] ++ A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n))).tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]? :=
              congrArg (fun L => ((L.tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]?) hf₁
          _ = some (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
                Fin.castLE (le_trans hle₂ hle₃) a.castSucc, Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := rfl
      rw [List.getElem?_eq_getElem h3] at this; exact Option.some.inj this
    have hind : ∀ u w : Fin A.n,
        r₄.1.S.G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ A.S.G.Adj u w := by
      intro u w
      have hcast : ∀ x : Fin A.n, Fin.castLE hle x =
          Fin.castLE hle₄ (Fin.castLE hle₃ (Fin.castLE hle₂ x.castSucc)) := fun x => Fin.ext rfl
      rw [hcast u, hcast w, h3_ind, h2_ind, h1_ind, hG₁, addStarGraph_adj_cast]
    have hc4 : core4 r₄.1.S.G = Fin.castLE hle '' core4 A.S.G := by
      rw [h3_c4, h2_c4, h1_c4, hG₁, core4_addStarGraph,
        Set.image_image, Set.image_image, Set.image_image]
      congr 1
    have hbd : ∀ (z : Fin r₄.1.n) (u : Fin A.n), A.n ≤ z.1 →
        r₄.1.S.G.Adj z (Fin.castLE hle u) → u = a ∨ u = b ∨ u = c := by
      intro z u hz hadj
      by_cases hz3 : r₃.1.n ≤ z.1
      · have hcast : Fin.castLE hle u =
            Fin.castLE hle₄ (Fin.castLE (le_trans hle₂ hle₃) u.castSucc) := Fin.ext rfl
        rw [hcast] at hadj
        have h := h3_bd z (Fin.castLE (le_trans hle₂ hle₃) u.castSucc) hz3 hadj
        rw [hhead₃] at h; dsimp only at h
        rcases h with h | h | h
        · exact Or.inr (Or.inr (Fin.ext (by simpa using congrArg Fin.val h)))
        · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
        · have hv : u.1 = A.n := congrArg Fin.val h; omega
      · push Not at hz3
        let z₃ : Fin r₃.1.n := ⟨z.1, hz3⟩
        have hz_eq3 : z = Fin.castLE hle₄ z₃ := Fin.ext rfl
        have hcast3 : Fin.castLE hle u =
            Fin.castLE hle₄ (Fin.castLE hle₃ (Fin.castLE hle₂ u.castSucc)) := Fin.ext rfl
        rw [hz_eq3, hcast3, h3_ind] at hadj
        by_cases hz2 : r₂.1.n ≤ z₃.1
        · have h := h2_bd z₃ (Fin.castLE hle₂ u.castSucc) hz2 hadj
          rw [hhead₂] at h; dsimp only at h
          rcases h with h | h | h
          · exact Or.inr (Or.inl (Fin.ext (by simpa using congrArg Fin.val h)))
          · exact Or.inr (Or.inr (Fin.ext (by simpa using congrArg Fin.val h)))
          · have hv : u.1 = A.n := congrArg Fin.val h; omega
        · push Not at hz2
          let z₂ : Fin r₂.1.n := ⟨z₃.1, hz2⟩
          have hz_eq2 : z₃ = Fin.castLE hle₃ z₂ := Fin.ext rfl
          rw [hz_eq2, h2_ind] at hadj
          by_cases hz1 : A₁.n ≤ z₂.1
          · have h := h1_bd z₂ u.castSucc hz1 hadj
            rw [hhead₁] at h; dsimp only at h
            rcases h with h | h | h
            · exact Or.inl (Fin.castSucc_inj.mp h)
            · exact Or.inr (Or.inl (Fin.castSucc_inj.mp h))
            · exact (Fin.castSucc_ne_last u h).elim
          · push Not at hz1
            have hzn : z₂.1 = A.n := by
              have hz2v : z₂.1 = z.1 := rfl
              change z₂.1 < A.n + 1 at hz1; omega
            have hz_eq1 : z₂ = Fin.castLE hle₂ (Fin.last A.n) := Fin.ext hzn
            rw [hz_eq1, h1_ind, hG₁, addStarGraph_adj_last_left] at hadj
            exact hadj
    exact ⟨hind, hc4, hbd⟩

private lemma stackTuple_props :
    ∀ (τ : List TTree) (A : AnyState) (hlen : τ.length ≤ A.S.faces.length),
      let r := stackTuple τ A hlen
      let hle : A.n ≤ r.1.n := by have := r.2.1; omega
      (∀ u w : Fin A.n, r.1.S.G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ A.S.G.Adj u w) ∧
      (core4 r.1.S.G = Fin.castLE hle '' core4 A.S.G) ∧
      (∀ (z : Fin r.1.n), A.n ≤ z.1 →
        ∃ f ∈ A.S.faces.take τ.length, ∀ u : Fin A.n,
          r.1.S.G.Adj z (Fin.castLE hle u) → u = f.1 ∨ u = f.2.1 ∨ u = f.2.2)
  | [], A, _ => by
    refine ⟨fun _ _ => Iff.rfl, ?_, fun z hz => by have := z.2; change z.1 < A.n at this; omega⟩
    have hId : Fin.castLE (le_refl A.n) = id := by funext x; rfl
    change core4 A.S.G = Fin.castLE (le_refl A.n) '' core4 A.S.G
    rw [hId, Set.image_id]
  | t :: rest, A, hlen => by
    have h0 : 0 < A.S.faces.length := by simp at hlen; omega
    let r₁ := stackTree t A h0
    have hlen₁ : rest.length ≤ r₁.1.S.faces.length := by
      rcases r₁.2.2 with ⟨_, hf₁⟩; rw [hf₁, List.length_map, List.length_tail]; simp at hlen; omega
    let r₂ := stackTuple rest r₁.1 hlen₁
    have hle₁ : A.n ≤ r₁.1.n := by have := r₁.2.1; omega
    have hle₂ : r₁.1.n ≤ r₂.1.n := by have := r₂.2.1; omega
    have hle : A.n ≤ r₂.1.n := le_trans hle₁ hle₂
    obtain ⟨h1_ind, h1_c4, h1_bd⟩ := stackTree_props t A h0
    obtain ⟨h2_ind, h2_c4, h2_bd⟩ := stackTuple_props rest r₁.1 hlen₁
    change (∀ u w : Fin A.n, r₂.1.S.G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ A.S.G.Adj u w) ∧
      (core4 r₂.1.S.G = Fin.castLE hle '' core4 A.S.G) ∧
      (∀ (z : Fin r₂.1.n), A.n ≤ z.1 →
        ∃ f ∈ A.S.faces.take (t :: rest).length, ∀ u : Fin A.n,
          r₂.1.S.G.Adj z (Fin.castLE hle u) → u = f.1 ∨ u = f.2.1 ∨ u = f.2.2)
    refine ⟨?_, ?_, ?_⟩
    · intro u w
      have hcast : ∀ x : Fin A.n, Fin.castLE hle x = Fin.castLE hle₂ (Fin.castLE hle₁ x) :=
        fun _ => Fin.ext rfl
      rw [hcast u, hcast w, h2_ind, h1_ind]
    · rw [h2_c4, h1_c4, Set.image_image]
      congr 1
    · intro z hz
      by_cases hz1 : r₁.1.n ≤ z.1
      · obtain ⟨f', hf', hfu⟩ := h2_bd z hz1
        rcases r₁.2.2 with ⟨hle₁', hf₁⟩
        rw [hf₁, ← List.map_take, List.mem_map] at hf'
        rcases hf' with ⟨f, hf, rfl⟩
        have hf_take : f ∈ A.S.faces.take (t :: rest).length := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
          rw [List.length_take, List.length_tail] at hi
          rw [List.getElem_take, List.getElem_tail]
          rw [List.mem_iff_getElem]
          exact ⟨i + 1, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]⟩
        refine ⟨f, hf_take, fun u hadj => ?_⟩
        have hcast : Fin.castLE hle u = Fin.castLE hle₂ (Fin.castLE hle₁ u) := Fin.ext rfl
        rw [hcast] at hadj
        have h := hfu (Fin.castLE hle₁ u) hadj
        dsimp only [castFaceLE] at h
        rcases h with h | h | h
        · exact Or.inl (Fin.ext (by have hv : (Fin.castLE hle₁ u).1 = (Fin.castLE hle₁' f.1).1 := congrArg Fin.val h; exact hv))
        · exact Or.inr (Or.inl (Fin.ext (by have hv : (Fin.castLE hle₁ u).1 = (Fin.castLE hle₁' f.2.1).1 := congrArg Fin.val h; exact hv)))
        · exact Or.inr (Or.inr (Fin.ext (by have hv : (Fin.castLE hle₁ u).1 = (Fin.castLE hle₁' f.2.2).1 := congrArg Fin.val h; exact hv)))
      · push Not at hz1
        let z₁ : Fin r₁.1.n := ⟨z.1, hz1⟩
        have hz_eq : z = Fin.castLE hle₂ z₁ := Fin.ext rfl
        have hf0_mem : A.S.faces[0] ∈ A.S.faces.take (t :: rest).length := by
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]⟩
        refine ⟨A.S.faces[0], hf0_mem, fun u hadj => ?_⟩
        have hcast : Fin.castLE hle u = Fin.castLE hle₂ (Fin.castLE hle₁ u) := Fin.ext rfl
        rw [hz_eq, hcast, h2_ind] at hadj
        exact h1_bd z₁ u hz hadj

/- ### Isomorphism-invariant unique common-neighbor tree decoder -/

private noncomputable def decodeSub {V : Type*} (G : SimpleGraph V) :
    ℕ → V → V → V → Option V → TTree
  | 0, _, _, _, _ => .leaf
  | fuel + 1, a, b, c, excl => by
    classical
    exact
      if h : ∃! r : V, (∀ e, excl = some e → r ≠ e) ∧ G.Adj a r ∧ G.Adj b r ∧ G.Adj c r then
        let r := Classical.choose h.exists
        .node (decodeSub G fuel a b r (some c))
              (decodeSub G fuel b c r (some a))
              (decodeSub G fuel c a r (some b))
      else .leaf

private lemma decodeSub_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) :
    ∀ (fuel : ℕ) (a b c : V) (excl : Option V),
      decodeSub G₂ fuel (φ a) (φ b) (φ c) (excl.map φ) = decodeSub G₁ fuel a b c excl
  | 0, _, _, _, _ => rfl
  | fuel + 1, a, b, c, excl => by
    classical
    have hiff : (∃! r : W, (∀ e, excl.map φ = some e → r ≠ e) ∧
        G₂.Adj (φ a) r ∧ G₂.Adj (φ b) r ∧ G₂.Adj (φ c) r) ↔
      (∃! r : V, (∀ e, excl = some e → r ≠ e) ∧
        G₁.Adj a r ∧ G₁.Adj b r ∧ G₁.Adj c r) := by
      constructor
      · rintro ⟨r, ⟨hr_ex, hra, hrb, hrc⟩, huniq⟩
        refine ⟨φ.symm r, ⟨?_, φ.map_rel_iff.mp (by simpa using hra),
            φ.map_rel_iff.mp (by simpa using hrb), φ.map_rel_iff.mp (by simpa using hrc)⟩, ?_⟩
        · intro e he hEq
          exact hr_ex (φ e) (by simp [he]) (by rw [← hEq, φ.apply_symm_apply])
        · intro r' ⟨hr'_ex, hr'a, hr'b, hr'c⟩
          have hφr' : φ r' = r := huniq (φ r') ⟨fun e he hEq => by
            cases excl with
            | none => simp at he
            | some e₀ =>
              simp only [Option.map_some, Option.some.injEq] at he
              subst he
              exact hr'_ex e₀ rfl (φ.injective hEq),
            φ.map_rel_iff.mpr hr'a, φ.map_rel_iff.mpr hr'b, φ.map_rel_iff.mpr hr'c⟩
          rw [← hφr', φ.symm_apply_apply]
      · rintro ⟨r, ⟨hr_ex, hra, hrb, hrc⟩, huniq⟩
        refine ⟨φ r, ⟨?_, φ.map_rel_iff.mpr hra, φ.map_rel_iff.mpr hrb, φ.map_rel_iff.mpr hrc⟩, ?_⟩
        · intro e he hEq
          cases excl with
          | none => simp at he
          | some e₀ =>
            simp only [Option.map_some, Option.some.injEq] at he
            subst he
            exact hr_ex e₀ rfl (φ.injective hEq)
        · intro r' ⟨hr'_ex, hr'a, hr'b, hr'c⟩
          have hsym : φ.symm r' = r := huniq (φ.symm r') ⟨fun e he hEq =>
            hr'_ex (φ e) (by simp [he]) (by rw [← hEq, φ.apply_symm_apply]),
            φ.map_rel_iff.mp (by simpa using hr'a),
            φ.map_rel_iff.mp (by simpa using hr'b),
            φ.map_rel_iff.mp (by simpa using hr'c)⟩
          rw [← hsym, φ.apply_symm_apply]
    unfold decodeSub
    by_cases h1 : ∃! r : V, (∀ e, excl = some e → r ≠ e) ∧ G₁.Adj a r ∧ G₁.Adj b r ∧ G₁.Adj c r
    · have h2 : ∃! r : W, (∀ e, excl.map φ = some e → r ≠ e) ∧
          G₂.Adj (φ a) r ∧ G₂.Adj (φ b) r ∧ G₂.Adj (φ c) r := hiff.mpr h1
      rw [dif_pos h2, dif_pos h1]
      set r₁ := Classical.choose h1.exists
      set r₂ := Classical.choose h2.exists
      have hr₁ := Classical.choose_spec h1.exists
      have hr₂_eq : r₂ = φ r₁ := by
        have hspec2 := Classical.choose_spec h2.exists
        have hφr₁ : (∀ e, excl.map φ = some e → φ r₁ ≠ e) ∧
            G₂.Adj (φ a) (φ r₁) ∧ G₂.Adj (φ b) (φ r₁) ∧ G₂.Adj (φ c) (φ r₁) :=
          ⟨fun e he hEq => by
            cases excl with
            | none => simp at he
            | some e₀ =>
              simp only [Option.map_some, Option.some.injEq] at he; subst he
              exact hr₁.1 e₀ rfl (φ.injective hEq),
           φ.map_rel_iff.mpr hr₁.2.1, φ.map_rel_iff.mpr hr₁.2.2.1, φ.map_rel_iff.mpr hr₁.2.2.2⟩
        exact h2.unique hspec2 hφr₁
      rw [hr₂_eq]
      dsimp only
      congr 1
      · exact decodeSub_iso φ fuel a b r₁ (some c)
      · exact decodeSub_iso φ fuel b c r₁ (some a)
      · exact decodeSub_iso φ fuel c a r₁ (some b)
    · have h2 : ¬ ∃! r : W, (∀ e, excl.map φ = some e → r ≠ e) ∧
          G₂.Adj (φ a) r ∧ G₂.Adj (φ b) r ∧ G₂.Adj (φ c) r := mt hiff.mp h1
      rw [dif_neg h2, dif_neg h1]

private lemma decodeSub_stackTree_ext :
    ∀ (t : TTree) (fuel : ℕ) (A : AnyState) (h : 0 < A.S.faces.length)
      {N : ℕ} (G : SimpleGraph (Fin N)) (hle : (stackTree t A h).1.n ≤ N)
      (excl : Option (Fin N)),
      t.size < fuel →
      (∀ e, excl = some e → e.1 < A.n) →
      (∀ u w : Fin (stackTree t A h).1.n,
        G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ (stackTree t A h).1.S.G.Adj u w) →
      (∀ z : Fin N, (stackTree t A h).1.n ≤ z.1 →
        (∀ w : Fin (stackTree t A h).1.n, A.n ≤ w.1 → ¬ G.Adj z (Fin.castLE hle w)) ∧
        ¬ (G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).1) z ∧
           G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.1) z ∧
           G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.2) z)) →
      (∀ z : Fin N, z.1 < A.n → (∀ e, excl = some e → z ≠ e) →
        ¬ (G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).1) z ∧
           G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.1) z ∧
           G.Adj (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.2) z)) →
      decodeSub G fuel
        (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).1)
        (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.1)
        (Fin.castLE (le_trans (by have := (stackTree t A h).2.1; omega) hle) (A.S.faces[0]).2.2)
        excl = t
  | .leaf, fuel, A, h, N, G, hle, excl, hfuel, _, _, hgt, hlt => by
    cases fuel with
    | zero => simp [TTree.size] at hfuel
    | succ fuel' =>
      classical
      unfold decodeSub
      rw [dif_neg]
      rintro ⟨z, ⟨hz_ex, hza, hzb, hzc⟩, _⟩
      by_cases hzn : A.n ≤ z.1
      · exact (hgt z hzn).2 ⟨hza, hzb, hzc⟩
      · exact hlt z (by omega) hz_ex ⟨hza, hzb, hzc⟩
  | .node t₁ t₂ t₃, fuel, A, h, N, G, hle, excl, hfuel, hexcl, hind, hgt, hlt => by
    cases fuel with
    | zero => simp [TTree.size] at hfuel
    | succ fuel' =>
      classical
      let a := (A.S.faces[0]).1
      let b := (A.S.faces[0]).2.1
      let c := (A.S.faces[0]).2.2
      have hfv := A.S.face_valid A.S.faces[0] (List.getElem_mem h)
      have hab : a ≠ b := hfv.1
      have hbc : b ≠ c := hfv.2.1
      have hca : c ≠ a := hfv.2.2.1
      let A₁ : AnyState := ⟨A.n + 1, subdivideHead A.S h⟩
      have hf₁ := subdivideHead_faces A.S h
      have hlenA₁ : A₁.S.faces.length = 3 + A.S.faces.tail.length := by rw [hf₁]; simp; omega
      have h1 : 0 < A₁.S.faces.length := by omega
      let r₂ := stackTree t₁ A₁ h1
      have hlen₂ : r₂.1.S.faces.length = 2 + A.S.faces.tail.length := by
        rcases r₂.2.2 with ⟨_, hf₂⟩; rw [hf₂, List.length_map, List.length_tail, hlenA₁]; omega
      have h2 : 0 < r₂.1.S.faces.length := by omega
      let r₃ := stackTree t₂ r₂.1 h2
      have hlen₃ : r₃.1.S.faces.length = 1 + A.S.faces.tail.length := by
        rcases r₃.2.2 with ⟨_, hf₃⟩; rw [hf₃, List.length_map, List.length_tail, hlen₂]; omega
      have h3 : 0 < r₃.1.S.faces.length := by omega
      let r₄ := stackTree t₃ r₃.1 h3
      have hle_r4 : r₄.1.n ≤ N := hle
      have hind4 : ∀ u w : Fin r₄.1.n,
          G.Adj (Fin.castLE hle_r4 u) (Fin.castLE hle_r4 w) ↔ r₄.1.S.G.Adj u w := hind
      have hle₁ : A.n ≤ A₁.n := Nat.le_succ A.n
      have hle₂ : A₁.n ≤ r₂.1.n := by have := r₂.2.1; omega
      have hle₃ : r₂.1.n ≤ r₃.1.n := by have := r₃.2.1; omega
      have hle₄ : r₃.1.n ≤ r₄.1.n := by have := r₄.2.1; omega
      have hleA : A.n ≤ N := le_trans (le_trans hle₁ (le_trans hle₂ (le_trans hle₃ hle₄))) hle_r4
      have hle₁N : A₁.n ≤ N := le_trans (le_trans hle₂ (le_trans hle₃ hle₄)) hle_r4
      have hle₂N : r₂.1.n ≤ N := le_trans (le_trans hle₃ hle₄) hle_r4
      have hle₃N : r₃.1.n ≤ N := le_trans hle₄ hle_r4
      obtain ⟨h1_ind, _, h1_bd⟩ := stackTree_props t₁ A₁ h1
      obtain ⟨h2_ind, _, h2_bd⟩ := stackTree_props t₂ r₂.1 h2
      obtain ⟨h3_ind, _, h3_bd⟩ := stackTree_props t₃ r₃.1 h3
      have hG₁ : A₁.S.G = addStarGraph A.S.G a b c := subdivideHead_G A.S h
      -- Induced subgraph on A₁, r₂.1, r₃.1
      have hind₃ : ∀ u w : Fin r₃.1.n,
          G.Adj (Fin.castLE hle₃N u) (Fin.castLE hle₃N w) ↔ r₃.1.S.G.Adj u w := by
        intro u w
        have hcast : ∀ x : Fin r₃.1.n, Fin.castLE hle₃N x = Fin.castLE hle_r4 (Fin.castLE hle₄ x) :=
          fun _ => Fin.ext rfl
        rw [hcast u, hcast w, hind4, h3_ind]
      have hind₂ : ∀ u w : Fin r₂.1.n,
          G.Adj (Fin.castLE hle₂N u) (Fin.castLE hle₂N w) ↔ r₂.1.S.G.Adj u w := by
        intro u w
        have hcast : ∀ x : Fin r₂.1.n, Fin.castLE hle₂N x = Fin.castLE hle₃N (Fin.castLE hle₃ x) :=
          fun _ => Fin.ext rfl
        rw [hcast u, hcast w, hind₃, h2_ind]
      have hind₁ : ∀ u w : Fin A₁.n,
          G.Adj (Fin.castLE hle₁N u) (Fin.castLE hle₁N w) ↔ A₁.S.G.Adj u w := by
        intro u w
        have hcast : ∀ x : Fin A₁.n, Fin.castLE hle₁N x = Fin.castLE hle₂N (Fin.castLE hle₂ x) :=
          fun _ => Fin.ext rfl
        rw [hcast u, hcast w, hind₂, h1_ind]
      -- The unique root vertex in Fin N
      let aN : Fin N := Fin.castLE hleA a
      let bN : Fin N := Fin.castLE hleA b
      let cN : Fin N := Fin.castLE hleA c
      let rN : Fin N := Fin.castLE hle₁N (Fin.last A.n)
      have haN_eq : aN = Fin.castLE hle₁N a.castSucc := Fin.ext rfl
      have hbN_eq : bN = Fin.castLE hle₁N b.castSucc := Fin.ext rfl
      have hcN_eq : cN = Fin.castLE hle₁N c.castSucc := Fin.ext rfl
      have hhead₁ : A₁.S.faces[0] = (a.castSucc, b.castSucc, Fin.last A.n) := by
        have : A₁.S.faces[0]? = some (a.castSucc, b.castSucc, Fin.last A.n) := by rw [hf₁]; rfl
        rw [List.getElem?_eq_getElem h1] at this; exact Option.some.inj this
      have hhead₂ : r₂.1.S.faces[0] =
          (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := by
        rcases r₂.2.2 with ⟨hle₂', hf₂⟩
        have : r₂.1.S.faces[0]? = some (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := by
          calc r₂.1.S.faces[0]? = (A₁.S.faces.tail.map (castFaceLE hle₂'))[0]? := congrArg (·[0]?) hf₂
            _ = ((([(a.castSucc, b.castSucc, Fin.last A.n), (b.castSucc, c.castSucc, Fin.last A.n),
                  (c.castSucc, a.castSucc, Fin.last A.n)] ++ A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n))).tail).map (castFaceLE hle₂'))[0]? :=
                congrArg (fun L => (L.tail.map (castFaceLE hle₂'))[0]?) hf₁
            _ = some (Fin.castLE hle₂ b.castSucc, Fin.castLE hle₂ c.castSucc, Fin.castLE hle₂ (Fin.last A.n)) := rfl
        rw [List.getElem?_eq_getElem h2] at this; exact Option.some.inj this
      have hhead₃ : r₃.1.S.faces[0] =
          (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
           Fin.castLE (le_trans hle₂ hle₃) a.castSucc,
           Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := by
        rcases r₂.2.2 with ⟨hle₂', hf₂⟩
        rcases r₃.2.2 with ⟨hle₃', hf₃⟩
        have : r₃.1.S.faces[0]? = some (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
            Fin.castLE (le_trans hle₂ hle₃) a.castSucc, Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := by
          calc r₃.1.S.faces[0]? = (r₂.1.S.faces.tail.map (castFaceLE hle₃'))[0]? := congrArg (·[0]?) hf₃
            _ = ((A₁.S.faces.tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]? :=
                congrArg (fun L => (L.tail.map (castFaceLE hle₃'))[0]?) hf₂
            _ = ((([(a.castSucc, b.castSucc, Fin.last A.n), (b.castSucc, c.castSucc, Fin.last A.n),
                  (c.castSucc, a.castSucc, Fin.last A.n)] ++ A.S.faces.tail.map (castFaceLE (Nat.le_succ A.n))).tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]? :=
                congrArg (fun L => ((L.tail.map (castFaceLE hle₂')).tail.map (castFaceLE hle₃'))[0]?) hf₁
            _ = some (Fin.castLE (le_trans hle₂ hle₃) c.castSucc,
                  Fin.castLE (le_trans hle₂ hle₃) a.castSucc, Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) := rfl
        rw [List.getElem?_eq_getElem h3] at this; exact Option.some.inj this
      -- Boundary helper for vertices in [A₁.n, r₂.1.n), [r₂.1.n, r₃.1.n), [r₃.1.n, r₄.1.n)
      have hbd₁_N : ∀ (z : Fin N) (u : Fin A₁.n), A₁.n ≤ z.1 → z.1 < r₂.1.n →
          G.Adj z (Fin.castLE hle₁N u) → u = a.castSucc ∨ u = b.castSucc ∨ u = Fin.last A.n := by
        intro z u hz1 hz2 hadj
        let z₂ : Fin r₂.1.n := ⟨z.1, hz2⟩
        have hz_eq : z = Fin.castLE hle₂N z₂ := Fin.ext rfl
        have hu_eq : Fin.castLE hle₁N u = Fin.castLE hle₂N (Fin.castLE hle₂ u) := Fin.ext rfl
        rw [hz_eq, hu_eq, hind₂] at hadj
        have hb := h1_bd z₂ u hz1 hadj
        rw [hhead₁] at hb; exact hb
      have hbd₂_N : ∀ (z : Fin N) (u : Fin r₂.1.n), r₂.1.n ≤ z.1 → z.1 < r₃.1.n →
          G.Adj z (Fin.castLE hle₂N u) →
          u = Fin.castLE hle₂ b.castSucc ∨ u = Fin.castLE hle₂ c.castSucc ∨ u = Fin.castLE hle₂ (Fin.last A.n) := by
        intro z u hz2 hz3 hadj
        let z₃ : Fin r₃.1.n := ⟨z.1, hz3⟩
        have hz_eq : z = Fin.castLE hle₃N z₃ := Fin.ext rfl
        have hu_eq : Fin.castLE hle₂N u = Fin.castLE hle₃N (Fin.castLE hle₃ u) := Fin.ext rfl
        rw [hz_eq, hu_eq, hind₃] at hadj
        have hb := h2_bd z₃ u hz2 hadj
        rw [hhead₂] at hb; exact hb
      have hbd₃_N : ∀ (z : Fin N) (u : Fin r₃.1.n), r₃.1.n ≤ z.1 → z.1 < r₄.1.n →
          G.Adj z (Fin.castLE hle₃N u) →
          u = Fin.castLE (le_trans hle₂ hle₃) c.castSucc ∨
          u = Fin.castLE (le_trans hle₂ hle₃) a.castSucc ∨
          u = Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n) := by
        intro z u hz3 hz4 hadj
        let z₄ : Fin r₄.1.n := ⟨z.1, hz4⟩
        have hz_eq : z = Fin.castLE hle_r4 z₄ := Fin.ext rfl
        have hu_eq : Fin.castLE hle₃N u = Fin.castLE hle_r4 (Fin.castLE hle₄ u) := Fin.ext rfl
        rw [hz_eq, hu_eq, hind4] at hadj
        have hb := h3_bd z₄ u hz3 hadj
        rw [hhead₃] at hb; exact hb
      -- Helper casts for aN, bN, cN, rN
      have haN_2 : aN = Fin.castLE hle₂N (Fin.castLE hle₂ a.castSucc) := Fin.ext rfl
      have hbN_3 : bN = Fin.castLE hle₃N (Fin.castLE (le_trans hle₂ hle₃) b.castSucc) := Fin.ext rfl
      have hrN_4 : rN = Fin.castLE hle_r4 (Fin.castLE (le_trans hle₂ (le_trans hle₃ hle₄)) (Fin.last A.n)) := Fin.ext rfl
      -- Prove rN is the unique common neighbor of aN, bN, cN excluding excl
      have huniq : ∃! r : Fin N, (∀ e, excl = some e → r ≠ e) ∧
          G.Adj aN r ∧ G.Adj bN r ∧ G.Adj cN r := by
        refine ⟨rN, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro e he hEq
          have he_lt := hexcl e he
          have : rN.1 = e.1 := congrArg Fin.val hEq
          change A.n = e.1 at this; omega
        · rw [haN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inl rfl
        · rw [hbN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inr (Or.inl rfl)
        · rw [hcN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inr (Or.inr rfl)
        · intro z ⟨hz_ex, hza, hzb, hzc⟩
          by_cases hzA : z.1 < A.n
          · exact (hlt z hzA hz_ex ⟨hza, hzb, hzc⟩).elim
          · by_cases hz4 : r₄.1.n ≤ z.1
            · exact ((hgt z hz4).2 ⟨hza, hzb, hzc⟩).elim
            · by_cases hz3 : r₃.1.n ≤ z.1
              · rw [hbN_3] at hzb
                have h := hbd₃_N z (Fin.castLE (le_trans hle₂ hle₃) b.castSucc) hz3 (by omega) hzb.symm
                rcases h with h | h | h
                · exact (hbc (Fin.ext (by simpa using congrArg Fin.val h))).elim
                · exact (hab (Fin.ext (by simpa using congrArg Fin.val h)).symm).elim
                · have hv : b.1 = A.n := congrArg Fin.val h; omega
              · by_cases hz2 : r₂.1.n ≤ z.1
                · rw [haN_2] at hza
                  have h := hbd₂_N z (Fin.castLE hle₂ a.castSucc) hz2 (by omega) hza.symm
                  rcases h with h | h | h
                  · exact (hab (Fin.ext (by simpa using congrArg Fin.val h))).elim
                  · exact (hca (Fin.ext (by simpa using congrArg Fin.val h)).symm).elim
                  · have hv : a.1 = A.n := congrArg Fin.val h; omega
                · by_cases hz1 : A₁.n ≤ z.1
                  · rw [hcN_eq] at hzc
                    have h := hbd₁_N z c.castSucc hz1 (by omega) hzc.symm
                    rcases h with h | h | h
                    · exact (hca (Fin.castSucc_inj.mp h)).elim
                    · exact (hbc (Fin.castSucc_inj.mp h).symm).elim
                    · exact (Fin.castSucc_ne_last c h).elim
                  · apply Fin.ext
                    change z.1 = A.n
                    change ¬ A.n + 1 ≤ z.1 at hz1; omega
      change decodeSub G (fuel' + 1) aN bN cN excl = .node t₁ t₂ t₃
      unfold decodeSub
      rw [dif_pos huniq]
      have hchoose : Classical.choose huniq.exists = rN :=
        huniq.unique (Classical.choose_spec huniq.exists)
          ⟨fun e he hEq => by have := hexcl e he; have : rN.1 = e.1 := congrArg Fin.val hEq; change A.n = e.1 at this; omega,
           by rw [haN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inl rfl,
           by rw [hbN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inr (Or.inl rfl),
           by rw [hcN_eq, hind₁, hG₁, addStarGraph_adj_last_right]; exact Or.inr (Or.inr rfl)⟩
      dsimp only
      rw [hchoose]
      -- Now apply IH to t₁, t₂, t₃!
      have hsz : 1 + t₁.size + t₂.size + t₃.size < fuel' + 1 := hfuel
      have ht₁_eq : decodeSub G fuel' aN bN rN (some cN) = t₁ := by
        have hih := decodeSub_stackTree_ext t₁ fuel' A₁ h1 G hle₂N (some cN) (by omega)
          (fun e he => by cases he; change c.1 < A.n + 1; omega)
          hind₂
          (fun z hz2 => by
            refine ⟨fun w hw => ?_, fun ⟨hza, hzb, hzr⟩ => ?_⟩
            · by_cases hz4 : r₄.1.n ≤ z.1
              · have hw_eq : Fin.castLE hle₂N w = Fin.castLE hle (Fin.castLE (le_trans hle₃ hle₄) w) := Fin.ext rfl
                rw [hw_eq]
                exact (hgt z hz4).1 (Fin.castLE (le_trans hle₃ hle₄) w) (by change A.n ≤ w.1; change A.n + 1 ≤ w.1 at hw; omega)
              · by_cases hz3 : r₃.1.n ≤ z.1
                · intro hadj
                  have hw_eq : Fin.castLE hle₂N w = Fin.castLE hle₃N (Fin.castLE hle₃ w) := Fin.ext rfl
                  rw [hw_eq] at hadj
                  have h := hbd₃_N z (Fin.castLE hle₃ w) hz3 (by omega) hadj
                  rcases h with h | h | h
                  · have hv : w.1 = c.1 := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
                  · have hv : w.1 = a.1 := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
                  · have hv : w.1 = A.n := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
                · intro hadj
                  have h := hbd₂_N z w hz2 (by omega) hadj
                  rcases h with h | h | h
                  · have hv : w.1 = b.1 := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
                  · have hv : w.1 = c.1 := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
                  · have hv : w.1 = A.n := congrArg Fin.val h; change A.n + 1 ≤ w.1 at hw; omega
            · rw [hhead₁] at hza hzb hzr; dsimp only at hza hzb hzr
              have hza' : G.Adj aN z := by
                have : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) a.castSucc = aN := Fin.ext rfl
                rwa [this] at hza
              have hzb' : G.Adj bN z := by
                have : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) b.castSucc = bN := Fin.ext rfl
                rwa [this] at hzb
              have hzr' : G.Adj rN z := by
                have : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) (Fin.last A.n) = rN := Fin.ext rfl
                rwa [this] at hzr
              by_cases hz4 : r₄.1.n ≤ z.1
              · rw [hrN_4] at hzr'
                exact (hgt z hz4).1 (Fin.castLE (le_trans hle₂ (le_trans hle₃ hle₄)) (Fin.last A.n))
                  (by change A.n ≤ A.n; omega) hzr'.symm
              · by_cases hz3 : r₃.1.n ≤ z.1
                · rw [hbN_3] at hzb'
                  have h := hbd₃_N z (Fin.castLE (le_trans hle₂ hle₃) b.castSucc) hz3 (by omega) hzb'.symm
                  rcases h with h | h | h
                  · exact hbc (Fin.ext (by simpa using congrArg Fin.val h))
                  · exact hab (Fin.ext (by simpa using congrArg Fin.val h)).symm
                  · have hv : b.1 = A.n := congrArg Fin.val h; omega
                · rw [haN_2] at hza'
                  have h := hbd₂_N z (Fin.castLE hle₂ a.castSucc) hz2 (by omega) hza'.symm
                  rcases h with h | h | h
                  · exact hab (Fin.ext (by simpa using congrArg Fin.val h))
                  · exact hca (Fin.ext (by simpa using congrArg Fin.val h)).symm
                  · have hv : a.1 = A.n := congrArg Fin.val h; omega)
          (fun z hz1 hz_ex ⟨hza, hzb, hzr⟩ => by
            rw [hhead₁] at hza hzb hzr; dsimp only at hza hzb hzr
            let z₁ : Fin A₁.n := ⟨z.1, hz1⟩
            have hz_eq : z = Fin.castLE hle₁N z₁ := Fin.ext rfl
            have ha1 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) a.castSucc = Fin.castLE hle₁N a.castSucc := Fin.ext rfl
            have hb1 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) b.castSucc = Fin.castLE hle₁N b.castSucc := Fin.ext rfl
            have hr1 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) (Fin.last A.n) = Fin.castLE hle₁N (Fin.last A.n) := Fin.ext rfl
            rw [hz_eq, ha1] at hza; rw [hz_eq, hb1] at hzb; rw [hz_eq, hr1] at hzr
            have hr_adj : A₁.S.G.Adj (Fin.last A.n) z₁ := (hind₁ _ _).mp hzr
            rw [hG₁] at hr_adj
            by_cases hzn : z.1 = A.n
            · have hzlast : z₁ = Fin.last A.n := Fin.ext hzn
              rw [hzlast] at hr_adj; exact addStarGraph_adj_last_last _ _ _ _ hr_adj
            · have hzlt : z.1 < A.n := by change z.1 < A.n + 1 at hz1; omega
              let z' : Fin A.n := ⟨z.1, hzlt⟩
              have hzcast : z₁ = z'.castSucc := Fin.ext rfl
              rw [hzcast, addStarGraph_adj_last_left] at hr_adj
              rcases hr_adj with hEq | hEq | hEq
              · have : z₁ = a.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                rw [this] at hza; exact G.loopless.irrefl _ hza
              · have : z₁ = b.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                rw [this] at hzb; exact G.loopless.irrefl _ hzb
              · exact hz_ex cN rfl (by rw [hz_eq]; exact Fin.ext (by change z'.1 = c.1; exact congrArg Fin.val hEq)))
        rw [hhead₁] at hih; dsimp only at hih
        have hfa : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) a.castSucc = aN := Fin.ext rfl
        have hfb : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) b.castSucc = bN := Fin.ext rfl
        have hfr : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle₂N) (Fin.last A.n) = rN := Fin.ext rfl
        rw [hfa, hfb, hfr] at hih; exact hih
      have ht₂_eq : decodeSub G fuel' bN cN rN (some aN) = t₂ := by
        have hih := decodeSub_stackTree_ext t₂ fuel' r₂.1 h2 G hle₃N (some aN) (by omega)
          (fun e he => by cases he; change a.1 < r₂.1.n; change A.n + 1 ≤ r₂.1.n at hle₂; omega)
          hind₃
          (fun z hz3 => by
            refine ⟨fun w hw => ?_, fun ⟨hzb, hzc, hzr⟩ => ?_⟩
            · by_cases hz4 : r₄.1.n ≤ z.1
              · have hw_eq : Fin.castLE hle₃N w = Fin.castLE hle_r4 (Fin.castLE hle₄ w) := Fin.ext rfl
                rw [hw_eq]
                exact (hgt z hz4).1 (Fin.castLE hle₄ w) (by change A.n ≤ w.1; change A.n + 1 ≤ r₂.1.n at hle₂; omega)
              · intro hadj
                have h := hbd₃_N z w hz3 (by omega) hadj
                rcases h with h | h | h
                · have hv : w.1 = c.1 := congrArg Fin.val h; change A.n + 1 ≤ r₂.1.n at hle₂; omega
                · have hv : w.1 = a.1 := congrArg Fin.val h; change A.n + 1 ≤ r₂.1.n at hle₂; omega
                · have hv : w.1 = A.n := congrArg Fin.val h; change A.n + 1 ≤ r₂.1.n at hle₂; omega
            · rw [hhead₂] at hzb hzc hzr; dsimp only at hzb hzc hzr
              have hzb' : G.Adj bN z := by
                have : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ b.castSucc) = bN := Fin.ext rfl
                rwa [this] at hzb
              have hzr' : G.Adj rN z := by
                have : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ (Fin.last A.n)) = rN := Fin.ext rfl
                rwa [this] at hzr
              by_cases hz4 : r₄.1.n ≤ z.1
              · rw [hrN_4] at hzr'
                exact (hgt z hz4).1 (Fin.castLE (le_trans hle₂ (le_trans hle₃ hle₄)) (Fin.last A.n))
                  (by change A.n ≤ A.n; omega) hzr'.symm
              · rw [hbN_3] at hzb'
                have h := hbd₃_N z (Fin.castLE (le_trans hle₂ hle₃) b.castSucc) hz3 (by omega) hzb'.symm
                rcases h with h | h | h
                · exact hbc (Fin.ext (by simpa using congrArg Fin.val h))
                · exact hab (Fin.ext (by simpa using congrArg Fin.val h)).symm
                · have hv : b.1 = A.n := congrArg Fin.val h; omega)
          (fun z hz2 hz_ex ⟨hzb, hzc, hzr⟩ => by
            rw [hhead₂] at hzb hzc hzr; dsimp only at hzb hzc hzr
            have hb1 : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ b.castSucc) = Fin.castLE hle₁N b.castSucc := Fin.ext rfl
            have hc1 : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ c.castSucc) = Fin.castLE hle₁N c.castSucc := Fin.ext rfl
            have hr1 : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ (Fin.last A.n)) = Fin.castLE hle₁N (Fin.last A.n) := Fin.ext rfl
            rw [hb1] at hzb; rw [hc1] at hzc; rw [hr1] at hzr
            by_cases hz1 : A₁.n ≤ z.1
            · have h := hbd₁_N z c.castSucc hz1 hz2 hzc.symm
              rcases h with h | h | h
              · exact hca (Fin.castSucc_inj.mp h)
              · exact hbc (Fin.castSucc_inj.mp h).symm
              · exact Fin.castSucc_ne_last c h
            · let z₁ : Fin A₁.n := ⟨z.1, by omega⟩
              have hz_eq : z = Fin.castLE hle₁N z₁ := Fin.ext rfl
              rw [hz_eq] at hzb hzc hzr
              have hr_adj : A₁.S.G.Adj (Fin.last A.n) z₁ := (hind₁ _ _).mp hzr
              rw [hG₁] at hr_adj
              by_cases hzn : z.1 = A.n
              · have hzlast : z₁ = Fin.last A.n := Fin.ext hzn
                rw [hzlast] at hr_adj; exact addStarGraph_adj_last_last _ _ _ _ hr_adj
              · have hzlt : z.1 < A.n := by change ¬ A.n + 1 ≤ z.1 at hz1; omega
                let z' : Fin A.n := ⟨z.1, hzlt⟩
                have hzcast : z₁ = z'.castSucc := Fin.ext rfl
                rw [hzcast, addStarGraph_adj_last_left] at hr_adj
                rcases hr_adj with hEq | hEq | hEq
                · exact hz_ex aN rfl (by rw [hz_eq]; exact Fin.ext (by change z'.1 = a.1; exact congrArg Fin.val hEq))
                · have : z₁ = b.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                  rw [this] at hzb; exact G.loopless.irrefl _ hzb
                · have : z₁ = c.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                  rw [this] at hzc; exact G.loopless.irrefl _ hzc)
        rw [hhead₂] at hih; dsimp only at hih
        have hfb : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ b.castSucc) = bN := Fin.ext rfl
        have hfc : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ c.castSucc) = cN := Fin.ext rfl
        have hfr : Fin.castLE (le_trans (by have := r₃.2.1; omega) hle₃N) (Fin.castLE hle₂ (Fin.last A.n)) = rN := Fin.ext rfl
        rw [hfb, hfc, hfr] at hih; exact hih
      have ht₃_eq : decodeSub G fuel' cN aN rN (some bN) = t₃ := by
        have hih := decodeSub_stackTree_ext t₃ fuel' r₃.1 h3 G hle_r4 (some bN) (by omega)
          (fun e he => by cases he; change b.1 < r₃.1.n; change A.n + 1 ≤ r₂.1.n at hle₂; omega)
          hind4
          (fun z hz4 => by
            refine ⟨fun w hw => ?_, fun ⟨_, _, hzr⟩ => ?_⟩
            · exact (hgt z hz4).1 w (by change A.n ≤ w.1; change A.n + 1 ≤ r₂.1.n at hle₂; omega)
            · rw [hhead₃] at hzr; dsimp only at hzr
              have hr4 : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4)
                  (Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) =
                  Fin.castLE hle_r4 (Fin.castLE (le_trans hle₂ (le_trans hle₃ hle₄)) (Fin.last A.n)) := Fin.ext rfl
              rw [hr4] at hzr
              exact (hgt z hz4).1 (Fin.castLE (le_trans hle₂ (le_trans hle₃ hle₄)) (Fin.last A.n))
                (by change A.n ≤ A.n; omega) hzr.symm)
          (fun z hz3 hz_ex ⟨hzc, hza, hzr⟩ => by
            rw [hhead₃] at hzc hza hzr; dsimp only at hzc hza hzr
            have ha2 : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4)
                (Fin.castLE (le_trans hle₂ hle₃) a.castSucc) = Fin.castLE hle₂N (Fin.castLE hle₂ a.castSucc) := Fin.ext rfl
            have hc1 : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4)
                (Fin.castLE (le_trans hle₂ hle₃) c.castSucc) = Fin.castLE hle₁N c.castSucc := Fin.ext rfl
            have ha1 : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4)
                (Fin.castLE (le_trans hle₂ hle₃) a.castSucc) = Fin.castLE hle₁N a.castSucc := Fin.ext rfl
            have hr1 : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4)
                (Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) = Fin.castLE hle₁N (Fin.last A.n) := Fin.ext rfl
            by_cases hz2 : r₂.1.n ≤ z.1
            · rw [ha2] at hza
              have h := hbd₂_N z (Fin.castLE hle₂ a.castSucc) hz2 hz3 hza.symm
              rcases h with h | h | h
              · exact hab (Fin.ext (by simpa using congrArg Fin.val h))
              · exact hca (Fin.ext (by simpa using congrArg Fin.val h)).symm
              · have hv : a.1 = A.n := congrArg Fin.val h; omega
            · by_cases hz1 : A₁.n ≤ z.1
              · rw [hc1] at hzc
                have h := hbd₁_N z c.castSucc hz1 (by omega) hzc.symm
                rcases h with h | h | h
                · exact hca (Fin.castSucc_inj.mp h)
                · exact hbc (Fin.castSucc_inj.mp h).symm
                · exact Fin.castSucc_ne_last c h
              · let z₁ : Fin A₁.n := ⟨z.1, by omega⟩
                have hz_eq : z = Fin.castLE hle₁N z₁ := Fin.ext rfl
                rw [hz_eq, hc1] at hzc; rw [hz_eq, ha1] at hza; rw [hz_eq, hr1] at hzr
                have hr_adj : A₁.S.G.Adj (Fin.last A.n) z₁ := (hind₁ _ _).mp hzr
                rw [hG₁] at hr_adj
                by_cases hzn : z.1 = A.n
                · have hzlast : z₁ = Fin.last A.n := Fin.ext hzn
                  rw [hzlast] at hr_adj; exact addStarGraph_adj_last_last _ _ _ _ hr_adj
                · have hzlt : z.1 < A.n := by change ¬ A.n + 1 ≤ z.1 at hz1; omega
                  let z' : Fin A.n := ⟨z.1, hzlt⟩
                  have hzcast : z₁ = z'.castSucc := Fin.ext rfl
                  rw [hzcast, addStarGraph_adj_last_left] at hr_adj
                  rcases hr_adj with hEq | hEq | hEq
                  · have : z₁ = a.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                    rw [this] at hza; exact G.loopless.irrefl _ hza
                  · exact hz_ex bN rfl (by rw [hz_eq]; exact Fin.ext (by change z'.1 = b.1; exact congrArg Fin.val hEq))
                  · have : z₁ = c.castSucc := hzcast.trans (congrArg Fin.castSucc hEq)
                    rw [this] at hzc; exact G.loopless.irrefl _ hzc)
        rw [hhead₃] at hih; dsimp only at hih
        have hfc : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4) (Fin.castLE (le_trans hle₂ hle₃) c.castSucc) = cN := Fin.ext rfl
        have hfa : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4) (Fin.castLE (le_trans hle₂ hle₃) a.castSucc) = aN := Fin.ext rfl
        have hfr : Fin.castLE (le_trans (by have := r₄.2.1; omega) hle_r4) (Fin.castLE (le_trans hle₂ hle₃) (Fin.last A.n)) = rN := Fin.ext rfl
        rw [hfc, hfa, hfr] at hih; exact hih
      rw [ht₁_eq, ht₂_eq, ht₃_eq]

private lemma decodeSub_stackTuple :
    ∀ (τ : List TTree) (A : AnyState) (hlen : τ.length ≤ A.S.faces.length)
      {N : ℕ} (G : SimpleGraph (Fin N)) (hle : (stackTuple τ A hlen).1.n ≤ N)
      (fuel : ℕ),
      (τ.map TTree.size).sum < fuel →
      (∀ u w : Fin (stackTuple τ A hlen).1.n,
        G.Adj (Fin.castLE hle u) (Fin.castLE hle w) ↔ (stackTuple τ A hlen).1.S.G.Adj u w) →
      (∀ f ∈ A.S.faces.take τ.length,
        (∀ z : Fin A.n, ¬ (A.S.G.Adj f.1 z ∧ A.S.G.Adj f.2.1 z ∧ A.S.G.Adj f.2.2 z)) ∧
        (∀ z : Fin N, (stackTuple τ A hlen).1.n ≤ z.1 →
          (∀ w : Fin (stackTuple τ A hlen).1.n, A.n ≤ w.1 → ¬ G.Adj z (Fin.castLE hle w)) ∧
          ¬ (G.Adj (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) f.1) z ∧
             G.Adj (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) f.2.1) z ∧
             G.Adj (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) f.2.2) z))) →
      ((A.S.faces.take τ.length).Pairwise fun f₁ f₂ =>
        ¬ ({f₁.1, f₁.2.1, f₁.2.2} : Finset (Fin A.n)) = {f₂.1, f₂.2.1, f₂.2.2}) →
      ∀ (j : ℕ) (hj : j < τ.length),
        decodeSub G fuel
          (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) (A.S.faces[j]'(by omega)).1)
          (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) (A.S.faces[j]'(by omega)).2.1)
          (Fin.castLE (le_trans (by have := (stackTuple τ A hlen).2.1; omega) hle) (A.S.faces[j]'(by omega)).2.2)
          none = τ[j]
  | [], _, _, _, _, _, _, _, _, _, _, j, hj => by simp at hj
  | t :: rest, A, hlen, N, G, hle, fuel, hfuel, hind, hcond, huniqF, j, hj => by
    have h0 : 0 < A.S.faces.length := by simp at hlen; omega
    let r₁ := stackTree t A h0
    have hlen₁ : rest.length ≤ r₁.1.S.faces.length := by
      rcases r₁.2.2 with ⟨_, hf₁⟩; rw [hf₁, List.length_map, List.length_tail]; simp at hlen; omega
    let r₂ := stackTuple rest r₁.1 hlen₁
    have hle_r2 : r₂.1.n ≤ N := hle
    have hind2 : ∀ u w : Fin r₂.1.n,
        G.Adj (Fin.castLE hle_r2 u) (Fin.castLE hle_r2 w) ↔ r₂.1.S.G.Adj u w := hind
    have hle₁ : A.n ≤ r₁.1.n := by have := r₁.2.1; omega
    have hle₂ : r₁.1.n ≤ r₂.1.n := by have := r₂.2.1; omega
    have hle₁N : r₁.1.n ≤ N := le_trans hle₂ hle_r2
    obtain ⟨h1_ind, _, h1_bd⟩ := stackTree_props t A h0
    obtain ⟨h2_ind, _, h2_bd⟩ := stackTuple_props rest r₁.1 hlen₁
    have hind₁ : ∀ u w : Fin r₁.1.n,
        G.Adj (Fin.castLE hle₁N u) (Fin.castLE hle₁N w) ↔ r₁.1.S.G.Adj u w := by
      intro u w
      have hc : ∀ x : Fin r₁.1.n, Fin.castLE hle₁N x = Fin.castLE hle_r2 (Fin.castLE hle₂ x) :=
        fun _ => Fin.ext rfl
      rw [hc u, hc w, hind2, h2_ind]
    have htake_eq : A.S.faces.take (t :: rest).length = A.S.faces[0] :: A.S.faces.tail.take rest.length := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i' => simp [List.getElem_take, List.getElem_tail]
    rw [htake_eq, List.pairwise_cons] at huniqF
    cases j with
    | zero =>
      -- Decode the head tree t on face A.S.faces[0]
      have hf0_cond := hcond A.S.faces[0] (by rw [htake_eq]; simp)
      have hfv0 := A.S.face_valid A.S.faces[0] (List.getElem_mem h0)
      have hcard3 : ∀ a b c : Fin A.n, a ≠ b → b ≠ c → c ≠ a →
          ({a, b, c} : Finset (Fin A.n)).card = 3 := by
        intro a b c hab hbc hca
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hca.symm]
      have hres := decodeSub_stackTree_ext t fuel A h0 G hle₁N none
        (by simp only [List.map_cons, List.sum_cons] at hfuel; omega)
        (fun _ h => by cases h)
        hind₁
        (fun z hz1 => by
          refine ⟨fun w hw => ?_, fun ⟨hza, hzb, hzc⟩ => ?_⟩
          · by_cases hz2 : r₂.1.n ≤ z.1
            · have hw_eq : Fin.castLE hle₁N w = Fin.castLE hle_r2 (Fin.castLE hle₂ w) := Fin.ext rfl
              rw [hw_eq]
              exact (hf0_cond.2 z hz2).1 (Fin.castLE hle₂ w) (by change A.n ≤ w.1; omega)
            · intro hadj
              let z₂ : Fin r₂.1.n := ⟨z.1, by omega⟩
              have hz_eq : z = Fin.castLE hle_r2 z₂ := Fin.ext rfl
              have hw_eq : Fin.castLE hle₁N w = Fin.castLE hle_r2 (Fin.castLE hle₂ w) := Fin.ext rfl
              rw [hz_eq, hw_eq, hind2] at hadj
              obtain ⟨f', hf', hfu⟩ := h2_bd z₂ hz1
              rcases r₁.2.2 with ⟨_, hf₁⟩
              rw [hf₁, ← List.map_take, List.mem_map] at hf'
              rcases hf' with ⟨f, _, rfl⟩
              have h := hfu w hadj
              dsimp only [castFaceLE] at h
              rcases h with h | h | h
              · have hv : w.1 = f.1.1 := congrArg Fin.val h; omega
              · have hv : w.1 = f.2.1.1 := congrArg Fin.val h; omega
              · have hv : w.1 = f.2.2.1 := congrArg Fin.val h; omega
          · by_cases hz2 : r₂.1.n ≤ z.1
            · exact (hf0_cond.2 z hz2).2 ⟨hza, hzb, hzc⟩
            · let z₂ : Fin r₂.1.n := ⟨z.1, by omega⟩
              have hz_eq : z = Fin.castLE hle_r2 z₂ := Fin.ext rfl
              obtain ⟨f', hf', hfu⟩ := h2_bd z₂ hz1
              rcases r₁.2.2 with ⟨_, hf₁⟩
              rw [hf₁, ← List.map_take, List.mem_map] at hf'
              rcases hf' with ⟨f, hf, rfl⟩
              have hfa : A.S.faces[0].1 ∈ ({f.1, f.2.1, f.2.2} : Finset (Fin A.n)) := by
                have hc : Fin.castLE (le_trans (by have := r₁.2.1; omega) hle₁N) A.S.faces[0].1 =
                    Fin.castLE hle_r2 (Fin.castLE hle₂ (Fin.castLE hle₁ A.S.faces[0].1)) := Fin.ext rfl
                rw [hz_eq, hc, hind2] at hza
                have h := hfu (Fin.castLE hle₁ A.S.faces[0].1) hza.symm
                dsimp only [castFaceLE] at h
                rcases h with h | h | h <;> simp [Fin.ext (by simpa using congrArg Fin.val h)]
              have hfb : A.S.faces[0].2.1 ∈ ({f.1, f.2.1, f.2.2} : Finset (Fin A.n)) := by
                have hc : Fin.castLE (le_trans (by have := r₁.2.1; omega) hle₁N) A.S.faces[0].2.1 =
                    Fin.castLE hle_r2 (Fin.castLE hle₂ (Fin.castLE hle₁ A.S.faces[0].2.1)) := Fin.ext rfl
                rw [hz_eq, hc, hind2] at hzb
                have h := hfu (Fin.castLE hle₁ A.S.faces[0].2.1) hzb.symm
                dsimp only [castFaceLE] at h
                rcases h with h | h | h <;> simp [Fin.ext (by simpa using congrArg Fin.val h)]
              have hfc : A.S.faces[0].2.2 ∈ ({f.1, f.2.1, f.2.2} : Finset (Fin A.n)) := by
                have hc : Fin.castLE (le_trans (by have := r₁.2.1; omega) hle₁N) A.S.faces[0].2.2 =
                    Fin.castLE hle_r2 (Fin.castLE hle₂ (Fin.castLE hle₁ A.S.faces[0].2.2)) := Fin.ext rfl
                rw [hz_eq, hc, hind2] at hzc
                have h := hfu (Fin.castLE hle₁ A.S.faces[0].2.2) hzc.symm
                dsimp only [castFaceLE] at h
                rcases h with h | h | h <;> simp [Fin.ext (by simpa using congrArg Fin.val h)]
              have hsub : ({A.S.faces[0].1, A.S.faces[0].2.1, A.S.faces[0].2.2} : Finset (Fin A.n)) ⊆
                  {f.1, f.2.1, f.2.2} := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              have hf_fv := A.S.face_valid f (List.mem_of_mem_tail (List.mem_of_mem_take hf))
              have heq_set : ({A.S.faces[0].1, A.S.faces[0].2.1, A.S.faces[0].2.2} : Finset (Fin A.n)) =
                  {f.1, f.2.1, f.2.2} :=
                Finset.eq_of_subset_of_card_le hsub (by
                  rw [hcard3 _ _ _ hfv0.1 hfv0.2.1 hfv0.2.2.1,
                      hcard3 _ _ _ hf_fv.1 hf_fv.2.1 hf_fv.2.2.1])
              exact huniqF.1 f hf heq_set)
        (fun z hzA _ ⟨hza, hzb, hzc⟩ => by
          let z₀ : Fin A.n := ⟨z.1, hzA⟩
          have hz_eq : z = Fin.castLE hle₁N (Fin.castLE hle₁ z₀) := Fin.ext rfl
          have hc : ∀ x : Fin A.n,
              Fin.castLE (le_trans (by have := r₁.2.1; omega) hle₁N) x = Fin.castLE hle₁N (Fin.castLE hle₁ x) :=
            fun _ => Fin.ext rfl
          rw [hz_eq, hc, hind₁, h1_ind] at hza hzb hzc
          exact hf0_cond.1 z₀ ⟨hza, hzb, hzc⟩)
      exact hres
    | succ j' =>
      -- Apply IH to rest on r₁.1!
      rcases r₁.2.2 with ⟨hle₁', hf₁⟩
      have hih := decodeSub_stackTuple rest r₁.1 hlen₁ G hle_r2 fuel
        (by simp only [List.map_cons, List.sum_cons] at hfuel; omega)
        hind2
        (fun f' hf' => by
          rw [hf₁, ← List.map_take, List.mem_map] at hf'
          rcases hf' with ⟨f, hf, rfl⟩
          have hf_mem : f ∈ A.S.faces.take (t :: rest).length := by
            rw [htake_eq]; exact List.mem_cons_of_mem _ hf
          have hfc := hcond f hf_mem
          have hfv0 := A.S.face_valid A.S.faces[0] (List.getElem_mem h0)
          have hfv := A.S.face_valid f (List.mem_of_mem_tail (List.mem_of_mem_take hf))
          have hcard3 : ∀ a b c : Fin A.n, a ≠ b → b ≠ c → c ≠ a →
              ({a, b, c} : Finset (Fin A.n)).card = 3 := by
            intro a b c hab hbc hca
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hbc]
            · simp [hab, hca.symm]
          refine ⟨fun z ⟨hza, hzb, hzc⟩ => ?_, fun z hz2 => ?_⟩
          · dsimp only [castFaceLE] at hza hzb hzc
            by_cases hzA : z.1 < A.n
            · let z₀ : Fin A.n := ⟨z.1, hzA⟩
              have hz_eq : z = Fin.castLE hle₁ z₀ := Fin.ext rfl
              rw [hz_eq] at hza hzb hzc
              exact hfc.1 z₀ ⟨(h1_ind _ _).mp hza, (h1_ind _ _).mp hzb, (h1_ind _ _).mp hzc⟩
            · have h1 := h1_bd z f.1 (by omega) hza.symm
              have h2 := h1_bd z f.2.1 (by omega) hzb.symm
              have h3 := h1_bd z f.2.2 (by omega) hzc.symm
              have hsub : ({f.1, f.2.1, f.2.2} : Finset (Fin A.n)) ⊆
                  {A.S.faces[0].1, A.S.faces[0].2.1, A.S.faces[0].2.2} := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl <;> assumption
              have heq_set : ({A.S.faces[0].1, A.S.faces[0].2.1, A.S.faces[0].2.2} : Finset (Fin A.n)) =
                  {f.1, f.2.1, f.2.2} :=
                (Finset.eq_of_subset_of_card_le hsub (by
                  rw [hcard3 _ _ _ hfv0.1 hfv0.2.1 hfv0.2.2.1,
                      hcard3 _ _ _ hfv.1 hfv.2.1 hfv.2.2.1])).symm
              exact huniqF.1 f hf heq_set
          · refine ⟨fun w hw => (hfc.2 z hz2).1 w (by omega), ?_⟩
            dsimp only [castFaceLE]
            have hc1 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle_r2) (Fin.castLE hle₁' f.1) =
                Fin.castLE (le_trans (by have := (stackTuple (t :: rest) A hlen).2.1; omega) hle) f.1 := Fin.ext rfl
            have hc2 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle_r2) (Fin.castLE hle₁' f.2.1) =
                Fin.castLE (le_trans (by have := (stackTuple (t :: rest) A hlen).2.1; omega) hle) f.2.1 := Fin.ext rfl
            have hc3 : Fin.castLE (le_trans (by have := r₂.2.1; omega) hle_r2) (Fin.castLE hle₁' f.2.2) =
                Fin.castLE (le_trans (by have := (stackTuple (t :: rest) A hlen).2.1; omega) hle) f.2.2 := Fin.ext rfl
            rw [hc1, hc2, hc3]; exact (hfc.2 z hz2).2)
        (by
          rw [hf₁, ← List.map_take, List.pairwise_map]
          refine huniqF.2.imp (fun {f₁ f₂} hne heq => hne ?_)
          have hfinj : Function.Injective (Fin.castLE hle₁') := Fin.castLE_injective hle₁'
          have himg : Finset.image (Fin.castLE hle₁') ({f₁.1, f₁.2.1, f₁.2.2} : Finset (Fin A.n)) =
              Finset.image (Fin.castLE hle₁') ({f₂.1, f₂.2.1, f₂.2.2} : Finset (Fin A.n)) := by
            simpa [castFaceLE] using heq
          exact Finset.image_injective hfinj himg)
        j' (by simp at hj; omega)
      have hj'_lt : j' < r₁.1.S.faces.length := by
        rw [hf₁, List.length_map, List.length_tail]; simp at hlen hj; omega
      have hfj : r₁.1.S.faces[j']'hj'_lt =
          castFaceLE hle₁' (A.S.faces[j' + 1]'(by simp at hlen hj; omega)) := by
        have : r₁.1.S.faces[j']? = some (castFaceLE hle₁' (A.S.faces[j' + 1]'(by simp at hlen hj; omega))) := by
          rw [hf₁, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_tail]; simp at hlen hj; omega),
            List.getElem_tail]; rfl
        rw [List.getElem?_eq_getElem hj'_lt] at this; exact Option.some.inj this
      simpa only [hfj, castFaceLE, Fin.castLE_castLE, List.getElem_cons_succ] using hih

/- ### Generic `K_4`-free min-deg-4 base rigidity and automorphism anchor bounds -/

private def checkGoodBase {v : ℕ} (B : BaseSpec v) : Bool :=
  -- min degree >= 4
  (List.finRange v).all (fun u =>
    decide (4 ≤ ((List.finRange v).filter (fun w => baseAdj B u w)).length)) &&
  -- K4-free (no vertex adjacent to all 3 vertices of any face)
  B.faces.all (fun f =>
    (List.finRange v).all (fun z =>
      !(baseAdj B f.1 z && baseAdj B f.2.1 z && baseAdj B f.2.2 z))) &&
  -- pairwise distinct face vertex sets
  checkPairwise (fun f₁ f₂ =>
    let s1 := [f₁.1, f₁.2.1, f₁.2.2]
    let s2 := [f₂.1, f₂.2.1, f₂.2.2]
    !(s1.all (fun x => s2.any (· == x)) && s2.all (fun x => s1.any (· == x)))) B.faces

private def propStep {v : ℕ} (B : BaseSpec v) (F : List (Fin v)) : List (Fin v) :=
  let deg (u : Fin v) := ((List.finRange v).filter (fun w => baseAdj B u w)).length
  let sig (u : Fin v) := (deg u, F.map (fun y => baseAdj B u y))
  (List.finRange v).filter (fun u =>
    F.any (· == u) ||
    ((List.finRange v).filter (fun x => !F.any (· == x) && decide (sig x = sig u))).length == 1)

private def propN {v : ℕ} (B : BaseSpec v) : ℕ → List (Fin v) → List (Fin v)
  | 0, F => F
  | k + 1, F => propN B k (propStep B F)

private def anchorDetermines {v : ℕ} (B : BaseSpec v) (anc : List (Fin v)) : Bool :=
  let F := propN B v anc
  (List.finRange v).all (fun u => F.any (· == u))

private lemma aut_eq_of_anchorDetermines {v : ℕ} (B : BaseSpec v) (hB : checkBaseSpec B = true)
    (anc : List (Fin v)) (hdet : anchorDetermines B anc = true)
    (ψ : (baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G)
    (hfix : ∀ a ∈ anc, ψ a = a) : ∀ u : Fin v, ψ u = u := by
  have hadj : ∀ x y : Fin v, (baseSpec_to_planeState B hB).G.Adj x y ↔ baseAdj B x y = true :=
    baseSpec_to_planeState_adj B hB
  have hbase_adj_psi : ∀ x y : Fin v, baseAdj B (ψ x) (ψ y) = baseAdj B x y := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [← hadj, ← hadj]
    exact ψ.map_rel_iff
  have hdeg_psi : ∀ u : Fin v,
      ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)).length =
      ((List.finRange v).filter (fun w => baseAdj B u w)).length := by
    intro u
    have hperm : (((List.finRange v).filter (fun w => baseAdj B u w)).map ψ).Perm
        ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)) := by
      rw [List.perm_ext_iff_of_nodup (((List.nodup_finRange v).filter _).map ψ.injective)
        ((List.nodup_finRange v).filter _)]
      intro x
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [hbase_adj_psi]; exact hw
      · intro hx
        refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
        have := hbase_adj_psi u (ψ.symm x)
        rw [ψ.apply_symm_apply] at this
        rw [← this]; exact hx
    rw [← hperm.length_eq, List.length_map]
  have hstep : ∀ (F : List (Fin v)), (∀ y ∈ F, ψ y = y) →
      ∀ u ∈ propStep B F, ψ u = u := by
    intro F hF u hu
    unfold propStep at hu
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq] at hu
    rcases hu with ⟨y, hyF, rfl⟩ | huniq
    · exact hF y hyF
    · by_cases huF : u ∈ F
      · exact hF u huF
      · have hnot_u : (F.any (· == u)) = false := by
          rw [Bool.eq_false_iff]; intro h
          rcases List.any_eq_true.mp h with ⟨y, hy, hEq⟩
          rw [beq_iff_eq] at hEq; subst hEq; exact huF hy
        have hnot_pu : (F.any (· == ψ u)) = false := by
          rw [Bool.eq_false_iff]; intro h
          rcases List.any_eq_true.mp h with ⟨y, hy, hEq⟩
          rw [beq_iff_eq] at hEq
          have : ψ u = ψ y := hEq.symm.trans (hF y hy).symm
          exact huF (ψ.injective this ▸ hy)
        have hsig_eq : (((List.finRange v).filter (fun w => baseAdj B (ψ u) w)).length,
            F.map (fun y => baseAdj B (ψ u) y)) =
            (((List.finRange v).filter (fun w => baseAdj B u w)).length,
            F.map (fun y => baseAdj B u y)) := by
          refine Prod.ext (hdeg_psi u) ?_
          apply List.map_congr_left
          intro y hy
          have := hbase_adj_psi u y
          rw [hF y hy] at this
          exact this
        let L := (List.finRange v).filter (fun x =>
          !F.any (· == x) && decide ((((List.finRange v).filter (fun w => baseAdj B x w)).length,
            F.map (fun y => baseAdj B x y)) =
            (((List.finRange v).filter (fun w => baseAdj B u w)).length,
            F.map (fun y => baseAdj B u y))))
        have hlen1 : L.length = 1 := huniq
        have hu_mem : u ∈ L := by
          simp [L, hnot_u]
        have hpu_mem : ψ u ∈ L := by
          simp only [L, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq]
          exact ⟨hnot_pu, hsig_eq⟩
        obtain ⟨x₀, hx₀⟩ := List.length_eq_one_iff.mp hlen1
        rw [hx₀, List.mem_singleton] at hu_mem hpu_mem
        exact hpu_mem.trans hu_mem.symm
  have hpropN : ∀ k F, (∀ y ∈ F, ψ y = y) → ∀ u ∈ propN B k F, ψ u = u := by
    intro k
    induction k with
    | zero => intro F hF u hu; exact hF u hu
    | succ k ih => intro F hF u hu; exact ih (propStep B F) (hstep F hF) u hu
  intro u
  unfold anchorDetermines at hdet
  have hu := List.all_eq_true.mp hdet u (List.mem_finRange u)
  rcases List.any_eq_true.mp hu with ⟨y, hy, hEq⟩
  rw [beq_iff_eq] at hEq; subst hEq
  exact hpropN v anc hfix y hy

private def validImg2 {v : ℕ} (B : BaseSpec v) (a b : Fin v) : List (Fin v × Fin v) :=
  let deg (u : Fin v) := ((List.finRange v).filter (fun w => baseAdj B u w)).length
  (List.finRange v).flatMap fun x =>
    ((List.finRange v).filter fun y =>
      x != y && deg x == deg a && deg y == deg b && baseAdj B x y == baseAdj B a b).map
        (fun y => (x, y))

private def validImg3 {v : ℕ} (B : BaseSpec v) (a b c : Fin v) : List (Fin v × Fin v × Fin v) :=
  let deg (u : Fin v) := ((List.finRange v).filter (fun w => baseAdj B u w)).length
  (List.finRange v).flatMap fun x =>
    (List.finRange v).flatMap fun y =>
      ((List.finRange v).filter fun z =>
        x != y && y != z && z != x &&
        deg x == deg a && deg y == deg b && deg z == deg c &&
        baseAdj B x y == baseAdj B a b && baseAdj B y z == baseAdj B b c &&
        baseAdj B z x == baseAdj B c a).map (fun z => (x, y, z))

private lemma card_aut_le_of_anchor2 {v : ℕ} (B : BaseSpec v) (hB : checkBaseSpec B = true)
    (a b : Fin v) (hab : a ≠ b) (hdet : anchorDetermines B [a, b] = true)
    {K : ℕ} (hlen : (validImg2 B a b).length = K) :
    Finite ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ∧
    Nat.card ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ≤ K := by
  classical
  let G := (baseSpec_to_planeState B hB).G
  have hadj : ∀ x y : Fin v, G.Adj x y ↔ baseAdj B x y = true :=
    baseSpec_to_planeState_adj B hB
  have hmem : ∀ ψ : G ≃g G, (ψ a, ψ b) ∈ (validImg2 B a b).toFinset := by
    intro ψ
    rw [List.mem_toFinset]
    have hba : ∀ x y : Fin v, baseAdj B (ψ x) (ψ y) = baseAdj B x y := fun x y =>
      Bool.eq_iff_iff.mpr (by rw [← hadj, ← hadj]; exact ψ.map_rel_iff)
    have hdeg : ∀ u : Fin v,
        ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)).length =
        ((List.finRange v).filter (fun w => baseAdj B u w)).length := by
      intro u
      have hperm : (((List.finRange v).filter (fun w => baseAdj B u w)).map ψ).Perm
          ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)) := by
        rw [List.perm_ext_iff_of_nodup (((List.nodup_finRange v).filter _).map ψ.injective)
          ((List.nodup_finRange v).filter _)]
        intro x
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨fun ⟨w, hw, hEq⟩ => by subst hEq; rw [hba]; exact hw,
          fun hx => ⟨ψ.symm x, by have := hba u (ψ.symm x); rw [ψ.apply_symm_apply] at this; rw [← this]; exact hx,
            ψ.apply_symm_apply x⟩⟩
      rw [← hperm.length_eq, List.length_map]
    unfold validImg2
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨ψ a, ψ b, ⟨⟨⟨fun h => hab (ψ.injective h), hdeg a⟩, hdeg b⟩, hba a b⟩, rfl⟩
  have hinj : Function.Injective (fun ψ : G ≃g G => (⟨(ψ a, ψ b), hmem ψ⟩ : { p // p ∈ (validImg2 B a b).toFinset })) := by
    intro ψ₁ ψ₂ hEq
    have hp : (ψ₁ a, ψ₁ b) = (ψ₂ a, ψ₂ b) := congrArg Subtype.val hEq
    have hfix : ∀ u ∈ [a, b], (ψ₂.trans ψ₁.symm) u = u := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu
      · rw [hu]; change ψ₁.symm (ψ₂ a) = a; rw [← (Prod.mk.inj hp).1, ψ₁.symm_apply_apply]
      · rw [hu]; change ψ₁.symm (ψ₂ b) = b; rw [← (Prod.mk.inj hp).2, ψ₁.symm_apply_apply]
    have hall := aut_eq_of_anchorDetermines B hB [a, b] hdet (ψ₂.trans ψ₁.symm) hfix
    exact RelIso.ext fun u => (ψ₁.symm_apply_eq.mp (hall u)).symm
  have hfin : Finite (G ≃g G) := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  calc Nat.card (G ≃g G)
      ≤ Nat.card { p // p ∈ (validImg2 B a b).toFinset } := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card { p // p ∈ (validImg2 B a b).toFinset } := Nat.card_eq_fintype_card
    _ = (validImg2 B a b).toFinset.card := Fintype.card_coe _
    _ ≤ (validImg2 B a b).length := List.toFinset_card_le _
    _ = K := hlen

private lemma card_aut_le_of_anchor3 {v : ℕ} (B : BaseSpec v) (hB : checkBaseSpec B = true)
    (a b c : Fin v) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hdet : anchorDetermines B [a, b, c] = true)
    {K : ℕ} (hlen : (validImg3 B a b c).length = K) :
    Finite ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ∧
    Nat.card ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ≤ K := by
  classical
  let G := (baseSpec_to_planeState B hB).G
  have hadj : ∀ x y : Fin v, G.Adj x y ↔ baseAdj B x y = true :=
    baseSpec_to_planeState_adj B hB
  have hmem : ∀ ψ : G ≃g G, (ψ a, ψ b, ψ c) ∈ (validImg3 B a b c).toFinset := by
    intro ψ
    rw [List.mem_toFinset]
    have hba : ∀ x y : Fin v, baseAdj B (ψ x) (ψ y) = baseAdj B x y := fun x y =>
      Bool.eq_iff_iff.mpr (by rw [← hadj, ← hadj]; exact ψ.map_rel_iff)
    have hdeg : ∀ u : Fin v,
        ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)).length =
        ((List.finRange v).filter (fun w => baseAdj B u w)).length := by
      intro u
      have hperm : (((List.finRange v).filter (fun w => baseAdj B u w)).map ψ).Perm
          ((List.finRange v).filter (fun w => baseAdj B (ψ u) w)) := by
        rw [List.perm_ext_iff_of_nodup (((List.nodup_finRange v).filter _).map ψ.injective)
          ((List.nodup_finRange v).filter _)]
        intro x
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨fun ⟨w, hw, hEq⟩ => by subst hEq; rw [hba]; exact hw,
          fun hx => ⟨ψ.symm x, by have := hba u (ψ.symm x); rw [ψ.apply_symm_apply] at this; rw [← this]; exact hx,
            ψ.apply_symm_apply x⟩⟩
      rw [← hperm.length_eq, List.length_map]
    unfold validImg3
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨ψ a, ψ b, ψ c, ⟨⟨⟨⟨⟨⟨⟨⟨fun h => hab (ψ.injective h), fun h => hbc (ψ.injective h)⟩,
      fun h => hca (ψ.injective h)⟩, hdeg a⟩, hdeg b⟩, hdeg c⟩,
      hba a b⟩, hba b c⟩, hba c a⟩, rfl⟩
  have hinj : Function.Injective (fun ψ : G ≃g G =>
      (⟨(ψ a, ψ b, ψ c), hmem ψ⟩ : { p // p ∈ (validImg3 B a b c).toFinset })) := by
    intro ψ₁ ψ₂ hEq
    have hp : (ψ₁ a, ψ₁ b, ψ₁ c) = (ψ₂ a, ψ₂ b, ψ₂ c) := congrArg Subtype.val hEq
    have ha_eq : ψ₁ a = ψ₂ a := congrArg Prod.fst hp
    have hb_eq : ψ₁ b = ψ₂ b := congrArg (fun p => p.2.1) hp
    have hc_eq : ψ₁ c = ψ₂ c := congrArg (fun p => p.2.2) hp
    have hfix : ∀ u ∈ [a, b, c], (ψ₂.trans ψ₁.symm) u = u := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu
      · rw [hu]; change ψ₁.symm (ψ₂ a) = a; rw [← ha_eq, ψ₁.symm_apply_apply]
      · rw [hu]; change ψ₁.symm (ψ₂ b) = b; rw [← hb_eq, ψ₁.symm_apply_apply]
      · rw [hu]; change ψ₁.symm (ψ₂ c) = c; rw [← hc_eq, ψ₁.symm_apply_apply]
    have hall := aut_eq_of_anchorDetermines B hB [a, b, c] hdet (ψ₂.trans ψ₁.symm) hfix
    exact RelIso.ext fun u => (ψ₁.symm_apply_eq.mp (hall u)).symm
  have hfin : Finite (G ≃g G) := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  calc Nat.card (G ≃g G)
      ≤ Nat.card { p // p ∈ (validImg3 B a b c).toFinset } := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card { p // p ∈ (validImg3 B a b c).toFinset } := Nat.card_eq_fintype_card
    _ = (validImg3 B a b c).toFinset.card := Fintype.card_coe _
    _ ≤ (validImg3 B a b c).length := List.toFinset_card_le _
    _ = K := hlen

/- ### Main family extraction theorem for a good base `B` -/

private noncomputable def stackedGraph {v : ℕ} (B : BaseSpec v) (hB : checkBaseSpec B = true)
    (m : ℕ) (τ : TTuple B.faces.length m) : PlaneState (v + m) := by
  let S₀ := baseSpec_to_planeState B hB
  have hlen : τ.1.length ≤ S₀.faces.length := by
    have h1 := (allTuples_mem B.faces.length m τ.1).mp τ.2
    rw [baseSpec_to_planeState_faces B hB, h1.1]
  let r := stackTuple τ.1 ⟨v, S₀⟩ hlen
  have hn : r.1.n = v + m := by
    have h1 := (allTuples_mem B.faces.length m τ.1).mp τ.2
    have h2 : r.1.n = v + (τ.1.map TTree.size).sum := r.2.1
    omega
  exact castPlaneState hn r.1.S

private lemma baseFamily_classes {v : ℕ} (B : BaseSpec v) (hB : checkBaseSpec B = true)
    (hgood : checkGoodBase B = true) {K : ℕ}
    (_hKpos : 0 < K)
    (haut : Finite ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ∧
      Nat.card ((baseSpec_to_planeState B hB).G ≃g (baseSpec_to_planeState B hB).G) ≤ K)
    (m : ℕ) :
    ∃ (q : ℕ) (G_of : Fin q → SimpleGraph (Fin (v + m))),
      F_rec B.faces.length m / K ≤ q ∧
      (∀ i, ThreeConnected (G_of i) ∧ HasPlaneDrawing (G_of i) ∧ (G_of i).edgeSet.ncard = 3 * (v + m) - 6) ∧
      (∀ i, (core4 (G_of i)).ncard = v ∧
        ∃ _φ : (baseSpec_to_planeState B hB).G ≃g (G_of i).induce (core4 (G_of i)), True) ∧
      (∀ i j, Nonempty (G_of i ≃g G_of j) → i = j) := by
  classical
  let S₀ := baseSpec_to_planeState B hB
  have hF_S₀ : S₀.faces = B.faces := baseSpec_to_planeState_faces B hB
  have hadj_S₀ : ∀ x y : Fin v, S₀.G.Adj x y ↔ baseAdj B x y = true :=
    baseSpec_to_planeState_adj B hB
  unfold checkGoodBase at hgood
  simp only [Bool.and_eq_true] at hgood
  rcases hgood with ⟨⟨hmin4, hk4⟩, hpwF⟩
  -- core4 S₀.G = Set.univ
  have hc4_S₀ : core4 S₀.G = Set.univ := by
    apply core4_univ_of_minDeg4
    intro u
    have hu := List.all_eq_true.mp hmin4 u (List.mem_finRange u)
    rw [decide_eq_true_eq] at hu
    have hset : S₀.G.neighborSet u =
        (((List.finRange v).filter (fun w => baseAdj B u w)).toFinset : Set (Fin v)) := by
      ext w; simp [SimpleGraph.mem_neighborSet, hadj_S₀]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange v).filter _)]
    exact hu
  -- K4-free and pairwise distinct face sets on S₀
  have hk4_S₀ : ∀ f ∈ S₀.faces, ∀ z : Fin v, ¬ (S₀.G.Adj f.1 z ∧ S₀.G.Adj f.2.1 z ∧ S₀.G.Adj f.2.2 z) := by
    intro f hf z ⟨h1, h2, h3⟩
    rw [hF_S₀] at hf
    have hz := List.all_eq_true.mp (List.all_eq_true.mp hk4 f hf) z (List.mem_finRange z)
    rw [hadj_S₀] at h1 h2 h3
    simp [h1, h2, h3] at hz
  have huniqF_S₀ : S₀.faces.Pairwise fun f₁ f₂ =>
      ¬ ({f₁.1, f₁.2.1, f₁.2.2} : Finset (Fin v)) = {f₂.1, f₂.2.1, f₂.2.2} := by
    rw [hF_S₀]
    refine pairwise_of_checkPairwise (fun f₁ f₂ hchk heq => ?_) B.faces hpwF
    have hboth : ([f₁.1, f₁.2.1, f₁.2.2].all (fun x => [f₂.1, f₂.2.1, f₂.2.2].any (· == x)) &&
        [f₂.1, f₂.2.1, f₂.2.2].all (fun x => [f₁.1, f₁.2.1, f₁.2.2].any (· == x))) = true := by
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hmem : x ∈ ({f₁.1, f₁.2.1, f₁.2.2} : Finset (Fin v)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp
        rw [heq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp
      · have hmem : x ∈ ({f₂.1, f₂.2.1, f₂.2.2} : Finset (Fin v)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp
        rw [← heq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp
    rw [hboth] at hchk; simp at hchk
  -- Properties of each stackedGraph B hB m τ
  let S_of (τ : TTuple B.faces.length m) : PlaneState (v + m) := stackedGraph B hB m τ
  have hle_vm : v ≤ v + m := Nat.le_add_right v m
  have hS_props : ∀ τ : TTuple B.faces.length m,
      (∀ u w : Fin v, (S_of τ).G.Adj (Fin.castLE hle_vm u) (Fin.castLE hle_vm w) ↔ S₀.G.Adj u w) ∧
      (core4 (S_of τ).G = Fin.castLE hle_vm '' Set.univ) ∧
      (∀ (j : ℕ) (hj : j < B.faces.length),
        decodeSub (S_of τ).G (m + 1)
          (Fin.castLE hle_vm (B.faces[j]).1)
          (Fin.castLE hle_vm (B.faces[j]).2.1)
          (Fin.castLE hle_vm (B.faces[j]).2.2)
          none = τ.1[j]'(by have := (allTuples_mem B.faces.length m τ.1).mp τ.2; omega)) := by
    intro τ
    have hτ := (allTuples_mem B.faces.length m τ.1).mp τ.2
    have hlen : τ.1.length ≤ S₀.faces.length := by rw [hF_S₀, hτ.1]
    let r := stackTuple τ.1 ⟨v, S₀⟩ hlen
    have hn : r.1.n = v + m := by have h2 : r.1.n = v + (τ.1.map TTree.size).sum := r.2.1; omega
    obtain ⟨h_ind, h_c4, _⟩ := stackTuple_props τ.1 ⟨v, S₀⟩ hlen
    have hdec := decodeSub_stackTuple τ.1 ⟨v, S₀⟩ hlen r.1.S.G (le_refl r.1.n) (m + 1)
      (by omega)
      (fun u w => Iff.rfl)
      (fun f hf => ⟨hk4_S₀ f (List.mem_of_mem_take hf), fun z hz => by
        have hzlt : z.1 < (stackTuple τ.1 ⟨v, S₀⟩ hlen).1.n := z.2; omega⟩)
      (by have : S₀.faces.take τ.1.length = S₀.faces := List.take_of_length_le (by rw [hF_S₀, hτ.1])
          rw [this]; exact huniqF_S₀)
    -- Transport from r.1.S (on Fin r.1.n) to castPlaneState hn r.1.S (on Fin (v + m))
    have htrans : ∀ {k : ℕ} (hk : r.1.n = k) (hle' : v ≤ k),
        (∀ u w : Fin v, (castPlaneState hk r.1.S).G.Adj (Fin.castLE hle' u) (Fin.castLE hle' w) ↔ S₀.G.Adj u w) ∧
        (core4 (castPlaneState hk r.1.S).G = Fin.castLE hle' '' Set.univ) ∧
        (∀ (j : ℕ) (hj : j < B.faces.length),
          decodeSub (castPlaneState hk r.1.S).G (m + 1)
            (Fin.castLE hle' (B.faces[j]).1)
            (Fin.castLE hle' (B.faces[j]).2.1)
            (Fin.castLE hle' (B.faces[j]).2.2)
            none = τ.1[j]'(by omega)) := by
      rintro k rfl hle'
      refine ⟨h_ind, ?_, ?_⟩
      · change core4 r.1.S.G = Fin.castLE hle' '' Set.univ
        rw [h_c4, hc4_S₀]
      · intro j hj
        have hj' : j < τ.1.length := by omega
        have h := hdec j hj'
        have hF_get : S₀.faces[j]'(by rw [hF_S₀]; exact hj) = B.faces[j] := by
          simp [hF_S₀]
        have h1 : Fin.castLE hle' (B.faces[j]).1 =
            Fin.castLE (le_trans (by have := r.2.1; omega) (le_refl r.1.n)) (S₀.faces[j]'(by rw [hF_S₀]; exact hj)).1 := by
          rw [hF_get]
        have h2 : Fin.castLE hle' (B.faces[j]).2.1 =
            Fin.castLE (le_trans (by have := r.2.1; omega) (le_refl r.1.n)) (S₀.faces[j]'(by rw [hF_S₀]; exact hj)).2.1 := by
          rw [hF_get]
        have h3 : Fin.castLE hle' (B.faces[j]).2.2 =
            Fin.castLE (le_trans (by have := r.2.1; omega) (le_refl r.1.n)) (S₀.faces[j]'(by rw [hF_S₀]; exact hj)).2.2 := by
          rw [hF_get]
        change decodeSub r.1.S.G (m + 1) _ _ _ none = _
        rw [h1, h2, h3]
        exact h
    exact htrans hn hle_vm
  -- Equivalence relation on TTuple by graph isomorphism
  let setoid : Setoid (TTuple B.faces.length m) :=
    { r := fun τ₁ τ₂ => Nonempty ((S_of τ₁).G ≃g (S_of τ₂).G)
      iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
        fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩ }
  let Q := Quotient setoid
  -- Bound each equivalence class size by K using core4 restriction + decodeSub
  have hfiber_le : ∀ q : Q,
      Fintype.card { τ : TTuple B.faces.length m // Quotient.mk setoid τ = q } ≤ K := by
    intro q
    let τ₁ : TTuple B.faces.length m := Quotient.out q
    -- For each τ in the class of τ₁, choose an isomorphism φ : (S_of τ₁).G ≃g (S_of τ).G
    have hex_iso : ∀ x : { τ : TTuple B.faces.length m // Quotient.mk setoid τ = q },
        Nonempty ((S_of τ₁).G ≃g (S_of x.1).G) := fun x =>
      Quotient.exact ((Quotient.out_eq q).trans x.2.symm)
    let φ_of : ∀ x : { τ : TTuple B.faces.length m // Quotient.mk setoid τ = q },
        (S_of τ₁).G ≃g (S_of x.1).G := fun x => Classical.choice (hex_iso x)
    -- Restrict φ_of x to an automorphism of S₀.G via core4
    have hrestrict : ∀ x : { τ : TTuple B.faces.length m // Quotient.mk setoid τ = q },
        ∃ ψ : S₀.G ≃g S₀.G, ∀ u : Fin v, φ_of x (Fin.castLE hle_vm u) = Fin.castLE hle_vm (ψ u) := by
      intro x
      have hc1 := (hS_props τ₁).2.1
      have hc2 := (hS_props x.1).2.1
      have himg := core4_iso_image (φ_of x)
      rw [hc1, hc2] at himg
      have hfwd : ∀ u : Fin v, ∃ w : Fin v, φ_of x (Fin.castLE hle_vm u) = Fin.castLE hle_vm w := by
        intro u
        have hmem : φ_of x (Fin.castLE hle_vm u) ∈ Fin.castLE hle_vm '' Set.univ := by
          rw [← himg]; exact ⟨Fin.castLE hle_vm u, ⟨u, Set.mem_univ u, rfl⟩, rfl⟩
        rcases hmem with ⟨w, _, hw⟩
        exact ⟨w, hw.symm⟩
      choose f hf using hfwd
      have hf_inj : Function.Injective f := fun u₁ u₂ heq =>
        Fin.castLE_injective hle_vm ((φ_of x).injective (by rw [hf u₁, hf u₂, heq]))
      let e : Fin v ≃ Fin v := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨{ toEquiv := e, map_rel_iff' := fun {u w} => ?_ }, hf⟩
      change S₀.G.Adj (f u) (f w) ↔ S₀.G.Adj u w
      rw [← (hS_props x.1).1, ← hf u, ← hf w, (φ_of x).map_rel_iff, (hS_props τ₁).1]
    choose ψ_of hψ_of using hrestrict
    -- ψ_of is injective on the fiber!
    have hψ_inj : Function.Injective ψ_of := by
      intro x₁ x₂ heq
      apply Subtype.ext
      apply Subtype.ext
      have hl1 := ((allTuples_mem B.faces.length m x₁.1.1).mp x₁.1.2).1
      have hl2 := ((allTuples_mem B.faces.length m x₂.1.1).mp x₂.1.2).1
      apply List.ext_getElem (by omega)
      intro j hj1 hj2
      have hjB : j < B.faces.length := by omega
      have hdec1 := (hS_props x₁.1).2.2 j hjB
      have hdec2 := (hS_props x₂.1).2.2 j hjB
      rw [← hdec1, ← hdec2]
      have hψ_inv : ∀ u : Fin v, (φ_of x₁).symm (Fin.castLE hle_vm u) =
          Fin.castLE hle_vm ((ψ_of x₁).symm u) := by
        intro u
        apply (φ_of x₁).injective
        rw [(φ_of x₁).apply_symm_apply, hψ_of x₁, (ψ_of x₁).apply_symm_apply]
      have hψ_inv2 : ∀ u : Fin v, (φ_of x₂).symm (Fin.castLE hle_vm u) =
          Fin.castLE hle_vm ((ψ_of x₂).symm u) := by
        intro u
        apply (φ_of x₂).injective
        rw [(φ_of x₂).apply_symm_apply, hψ_of x₂, (ψ_of x₂).apply_symm_apply]
      have h1 := decodeSub_iso (φ_of x₁).symm (m + 1)
        (Fin.castLE hle_vm (B.faces[j]).1) (Fin.castLE hle_vm (B.faces[j]).2.1)
        (Fin.castLE hle_vm (B.faces[j]).2.2) none
      have h2 := decodeSub_iso (φ_of x₂).symm (m + 1)
        (Fin.castLE hle_vm (B.faces[j]).1) (Fin.castLE hle_vm (B.faces[j]).2.1)
        (Fin.castLE hle_vm (B.faces[j]).2.2) none
      simp only [Option.map_none] at h1 h2
      rw [← h1, ← h2, hψ_inv, hψ_inv, hψ_inv, hψ_inv2, hψ_inv2, hψ_inv2, heq]
    have : Finite (S₀.G ≃g S₀.G) := haut.1
    rw [← Nat.card_eq_fintype_card]
    exact le_trans (Nat.card_le_card_of_injective ψ_of hψ_inj) haut.2
  -- Double counting: F_rec B.faces.length m = card (TTuple) = ∑ q, card (fiber q) ≤ card Q * K
  have hQ_bound : F_rec B.faces.length m / K ≤ Fintype.card Q := by
    have hsum : F_rec B.faces.length m ≤ Fintype.card Q * K := by
      rw [← card_TTuple B.faces.length m]
      calc Fintype.card (TTuple B.faces.length m)
          = ∑ q : Q, Fintype.card { τ : TTuple B.faces.length m // Quotient.mk setoid τ = q } := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr
              { toFun := fun τ => ⟨Quotient.mk setoid τ, ⟨τ, rfl⟩⟩
                invFun := fun ⟨_, ⟨τ, _⟩⟩ => τ
                left_inv := fun _ => rfl
                right_inv := fun ⟨q, ⟨τ, hq⟩⟩ => by subst hq; rfl }
        _ ≤ ∑ _q : Q, K := Finset.sum_le_sum (fun q _ => hfiber_le q)
        _ = Fintype.card Q * K := by simp
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hsum)
  let eQ : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  refine ⟨Fintype.card Q, fun i => (S_of (Quotient.out (eQ i))).G, hQ_bound, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(S_of _).threeConn, planeState_hasPlaneDrawing (S_of _), (S_of _).edgeCard⟩
  · intro i
    let τ := Quotient.out (eQ i)
    have hc4 := (hS_props τ).2.1
    refine ⟨?_, ?_⟩
    · rw [hc4, Set.ncard_image_of_injective _ (Fin.castLE_injective hle_vm),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · let emb : Fin v ≃ core4 (S_of τ).G :=
        { toFun := fun u => ⟨Fin.castLE hle_vm u, by rw [hc4]; exact ⟨u, Set.mem_univ u, rfl⟩⟩
          invFun := fun ⟨z, hz⟩ =>
            ⟨z.1, by rw [hc4] at hz; rcases hz with ⟨u, _, hu⟩; have : u.1 = z.1 := congrArg Fin.val hu; omega⟩
          left_inv := fun u => Fin.ext rfl
          right_inv := fun ⟨z, _⟩ => Subtype.ext (Fin.ext rfl) }
      exact ⟨{ toEquiv := emb, map_rel_iff' := fun {u w} => (hS_props τ).1 u w }, trivial⟩
  · intro i j hiso
    have hq : Quotient.mk setoid (Quotient.out (eQ i)) = Quotient.mk setoid (Quotient.out (eQ j)) :=
      Quotient.sound hiso
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact eQ.injective hq

/- ### Verified properties for the 5 `K_4`-free min-deg-4 bases `H6, H7, H8, H8b, H9` -/

private lemma H6_good : checkGoodBase H6Spec = true := by decide
private lemma H7_good : checkGoodBase H7Spec = true := by decide
private lemma H8_good : checkGoodBase H8Spec = true := by decide
private lemma H8b_good : checkGoodBase H8bSpec = true := by decide
private lemma H9_good : checkGoodBase H9Spec = true := by decide

private lemma H6_aut : Finite ((baseSpec_to_planeState H6Spec H6Spec_ok).G ≃g
    (baseSpec_to_planeState H6Spec H6Spec_ok).G) ∧
    Nat.card ((baseSpec_to_planeState H6Spec H6Spec_ok).G ≃g
    (baseSpec_to_planeState H6Spec H6Spec_ok).G) ≤ 48 :=
  card_aut_le_of_anchor3 H6Spec H6Spec_ok 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma H7_aut : Finite ((baseSpec_to_planeState H7Spec H7Spec_ok).G ≃g
    (baseSpec_to_planeState H7Spec H7Spec_ok).G) ∧
    Nat.card ((baseSpec_to_planeState H7Spec H7Spec_ok).G ≃g
    (baseSpec_to_planeState H7Spec H7Spec_ok).G) ≤ 20 :=
  card_aut_le_of_anchor3 H7Spec H7Spec_ok 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma H8_aut : Finite ((baseSpec_to_planeState H8Spec H8Spec_ok).G ≃g
    (baseSpec_to_planeState H8Spec H8Spec_ok).G) ∧
    Nat.card ((baseSpec_to_planeState H8Spec H8Spec_ok).G ≃g
    (baseSpec_to_planeState H8Spec H8Spec_ok).G) ≤ 8 :=
  card_aut_le_of_anchor2 H8Spec H8Spec_ok 0 5 (by decide) (by decide) (by decide)

private lemma H8b_aut : Finite ((baseSpec_to_planeState H8bSpec H8bSpec_ok).G ≃g
    (baseSpec_to_planeState H8bSpec H8bSpec_ok).G) ∧
    Nat.card ((baseSpec_to_planeState H8bSpec H8bSpec_ok).G ≃g
    (baseSpec_to_planeState H8bSpec H8bSpec_ok).G) ≤ 24 :=
  card_aut_le_of_anchor3 H8bSpec H8bSpec_ok 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma H9_aut : Finite ((baseSpec_to_planeState H9Spec H9Spec_ok).G ≃g
    (baseSpec_to_planeState H9Spec H9Spec_ok).G) ∧
    Nat.card ((baseSpec_to_planeState H9Spec H9Spec_ok).G ≃g
    (baseSpec_to_planeState H9Spec H9Spec_ok).G) ≤ 4 :=
  card_aut_le_of_anchor2 H9Spec H9Spec_ok 2 7 (by decide) (by decide) (by decide)

private lemma H8_not_iso_H8b :
    IsEmpty ((baseSpec_to_planeState H8Spec H8Spec_ok).G ≃g
      (baseSpec_to_planeState H8bSpec H8bSpec_ok).G) := by
  refine ⟨fun iso => ?_⟩
  classical
  have hc1 := graphCodeOps_eq_graphCodeG (initOps_matches BaseId.h8)
  have hc2 := graphCodeOps_eq_graphCodeG (initOps_matches BaseId.h8b)
  have heq : graphCodeOps (initOps BaseId.h8) = graphCodeOps (initOps BaseId.h8b) := by
    rw [hc1, hc2]; exact graphCodeG_iso iso
  have hne : graphCodeOps (initOps BaseId.h8) ≠ graphCodeOps (initOps BaseId.h8b) := by decide
  exact hne heq

/- ## Section 5: Elementary ternary-tree growth bounds, finite DP check, and `OMA.solution` -/

private lemma catalan_succ_le_four_mul (k : ℕ) : catalan (k + 1) ≤ 4 * catalan k := by
  have h1 : (k + 2) * catalan (k + 1) = (k + 1).centralBinom := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (k + 1))
  have h2 : (k + 1) * catalan k = k.centralBinom := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)
  have h3 := Nat.succ_mul_centralBinom_succ k
  have h4 : (k + 1) * ((k + 2) * catalan (k + 1)) ≤ (k + 1) * ((k + 2) * (4 * catalan k)) := by
    rw [h1, h3, ← h2]
    have hle : 2 * (2 * k + 1) ≤ (k + 2) * 4 := by omega
    calc 2 * (2 * k + 1) * ((k + 1) * catalan k)
        ≤ (k + 2) * 4 * ((k + 1) * catalan k) := Nat.mul_le_mul_right _ hle
      _ = (k + 1) * ((k + 2) * (4 * catalan k)) := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h4 (by omega)) (by omega)

private lemma T_rec_0 : T_rec 0 = 1 := by simp [T_rec]

private def T_table : List ℕ :=
  [1, 1, 3, 12, 55, 273, 1428, 7752, 43263, 246675, 1430715, 8414640, 50067108,
   300830572, 1822766520, 11124755664, 68328754959]

private def checkTTable : Bool :=
  decide (T_table.getD 0 0 = 1) &&
  (List.range 16).all fun m =>
    decide (T_table.getD (m + 1) 0 =
      ((List.range (m + 1)).map fun a =>
        ((List.range (m + 1 - a)).map fun b =>
          T_table.getD a 0 * T_table.getD b 0 * T_table.getD (m - a - b) 0).sum).sum)

private lemma T_table_spec : ∀ k : ℕ, k ≤ 16 → T_table.getD k 0 = T_rec k := by
  have hchk : checkTTable = true := by decide
  unfold checkTTable at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => rw [hchk.1, T_rec_0]
    | succ m =>
      have hm := hchk.2 m (by rw [List.mem_range]; omega)
      rw [decide_eq_true_eq] at hm
      rw [hm, T_rec_succ]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.mem_range] at ha
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [List.mem_range] at hb
      rw [ih a (by omega) (by omega), ih b (by omega) (by omega), ih (m - a - b) (by omega) (by omega)]

private def Cat_table : List ℕ :=
  [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786, 208012, 742900,
   2674440, 9694845, 35357670, 129644790, 477638700]

private def checkCatTable : Bool :=
  decide (Cat_table.getD 0 0 = 1) &&
  (List.range 18).all fun m =>
    decide (Cat_table.getD (m + 1) 0 =
      ((List.range (m + 1)).map fun i => Cat_table.getD i 0 * Cat_table.getD (m - i) 0).sum)

private lemma Cat_table_spec : ∀ k : ℕ, k ≤ 18 → Cat_table.getD k 0 = catalan k := by
  have hchk : checkCatTable = true := by decide
  unfold checkCatTable at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => rw [hchk.1, catalan_val_0]
    | succ m =>
      have hm := hchk.2 m (by rw [List.mem_range]; omega)
      rw [decide_eq_true_eq] at hm
      rw [hm, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b) m]
      rw [← List.sum_toFinset _ List.nodup_range]
      have hto : (List.range (m + 1)).toFinset = Finset.range (m + 1) := by ext x; simp
      rw [hto]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [ih i (by omega) (by omega), ih (m - i) (by omega) (by omega)]

private lemma T_rec_1 : T_rec 1 = 1 := by rw [← T_table_spec 1 (by omega)]; decide
private lemma T_rec_2 : T_rec 2 = 3 := by rw [← T_table_spec 2 (by omega)]; decide

private lemma list_sum_ge_elem {α : Type*} (L : List α) (f : α → ℕ) {x : α} (hx : x ∈ L) :
    f x ≤ (L.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hx)

private lemma list_sum_ge_subset {α : Type*} [DecidableEq α] (L : List α) (f : α → ℕ)
    (hnd : L.Nodup) (S : Finset α) (hsub : ∀ x ∈ S, x ∈ L) :
    ∑ x ∈ S, f x ≤ (L.map f).sum := by
  rw [← List.sum_toFinset _ hnd]
  exact Finset.sum_le_sum_of_subset (fun x hx => List.mem_toFinset.mpr (hsub x hx))

/-- Key 18-term lower bound on `T_rec (m + 3)` for `m ≥ 3`. -/
private lemma T_rec_step (m : ℕ) (hm : 3 ≤ m) :
    3 * T_rec (m + 2) + 6 * T_rec (m + 1) + 21 * T_rec m ≤ T_rec (m + 3) := by
  conv_rhs => rw [T_rec_succ]
  let row (a : ℕ) : ℕ :=
    ((List.range (m + 3 - a)).map fun b => T_rec a * T_rec b * T_rec (m + 2 - a - b)).sum
  change 3 * T_rec (m + 2) + 6 * T_rec (m + 1) + 21 * T_rec m ≤ ((List.range (m + 3)).map row).sum
  -- Sum over the 6 distinct values a ∈ {0, 1, 2, m, m+1, m+2} ⊆ range (m+3)
  let A : Finset ℕ := {0, 1, 2, m, m + 1, m + 2}
  have hA : ∑ a ∈ A, row a ≤ ((List.range (m + 3)).map row).sum :=
    list_sum_ge_subset (List.range (m + 3)) row (List.nodup_range) A (fun a ha => by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
      rw [List.mem_range]; omega)
  have hA_expand : ∑ a ∈ A, row a =
      row 0 + row 1 + row 2 + row m + row (m + 1) + row (m + 2) := by
    dsimp only [A]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
    omega
  -- Bound each of the 6 rows using distinct b's
  have hr0 : T_rec (m + 2) + T_rec (m + 1) + 3 * T_rec m + 3 * T_rec m + T_rec (m + 1) + T_rec (m + 2) ≤ row 0 := by
    let S : Finset ℕ := {0, 1, 2, m, m + 1, m + 2}
    have h1 : ∑ b ∈ S, T_rec 0 * T_rec b * T_rec (m + 2 - 0 - b) ≤ row 0 :=
      list_sum_ge_subset (List.range (m + 3 - 0))
        (fun b => T_rec 0 * T_rec b * T_rec (m + 2 - 0 - b)) List.nodup_range S (fun b hb => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb; rw [List.mem_range]; omega)
    dsimp only [S] at h1
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    have hsub1 : m + 2 - 0 - 0 = m + 2 := by omega
    have hsub2 : m + 2 - 0 - 1 = m + 1 := by omega
    have hsub3 : m + 2 - 0 - 2 = m := by omega
    have hsub4 : m + 2 - 0 - m = 2 := by omega
    have hsub5 : m + 2 - 0 - (m + 1) = 1 := by omega
    have hsub6 : m + 2 - 0 - (m + 2) = 0 := by omega
    rw [hsub1, hsub2, hsub3, hsub4, hsub5, hsub6, T_rec_0, T_rec_1, T_rec_2] at h1
    omega
  have hr1 : T_rec (m + 1) + T_rec m + T_rec m + T_rec (m + 1) ≤ row 1 := by
    let S : Finset ℕ := {0, 1, m, m + 1}
    have h1 : ∑ b ∈ S, T_rec 1 * T_rec b * T_rec (m + 2 - 1 - b) ≤ row 1 :=
      list_sum_ge_subset (List.range (m + 3 - 1))
        (fun b => T_rec 1 * T_rec b * T_rec (m + 2 - 1 - b)) List.nodup_range S (fun b hb => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb; rw [List.mem_range]; omega)
    dsimp only [S] at h1
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    have hsub1 : m + 2 - 1 - 0 = m + 1 := by omega
    have hsub2 : m + 2 - 1 - 1 = m := by omega
    have hsub3 : m + 2 - 1 - m = 1 := by omega
    have hsub4 : m + 2 - 1 - (m + 1) = 0 := by omega
    rw [hsub1, hsub2, hsub3, hsub4, T_rec_0, T_rec_1] at h1
    omega
  have hr2 : 3 * T_rec m + 3 * T_rec m ≤ row 2 := by
    let S : Finset ℕ := {0, m}
    have h1 : ∑ b ∈ S, T_rec 2 * T_rec b * T_rec (m + 2 - 2 - b) ≤ row 2 :=
      list_sum_ge_subset (List.range (m + 3 - 2))
        (fun b => T_rec 2 * T_rec b * T_rec (m + 2 - 2 - b)) List.nodup_range S (fun b hb => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb; rw [List.mem_range]; omega)
    dsimp only [S] at h1
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at h1
    have hsub1 : m + 2 - 2 - 0 = m := by omega
    have hsub2 : m + 2 - 2 - m = 0 := by omega
    rw [hsub1, hsub2, T_rec_0, T_rec_2] at h1
    omega
  have hrm : 3 * T_rec m + T_rec m + 3 * T_rec m ≤ row m := by
    let S : Finset ℕ := {0, 1, 2}
    have h1 := list_sum_ge_subset (List.range (m + 3 - m))
      (fun b => T_rec m * T_rec b * T_rec (m + 2 - m - b)) List.nodup_range S (fun b hb => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb; rw [List.mem_range]; omega)
    dsimp only [S] at h1
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    have hsub1 : m + 2 - m - 0 = 2 := by omega
    have hsub2 : m + 2 - m - 1 = 1 := by omega
    have hsub3 : m + 2 - m - 2 = 0 := by omega
    rw [hsub1, hsub2, hsub3, T_rec_0, T_rec_1, T_rec_2] at h1
    dsimp only [row]; omega
  have hrm1 : T_rec (m + 1) + T_rec (m + 1) ≤ row (m + 1) := by
    let S : Finset ℕ := {0, 1}
    have h1 := list_sum_ge_subset (List.range (m + 3 - (m + 1)))
      (fun b => T_rec (m + 1) * T_rec b * T_rec (m + 2 - (m + 1) - b)) List.nodup_range S (fun b hb => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb; rw [List.mem_range]; omega)
    dsimp only [S] at h1
    rw [Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    have hsub1 : m + 2 - (m + 1) - 0 = 1 := by omega
    have hsub2 : m + 2 - (m + 1) - 1 = 0 := by omega
    rw [hsub1, hsub2, T_rec_0, T_rec_1] at h1
    dsimp only [row]; omega
  have hrm2 : T_rec (m + 2) ≤ row (m + 2) := by
    have h1 := list_sum_ge_elem (List.range (m + 3 - (m + 2)))
      (fun b => T_rec (m + 2) * T_rec b * T_rec (m + 2 - (m + 2) - b)) (x := 0) (by rw [List.mem_range]; omega)
    have hsub1 : m + 2 - (m + 2) - 0 = 0 := by omega
    rw [hsub1, T_rec_0] at h1
    dsimp only [row]; omega
  omega

private lemma F_rec_zero (f : ℕ) : F_rec f 0 = 1 := by
  induction f with
  | zero => rfl
  | succ f ih => simp [F_rec, T_rec_0, ih]

private lemma T_rec_le_F_rec (f m : ℕ) : T_rec m ≤ F_rec (f + 1) m := by
  rw [F_rec]
  have h := list_sum_ge_elem (List.range (m + 1)) (fun k => T_rec k * F_rec f (m - k))
    (x := m) (by rw [List.mem_range]; omega)
  rw [Nat.sub_self, F_rec_zero, Nat.mul_one] at h
  exact h

private lemma mul_T_rec_le_F_rec (f m : ℕ) (hm : 1 ≤ m) : f * T_rec m ≤ F_rec f m := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [F_rec]
    let S : Finset ℕ := {0, m}
    have h := list_sum_ge_subset (List.range (m + 1))
      (fun k => T_rec k * F_rec f (m - k)) List.nodup_range S (fun k hk => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk; rw [List.mem_range]; omega)
    dsimp only [S] at h
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton,
        Nat.sub_zero, Nat.sub_self, T_rec_0, F_rec_zero, Nat.one_mul, Nat.mul_one] at h
    have hmul : (f + 1) * T_rec m = f * T_rec m + T_rec m := by ring
    omega

private lemma large_48_catalan_le_T_rec : ∀ m : ℕ, 14 ≤ m → 48 * catalan (m + 2) ≤ T_rec m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h14 : m = 14
    · subst h14
      have h : 48 * Cat_table.getD 16 0 ≤ T_table.getD 14 0 := by decide
      rw [Cat_table_spec 16 (by omega), T_table_spec 14 (by omega)] at h
      have h142 : 14 + 2 = 16 := rfl
      rw [h142]; exact h
    · by_cases h15 : m = 15
      · subst h15
        have h : 48 * Cat_table.getD 17 0 ≤ T_table.getD 15 0 := by decide
        rw [Cat_table_spec 17 (by omega), T_table_spec 15 (by omega)] at h
        have h152 : 15 + 2 = 17 := rfl
        rw [h152]; exact h
      · by_cases h16 : m = 16
        · subst h16
          have h : 48 * Cat_table.getD 18 0 ≤ T_table.getD 16 0 := by decide
          rw [Cat_table_spec 18 (by omega), T_table_spec 16 (by omega)] at h
          have h162 : 16 + 2 = 18 := rfl
          rw [h162]; exact h
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
          have ih1 := ih (k + 1) (by omega) (by omega)
          have ih2 := ih (k + 2) (by omega) (by omega)
          have hstep := T_rec_step k (by omega)
          have hc2 := catalan_succ_le_four_mul (k + 3)
          have hc3 := catalan_succ_le_four_mul (k + 4)
          have h3 : k + 1 + 2 = k + 3 := by omega
          have h4a : k + 2 + 2 = k + 4 := by omega
          have h4b : k + 3 + 1 = k + 4 := by omega
          have h5a : k + 4 + 1 = k + 5 := by omega
          have h5b : k + 3 + 2 = k + 5 := by omega
          rw [h3] at ih1
          rw [h4a] at ih2
          rw [h4b] at hc2
          rw [h5a] at hc3
          rw [h5b]
          omega

/- ### Verified literal table for `F_rec f m` (`0 ≤ f ≤ 13`, `0 ≤ m ≤ 9`) -/

private def F_table : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 3, 12, 55, 273, 1428, 7752, 43263, 246675],
   [1, 2, 7, 30, 143, 728, 3876, 21318, 120175, 690690],
   [1, 3, 12, 55, 273, 1428, 7752, 43263, 246675, 1430715],
   [1, 4, 18, 88, 455, 2448, 13566, 76912, 444015, 2601300],
   [1, 5, 25, 130, 700, 3876, 21945, 126500, 740025, 4382625],
   [1, 6, 33, 182, 1020, 5814, 33649, 197340, 1170585, 7012200],
   [1, 7, 42, 245, 1428, 8379, 49588, 296010, 1781325, 10798788],
   [1, 8, 52, 320, 1938, 11704, 70840, 430560, 2629575, 16138848],
   [1, 9, 63, 408, 2565, 15939, 98670, 610740, 3786588, 23535820],
   [1, 10, 75, 510, 3325, 21252, 134550, 848250, 5340060, 33622600],
   [1, 11, 88, 627, 4235, 27830, 180180, 1157013, 7396972, 47187580],
   [1, 12, 102, 760, 5313, 35880, 237510, 1553472, 10086780, 65204656],
   [1, 13, 117, 910, 6578, 45630, 308763, 2056912, 13564980, 88867636]]

private def checkFTable : Bool :=
  (List.range 10).all (fun m =>
    decide ((F_table.getD 0 []).getD m 0 = if m = 0 then 1 else 0)) &&
  (List.range 13).all (fun f =>
    (List.range 10).all (fun m =>
      decide ((F_table.getD (f + 1) []).getD m 0 =
        ((List.range (m + 1)).map fun k =>
          T_table.getD k 0 * (F_table.getD f []).getD (m - k) 0).sum)))

private lemma F_table_spec : ∀ f : ℕ, f ≤ 13 → ∀ m : ℕ, m ≤ 9 →
    (F_table.getD f []).getD m 0 = F_rec f m := by
  have hchk : checkFTable = true := by decide
  unfold checkFTable at hchk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hchk
  intro f
  induction f with
  | zero =>
    intro _ m hm
    have h0 := hchk.1 m (by rw [List.mem_range]; omega)
    rw [decide_eq_true_eq] at h0
    exact h0
  | succ f ih =>
    intro hf m hm
    have hf' := List.all_eq_true.mp (hchk.2 f (by rw [List.mem_range]; omega)) m
      (by rw [List.mem_range]; omega)
    rw [decide_eq_true_eq] at hf'
    rw [hf', F_rec]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [T_table_spec k (by omega), ih (by omega) (m - k) (by omega)]

private def checkMid79 : Bool :=
  [7, 8, 9].all fun m =>
    decide (48 * Cat_table.getD (m + 2) 0 ≤ (F_table.getD 7 []).getD m 0)

private def checkMid1013 : Bool :=
  [10, 11, 12, 13].all fun m =>
    decide (48 * Cat_table.getD (m + 2) 0 ≤ 7 * T_table.getD m 0)

private lemma all_48_catalan_le_F_rec_7 (m : ℕ) (hm : 7 ≤ m) :
    48 * catalan (m + 2) ≤ F_rec 7 m := by
  by_cases h14 : 14 ≤ m
  · exact le_trans (large_48_catalan_le_T_rec m h14) (T_rec_le_F_rec 6 m)
  · by_cases h10 : 10 ≤ m
    · have hok : checkMid1013 = true := by decide
      unfold checkMid1013 at hok
      have hmem : m ∈ ([10, 11, 12, 13] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hi := List.all_eq_true.mp hok m hmem
      rw [decide_eq_true_eq, Cat_table_spec (m + 2) (by omega), T_table_spec m (by omega)] at hi
      exact le_trans hi (mul_T_rec_le_F_rec 7 m (by omega))
    · have hok : checkMid79 = true := by decide
      unfold checkMid79 at hok
      have hmem : m ∈ ([7, 8, 9] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hi := List.all_eq_true.mp hok m hmem
      rw [decide_eq_true_eq, Cat_table_spec (m + 2) (by omega), F_table_spec 7 (by omega) m (by omega)] at hi
      exact hi

private def checkN11 : Bool :=
  decide (Cat_table.getD 7 0 ≤
    (F_table.getD 7 []).getD 5 0 / 48 +
    (F_table.getD 9 []).getD 4 0 / 20 +
    (F_table.getD 11 []).getD 3 0 / 8 +
    (F_table.getD 11 []).getD 3 0 / 24 +
    (F_table.getD 13 []).getD 2 0 / 4)

private def checkN12 : Bool :=
  decide (Cat_table.getD 8 0 ≤
    (F_table.getD 7 []).getD 6 0 / 48 +
    (F_table.getD 9 []).getD 5 0 / 20 +
    (F_table.getD 11 []).getD 4 0 / 8)

private lemma bound_n11 :
    catalan 7 ≤ F_rec 7 5 / 48 + F_rec 9 4 / 20 + F_rec 11 3 / 8 +
      F_rec 11 3 / 24 + F_rec 13 2 / 4 := by
  have hok : checkN11 = true := by decide
  unfold checkN11 at hok
  rw [decide_eq_true_eq, Cat_table_spec 7 (by omega),
      F_table_spec 7 (by omega) 5 (by omega), F_table_spec 9 (by omega) 4 (by omega),
      F_table_spec 11 (by omega) 3 (by omega), F_table_spec 13 (by omega) 2 (by omega)] at hok
  exact hok

private lemma bound_n12 :
    catalan 8 ≤ F_rec 7 6 / 48 + F_rec 9 5 / 20 + F_rec 11 4 / 8 := by
  have hok : checkN12 = true := by decide
  unfold checkN12 at hok
  rw [decide_eq_true_eq, Cat_table_spec 8 (by omega),
      F_table_spec 7 (by omega) 6 (by omega), F_table_spec 9 (by omega) 5 (by omega),
      F_table_spec 11 (by omega) 4 (by omega)] at hok
  exact hok

/- ### Assemble `HasGraphInjection` for `n = 11`, `n = 12`, and `n ≥ 13` -/

private lemma hasGraphInjection_of_family {n : ℕ} {I : Type*} [Fintype I]
    (G_of : I → SimpleGraph (Fin n))
    (hcard : catalan (n - 4) ≤ Fintype.card I)
    (hprops : ∀ i, ThreeConnected (G_of i) ∧ HasPlaneDrawing (G_of i) ∧
      (G_of i).edgeSet.ncard = 3 * n - 6)
    (hinj : ∀ i j, Nonempty (G_of i ≃g G_of j) → i = j) :
    HasGraphInjection {p : DyckWord // p.semilength = n - 4} n (fun e => e = 3 * n - 6) := by
  have hle : Fintype.card {p : DyckWord // p.semilength = n - 4} ≤ Fintype.card I := by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan]; exact hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨fun p => G_of (emb p), fun p => hprops (emb p), fun p q h => emb.injective (hinj _ _ h)⟩

private lemma core4_ncard_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂) :
    (core4 G₁).ncard = (core4 G₂).ncard := by
  rw [← core4_iso_image e, Set.ncard_image_of_injective _ e.injective]

private def core4_induce_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂) :
    G₁.induce (core4 G₁) ≃g G₂.induce (core4 G₂) :=
  { toEquiv :=
      { toFun := fun ⟨x, hx⟩ => ⟨e x, (core4_iso e x).mp hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, (core4_iso e (e.symm y)).mpr (by simpa using hy)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
    map_rel_iff' := fun {x y} => e.map_rel_iff }

private lemma large_case_13_plus (n : ℕ) (hn : 13 ≤ n) :
    HasGraphInjection {p : DyckWord // p.semilength = n - 4} n (fun e => e = 3 * n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + m := ⟨n - 6, by omega⟩
  have hm : 7 ≤ m := by omega
  obtain ⟨q, G_of, hq, hprops, _, hinj⟩ :=
    baseFamily_classes H6Spec H6Spec_ok H6_good (by norm_num) H6_aut m
  have hf6 : H6Spec.faces.length = 7 := rfl
  rw [hf6] at hq
  have hcat : catalan (6 + m - 4) ≤ q := by
    have h1 : 6 + m - 4 = m + 2 := by omega
    rw [h1]
    have h2 : 48 * catalan (m + 2) ≤ F_rec 7 m := all_48_catalan_le_F_rec_7 m hm
    have h3 : catalan (m + 2) ≤ F_rec 7 m / 48 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
    exact le_trans h3 hq
  exact hasGraphInjection_of_family G_of (by simpa using hcat) hprops hinj

private lemma large_case_12 :
    HasGraphInjection {p : DyckWord // p.semilength = 12 - 4} 12 (fun e => e = 3 * 12 - 6) := by
  obtain ⟨q6, G6, hq6, hp6, hc6, hi6⟩ :=
    baseFamily_classes H6Spec H6Spec_ok H6_good (by norm_num) H6_aut 6
  obtain ⟨q7, G7, hq7, hp7, hc7, hi7⟩ :=
    baseFamily_classes H7Spec H7Spec_ok H7_good (by norm_num) H7_aut 5
  obtain ⟨q8, G8, hq8, hp8, hc8, hi8⟩ :=
    baseFamily_classes H8Spec H8Spec_ok H8_good (by norm_num) H8_aut 4
  let I := Fin q6 ⊕ Fin q7 ⊕ Fin q8
  let G_of : I → SimpleGraph (Fin 12)
    | Sum.inl i => G6 i
    | Sum.inr (Sum.inl i) => G7 i
    | Sum.inr (Sum.inr i) => G8 i
  refine hasGraphInjection_of_family G_of ?_ ?_ ?_
  · simp only [I, Fintype.card_sum, Fintype.card_fin]
    have hsub : 12 - 4 = 8 := rfl
    have hf6 : H6Spec.faces.length = 7 := rfl
    have hf7 : H7Spec.faces.length = 9 := rfl
    have hf8 : H8Spec.faces.length = 11 := rfl
    rw [hsub]
    rw [hf6] at hq6
    rw [hf7] at hq7
    rw [hf8] at hq8
    have := bound_n12; omega
  · rintro (i | i | i)
    · exact hp6 i
    · exact hp7 i
    · exact hp8 i
  · rintro (i | i | i) (j | j | j) ⟨iso⟩
    · exact congrArg Sum.inl (hi6 i j ⟨iso⟩)
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc7 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc8 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc6 j).1] at h; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (hi7 i j ⟨iso⟩)
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc8 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8 i).1, (hc6 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8 i).1, (hc7 j).1] at h; omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (hi8 i j ⟨iso⟩)

private lemma large_case_11 :
    HasGraphInjection {p : DyckWord // p.semilength = 11 - 4} 11 (fun e => e = 3 * 11 - 6) := by
  obtain ⟨q6, G6, hq6, hp6, hc6, hi6⟩ :=
    baseFamily_classes H6Spec H6Spec_ok H6_good (by norm_num) H6_aut 5
  obtain ⟨q7, G7, hq7, hp7, hc7, hi7⟩ :=
    baseFamily_classes H7Spec H7Spec_ok H7_good (by norm_num) H7_aut 4
  obtain ⟨q8, G8, hq8, hp8, hc8, hi8⟩ :=
    baseFamily_classes H8Spec H8Spec_ok H8_good (by norm_num) H8_aut 3
  obtain ⟨q8b, G8b, hq8b, hp8b, hc8b, hi8b⟩ :=
    baseFamily_classes H8bSpec H8bSpec_ok H8b_good (by norm_num) H8b_aut 3
  obtain ⟨q9, G9, hq9, hp9, hc9, hi9⟩ :=
    baseFamily_classes H9Spec H9Spec_ok H9_good (by norm_num) H9_aut 2
  let I := Fin q6 ⊕ Fin q7 ⊕ Fin q8 ⊕ Fin q8b ⊕ Fin q9
  let G_of : I → SimpleGraph (Fin 11)
    | Sum.inl i => G6 i
    | Sum.inr (Sum.inl i) => G7 i
    | Sum.inr (Sum.inr (Sum.inl i)) => G8 i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => G8b i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => G9 i
  refine hasGraphInjection_of_family G_of ?_ ?_ ?_
  · simp only [I, Fintype.card_sum, Fintype.card_fin]
    have hsub : 11 - 4 = 7 := rfl
    have hf6 : H6Spec.faces.length = 7 := rfl
    have hf7 : H7Spec.faces.length = 9 := rfl
    have hf8 : H8Spec.faces.length = 11 := rfl
    have hf8b : H8bSpec.faces.length = 11 := rfl
    have hf9 : H9Spec.faces.length = 13 := rfl
    rw [hsub]
    rw [hf6] at hq6
    rw [hf7] at hq7
    rw [hf8] at hq8
    rw [hf8b] at hq8b
    rw [hf9] at hq9
    have := bound_n11; omega
  · rintro (i | i | i | i | i)
    · exact hp6 i
    · exact hp7 i
    · exact hp8 i
    · exact hp8b i
    · exact hp9 i
  · rintro (i | i | i | i | i) (j | j | j | j | j) ⟨iso⟩
    · exact congrArg Sum.inl (hi6 i j ⟨iso⟩)
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc7 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc8 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc8b j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc6 i).1, (hc9 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc6 j).1] at h; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (hi7 i j ⟨iso⟩)
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc8 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc8b j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc7 i).1, (hc9 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8 i).1, (hc6 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8 i).1, (hc7 j).1] at h; omega
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (hi8 i j ⟨iso⟩)
    · obtain ⟨φ1, _⟩ := (hc8 i).2
      obtain ⟨φ2, _⟩ := (hc8b j).2
      exact (H8_not_iso_H8b.false (φ1.trans ((core4_induce_iso iso).trans φ2.symm))).elim
    · have h := core4_ncard_iso iso; rw [(hc8 i).1, (hc9 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8b i).1, (hc6 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc8b i).1, (hc7 j).1] at h; omega
    · obtain ⟨φ1, _⟩ := (hc8b i).2
      obtain ⟨φ2, _⟩ := (hc8 j).2
      exact (H8_not_iso_H8b.false (φ2.trans ((core4_induce_iso iso.symm).trans φ1.symm))).elim
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (hi8b i j ⟨iso⟩)
    · have h := core4_ncard_iso iso; rw [(hc8b i).1, (hc9 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc9 i).1, (hc6 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc9 i).1, (hc7 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc9 i).1, (hc8 j).1] at h; omega
    · have h := core4_ncard_iso iso; rw [(hc9 i).1, (hc8b j).1] at h; omega
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (hi9 i j ⟨iso⟩)

end OMA.P_mo_458525_R1_H3

theorem OMA.solution : OMA.R_mo_458525_R1.H3 := by
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact OMA.P_mo_458525_R1_H3.small_case_4
  | 5 => exact OMA.P_mo_458525_R1_H3.small_case_5
  | 6 => exact OMA.P_mo_458525_R1_H3.small_case_6
  | 7 => exact OMA.P_mo_458525_R1_H3.small_case_7
  | 8 => exact OMA.P_mo_458525_R1_H3.small_case_8
  | 9 => exact OMA.P_mo_458525_R1_H3.small_case_9
  | 10 => exact OMA.P_mo_458525_R1_H3.small_case_10
  | 11 => exact OMA.P_mo_458525_R1_H3.large_case_11
  | 12 => exact OMA.P_mo_458525_R1_H3.large_case_12
  | m + 13 => exact OMA.P_mo_458525_R1_H3.large_case_13_plus (m + 13) (by omega)
