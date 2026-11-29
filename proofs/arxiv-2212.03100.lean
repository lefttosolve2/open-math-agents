import OMAStatements.S_arxiv_2212_03100
import Mathlib

/-!
Disproof of Conjecture 1.3 of arXiv 2212.03100.

Counterexample: G is two disjoint copies of the Wagner graph V8 (the 8-cycle with its four
antipodal chords), so 2n = 16 and n - 1 = 7. In each copy the rim edges are coloured alternately
M1, M3 and the chords form M2. Take (a1, a2, a3) = (3, 1, 3). No component is a K4.

Why no matching works: a matching with 3 + 1 + 3 = 7 edges uses exactly one chord, in one copy.
In that copy, deleting the two ends of the chord leaves two rim paths on 3 vertices each, so the
copy holds at most 1 + 2 = 3 matching edges. The other copy then needs 4 rim edges, a perfect
matching of the 8-cycle, which is all of M1 or all of M3 there, giving 4 > 3 edges of one colour.

Lean: vertices are `Fin 16` (copy `v / 8`, rim position `v % 8`), `col u v` is the colour of the
pair (0 for a non-edge). The per-copy fact is checked by `decide` over the 2^12 edge subsets of
one copy; the rest transfers counts from `Sym2` edge sets to these indices.
-/

namespace OMA.X2212

open SimpleGraph

/-- Colour of the pair `(u, v)`: 0 for a non-edge, 1 or 3 for rim edges, 2 for chords. -/
def col (u v : Fin 16) : Fin 4 :=
  if u.val / 8 = v.val / 8 then
    if v.val % 8 = (u.val % 8 + 1) % 8 then (if u.val % 2 = 0 then 1 else 3)
    else if u.val % 8 = (v.val % 8 + 1) % 8 then (if v.val % 2 = 0 then 1 else 3)
    else if v.val % 8 = (u.val % 8 + 4) % 8 then 2 else 0
  else 0

theorem col_symm : ∀ u v, col u v = col v u := by decide

theorem col_irrefl : ∀ u, col u u = 0 := by decide

def G : SimpleGraph (Fin 16) where
  Adj u v := col u v ≠ 0
  symm := ⟨fun u v h => by rwa [col_symm]⟩
  loopless := ⟨fun u h => h (col_irrefl u)⟩

/-- The colour class `i` as a subgraph of `G`. -/
def Mc (i : Fin 4) : G.Subgraph where
  verts := Set.univ
  Adj u v := col u v = i ∧ col u v ≠ 0
  adj_sub h := h.2
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun u v h => by rwa [col_symm]⟩

/-- Vertex at rim position `p` (mod 8) of copy `c`. -/
def vtx (c : Fin 2) (p : ℕ) : Fin 16 := ⟨8 * c.val + p % 8, by have := c.isLt; omega⟩

/-- The twelve edges of copy `c`: rim edges `p < 8`, chords `8 ≤ p`. -/
def Ec (c : Fin 2) (p : Fin 12) : Sym2 (Fin 16) :=
  if p.val < 8 then s(vtx c p.val, vtx c (p.val + 1)) else s(vtx c (p.val - 8), vtx c (p.val - 4))

def pcol (p : Fin 12) : Fin 4 := if p.val < 8 then (if p.val % 2 = 0 then 1 else 3) else 2

/-- Rim positions of the ends of edge `p` of a copy. -/
def ends (p : Fin 12) : ℕ × ℕ := if p.val < 8 then (p.val, (p.val + 1) % 8) else (p.val - 8, p.val - 4)

/-- Two distinct edges of one copy sharing a vertex. -/
def conf (p q : Fin 12) : Bool :=
  (p.val != q.val) && ((ends p).1 == (ends q).1 || (ends p).1 == (ends q).2 ||
    (ends p).2 == (ends q).1 || (ends p).2 == (ends q).2)

theorem D1 : ∀ u v : Fin 16, col u v ≠ 0 → ∃ c p, Ec c p = s(u, v) ∧ pcol p = col u v := by
  decide

theorem D2 : ∀ c p (u v : Fin 16), Ec c p = s(u, v) → col u v = pcol p := by decide

theorem D3 : ∀ c p c' p', Ec c p = Ec c' p' → c = c' ∧ p = p' := by decide

theorem D4 : ∀ c p q, conf p q = true → p ≠ q ∧ ∃ v : Fin 16, v ∈ Ec c p ∧ v ∈ Ec c q := by
  decide

def okc (s : Fin 12 → Bool) : Prop := ∀ p q, conf p q = true → ¬ (s p = true ∧ s q = true)

def cnt (i : Fin 4) (s : Fin 12 → Bool) : ℕ :=
  (Finset.univ.filter (fun p => pcol p = i ∧ s p = true)).card

def Qn (x1 x2 x3 : ℕ) : Prop :=
  x1 + x2 + x3 ≤ 4 ∧ (x2 = 1 → x1 + x3 ≤ 2) ∧ (x2 = 0 → x1 + x3 = 4 → x1 = 4 ∨ x3 = 4)

instance (x1 x2 x3 : ℕ) : Decidable (Qn x1 x2 x3) := by unfold Qn; infer_instance

def Q (s : Fin 12 → Bool) : Prop := Qn (cnt 1 s) (cnt 2 s) (cnt 3 s)

def ind (b : Bool) : ℕ := if b then 1 else 0

theorem cnt1 (s : Fin 12 → Bool) : cnt 1 s = ind (s 0) + ind (s 2) + ind (s 4) + ind (s 6) := by
  rw [cnt, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [pcol, ind]
  omega

theorem cnt2 (s : Fin 12 → Bool) : cnt 2 s = ind (s 8) + ind (s 9) + ind (s 10) + ind (s 11) := by
  rw [cnt, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [pcol, ind]
  omega

theorem cnt3 (s : Fin 12 → Bool) : cnt 3 s = ind (s 1) + ind (s 3) + ind (s 5) + ind (s 7) := by
  rw [cnt, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [pcol, ind]
  omega

/-- No two edges of one copy that share a vertex are both chosen. -/
def okb (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : Bool :=
  !(b0 && b1) &&
    !(b1 && b2) &&
    !(b2 && b3) &&
    !(b3 && b4) &&
    !(b4 && b5) &&
    !(b5 && b6) &&
    !(b6 && b7) &&
    !(b7 && b0) &&
    !(b8 && b0) &&
    !(b8 && b7) &&
    !(b8 && b4) &&
    !(b8 && b3) &&
    !(b9 && b1) &&
    !(b9 && b0) &&
    !(b9 && b5) &&
    !(b9 && b4) &&
    !(b10 && b2) &&
    !(b10 && b1) &&
    !(b10 && b6) &&
    !(b10 && b5) &&
    !(b11 && b3) &&
    !(b11 && b2) &&
    !(b11 && b7) &&
    !(b11 && b6)

/-- The per-copy fact, over all 2^12 edge subsets of one Wagner graph. -/
theorem Lc' : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    okb b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 = true →
    decide (Qn (ind b0 + ind b2 + ind b4 + ind b6) (ind b8 + ind b9 + ind b10 + ind b11)
      (ind b1 + ind b3 + ind b5 + ind b7)) = true := by
  unfold okb Qn ind
  decide +kernel

theorem nb {x y : Bool} (h : ¬ (x = true ∧ y = true)) : (!(x && y)) = true := by
  cases x <;> cases y <;> simp_all

theorem Lc (s : Fin 12 → Bool) (h : okc s) : Q s := by
  unfold Q
  rw [cnt1, cnt2, cnt3]
  refine of_decide_eq_true (Lc' (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
    (s 11) ?_)
  simp only [okb, Bool.and_eq_true]
  repeat' constructor
  all_goals exact nb (h _ _ rfl)

theorem match_eq {M : G.Subgraph} (hM : M.IsMatching) {e f : Sym2 (Fin 16)} {v : Fin 16}
    (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  have h1 : M.Adj v (Sym2.Mem.other hve) := by
    rw [← Subgraph.mem_edgeSet, Sym2.other_spec hve]; exact he
  have h2 : M.Adj v (Sym2.Mem.other hvf) := by
    rw [← Subgraph.mem_edgeSet, Sym2.other_spec hvf]; exact hf
  obtain ⟨w, _, hw⟩ := hM (M.edge_vert h1)
  have := (hw _ h1).trans (hw _ h2).symm
  rw [← Sym2.other_spec hve, ← Sym2.other_spec hvf, this]

theorem count_eq (M : G.Subgraph) (i : Fin 4) (hi : i ≠ 0) [DecidablePred (· ∈ M.edgeSet)] :
    (M.edgeSet ∩ (Mc i).edgeSet).ncard =
      cnt i (fun p => decide (Ec 0 p ∈ M.edgeSet)) + cnt i (fun p => decide (Ec 1 p ∈ M.edgeSet)) := by
  have hset : M.edgeSet ∩ (Mc i).edgeSet =
      (fun x : Fin 2 × Fin 12 => Ec x.1 x.2) '' {x | pcol x.2 = i ∧ Ec x.1 x.2 ∈ M.edgeSet} := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      constructor
      · rintro ⟨hm, hc⟩
        rw [Subgraph.mem_edgeSet] at hc
        obtain ⟨c, p, hp, hpc⟩ := D1 u v hc.2
        exact ⟨(c, p), ⟨hpc.trans hc.1, hp ▸ hm⟩, hp⟩
      · rintro ⟨⟨c, p⟩, ⟨hp, hm⟩, he⟩
        refine ⟨he ▸ hm, ?_⟩
        rw [Subgraph.mem_edgeSet]
        have := D2 c p u v he
        exact ⟨this.trans hp, by rw [this, hp]; exact hi⟩
  have hinj : Function.Injective (fun x : Fin 2 × Fin 12 => Ec x.1 x.2) := by
    rintro ⟨c, p⟩ ⟨c', p'⟩ h
    obtain ⟨h1, h2⟩ := D3 c p c' p' h
    rw [h1, h2]
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [cnt, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, decide_eq_true_eq]

theorem no_match (M : G.Subgraph) (hM : M.IsMatching)
    (h1 : (M.edgeSet ∩ (Mc 1).edgeSet).ncard = 3) (h2 : (M.edgeSet ∩ (Mc 2).edgeSet).ncard = 1)
    (h3 : (M.edgeSet ∩ (Mc 3).edgeSet).ncard = 3) : False := by
  classical
  have ok : ∀ c, okc (fun p => decide (Ec c p ∈ M.edgeSet)) := by
    intro c p q hpq hb
    obtain ⟨hne, v, hv1, hv2⟩ := D4 c p q hpq
    have := match_eq hM (of_decide_eq_true hb.1) (of_decide_eq_true hb.2) hv1 hv2
    exact hne (D3 c p c q this).2
  rw [count_eq M 1 (by decide)] at h1
  rw [count_eq M 2 (by decide)] at h2
  rw [count_eq M 3 (by decide)] at h3
  obtain ⟨a1, a2, a3⟩ := Lc _ (ok 0)
  obtain ⟨b1, b2, b3⟩ := Lc _ (ok 1)
  generalize cnt 1 (fun p => decide (Ec 0 p ∈ M.edgeSet)) = x1 at *
  generalize cnt 2 (fun p => decide (Ec 0 p ∈ M.edgeSet)) = x2 at *
  generalize cnt 3 (fun p => decide (Ec 0 p ∈ M.edgeSet)) = x3 at *
  generalize cnt 1 (fun p => decide (Ec 1 p ∈ M.edgeSet)) = y1 at *
  generalize cnt 2 (fun p => decide (Ec 1 p ∈ M.edgeSet)) = y2 at *
  generalize cnt 3 (fun p => decide (Ec 1 p ∈ M.edgeSet)) = y3 at *
  rcases Nat.lt_or_ge x2 1 with hx | hx
  · have hy : y2 = 1 := by omega
    have := b2 hy
    rcases a3 (by omega) (by omega) with h | h <;> omega
  · have hx' : x2 = 1 := by omega
    have := a2 hx'
    rcases b3 (by omega) (by omega) with h | h <;> omega

theorem pm (i : Fin 4) (hi : i ≠ 0) : (Mc i).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  show ∃ w, (col v w = i ∧ col v w ≠ 0) ∧ ∀ y, (col v y = i ∧ col v y ≠ 0) → y = w
  revert v hi i
  decide

theorem dj (i j : Fin 4) (hij : i ≠ j) : Disjoint (Mc i).edgeSet (Mc j).edgeSet := by
  rw [Set.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

theorem hunion : G.edgeSet = (Mc 1).edgeSet ∪ (Mc 2).edgeSet ∪ (Mc 3).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [Set.mem_union, SimpleGraph.mem_edgeSet, Subgraph.mem_edgeSet]
    show col u v ≠ 0 ↔ ((col u v = 1 ∧ col u v ≠ 0) ∨ (col u v = 2 ∧ col u v ≠ 0)) ∨
      (col u v = 3 ∧ col u v ≠ 0)
    generalize col u v = x
    revert x
    decide

theorem comp : ∃ c : G.ConnectedComponent,
    ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 4))) := by
  refine ⟨G.connectedComponentMk 0, fun ⟨φ⟩ => ?_⟩
  have a21 : G.Adj 2 1 := by show col 2 1 ≠ 0; decide
  have a10 : G.Adj 1 0 := by show col 1 0 ≠ 0; decide
  have h2 : (2 : Fin 16) ∈ (G.connectedComponentMk 0).supp :=
    ConnectedComponent.eq.2 (a21.reachable.trans a10.reachable)
  let x : (G.connectedComponentMk 0).supp := ⟨0, rfl⟩
  let y : (G.connectedComponentMk 0).supp := ⟨2, h2⟩
  have hxy : x ≠ y := fun h => by simp [x, y, Subtype.ext_iff] at h
  have htop : (⊤ : SimpleGraph (Fin 4)).Adj (φ x) (φ y) := by
    rw [SimpleGraph.top_adj]; exact φ.injective.ne hxy
  have hadj := φ.map_rel_iff.1 htop
  have : G.Adj 0 2 := by simpa [x, y] using hadj
  exact this (by decide)

end OMA.X2212

open OMA.X2212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_03100.main) := by
  intro h
  obtain ⟨M, hM, h1, h2, h3⟩ := h (Fin 16) 8 G (Mc 1) (Mc 2) (Mc 3) 3 1 3 (by simp)
    (pm 1 (by decide)) (pm 2 (by decide)) (pm 3 (by decide))
    (dj 1 2 (by decide)) (dj 1 3 (by decide)) (dj 2 3 (by decide)) hunion rfl comp
  exact no_match M hM h1 h2 h3
