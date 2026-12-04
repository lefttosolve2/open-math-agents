import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1

/-!
Disproof of step `opg-intersecting-two-perfect-matchings.R1.H2` via the 30-vertex
triangle-expanded Petersen graph `G` and the perfect matching `M₁` consisting of the
15 inter-triangle (Petersen) edges.

Every perfect matching `M₂` of `G` uses an odd number (1 or 3) of external edges at each
of the 10 vertex-triangles:
* If `M₂` uses all 3 external edges at some triangle `t`, that single triangle's boundary
  is an odd edge-cut of size 3 contained in `M₁ ∩ M₂`.
* Otherwise `M₂` uses 1 external edge at each triangle, projecting to one of the 6 perfect
  matchings of the Petersen graph. Deleting any perfect matching from the Petersen graph
  leaves two disjoint 5-cycles; lifting the 5 triangles of one 5-cycle gives an odd
  edge-cut of size 5 contained in `M₁ ∩ M₂`.
-/

namespace OpgH2Disproof

open SimpleGraph OMA.S_opg_intersecting_two_perfect_matchings

def mateVal (u : ℕ) : ℕ :=
  let t := u / 3
  let p := u % 3
  if t < 5 then
    if p = 0 then 3 * ((t + 1) % 5) + 1
    else if p = 1 then 3 * ((t + 4) % 5)
    else 3 * (5 + t) + 2
  else
    let i := t - 5
    if p = 0 then 3 * (5 + (i + 2) % 5) + 1
    else if p = 1 then 3 * (5 + (i + 3) % 5)
    else 3 * i + 2

lemma mateVal_lt : ∀ u : Fin 30, mateVal u.val < 30 := by decide

def mate (u : Fin 30) : Fin 30 := ⟨mateVal u.val, mateVal_lt u⟩

def adjBool (u v : Fin 30) : Bool :=
  (u != v && decide (u.val / 3 = v.val / 3)) || decide (v = mate u)

lemma adjBool_symm : ∀ u v : Fin 30, adjBool u v = adjBool v u := by decide

lemma adjBool_loopless : ∀ u : Fin 30, adjBool u u = false := by decide

abbrev G : SimpleGraph (Fin 30) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => by rw [adjBool_symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [adjBool_loopless u] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelG : DecidableRel G.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

lemma card_adjBool :
    ∀ u : Fin 30, (Finset.univ.filter (fun v : Fin 30 => adjBool u v = true)).card = 3 := by
  decide

lemma G_regular : G.IsRegularOfDegree 3 := by
  intro u
  have h : G.neighborFinset u = Finset.univ.filter (fun v : Fin 30 => adjBool u v = true) := by
    ext v
    simp [G]
  rw [SimpleGraph.degree, h, card_adjBool u]

def endA (e : Fin 15) : Fin 30 :=
  if h : e.val < 10 then ⟨3 * e.val, by omega⟩
  else ⟨3 * (e.val - 10) + 2, by omega⟩

def endB (e : Fin 15) : Fin 30 := mate (endA e)

def edgeIdxVal (u : Fin 30) : ℕ :=
  if u.val % 3 = 0 then u.val / 3
  else if u.val % 3 = 1 then (mate u).val / 3
  else if u.val < 15 then 10 + u.val / 3
  else 10 + (mate u).val / 3

lemma edgeIdxVal_lt : ∀ u : Fin 30, edgeIdxVal u < 15 := by decide

def edgeIdx (u : Fin 30) : Fin 15 := ⟨edgeIdxVal u, edgeIdxVal_lt u⟩

def extBypassList (e : Fin 15) : List (Fin 30) :=
  match e.val with
  | 0 => [1, 12, 13, 9, 10, 6, 7, 3, 4]
  | 1 => [4, 0, 1, 12, 13, 9, 10, 6, 7]
  | 2 => [7, 3, 4, 0, 1, 12, 13, 9, 10]
  | 3 => [10, 6, 7, 3, 4, 0, 1, 12, 13]
  | 4 => [13, 9, 10, 6, 7, 3, 4, 0, 1]
  | 5 => [16, 24, 25, 18, 19, 27, 28, 21, 22]
  | 6 => [19, 27, 28, 21, 22, 15, 16, 24, 25]
  | 7 => [22, 15, 16, 24, 25, 18, 19, 27, 28]
  | 8 => [25, 18, 19, 27, 28, 21, 22, 15, 16]
  | 9 => [28, 21, 22, 15, 16, 24, 25, 18, 19]
  | 10 => [0, 4, 3, 7, 8, 23, 22, 15, 17]
  | 11 => [3, 7, 6, 10, 11, 26, 25, 18, 20]
  | 12 => [6, 10, 9, 13, 14, 29, 28, 21, 23]
  | 13 => [9, 13, 12, 1, 2, 17, 16, 24, 26]
  | _ => [12, 1, 0, 4, 5, 20, 19, 27, 29]

def bypassPath (a b : Fin 30) : List (Fin 30) :=
  if a.val / 3 = b.val / 3 then
    let p := (6 - a.val % 3 - b.val % 3) % 3
    [⟨3 * (a.val / 3) + p, by omega⟩, b]
  else
    let e := edgeIdx a
    if a = endA e then extBypassList e
    else ((endA e :: extBypassList e).reverse).tail

def stepOk (a b x y : Fin 30) : Bool :=
  adjBool x y && !(decide (x = a ∧ y = b) || decide (x = b ∧ y = a))

def validBypass (a b : Fin 30) : Fin 30 → List (Fin 30) → Bool
  | cur, [] => decide (cur = b)
  | cur, nxt :: rest => stepOk a b cur nxt && validBypass a b nxt rest

lemma reachable_of_validBypass (a b : Fin 30) :
    ∀ (p : List (Fin 30)) (cur : Fin 30),
      validBypass a b cur p = true →
      (G.deleteEdges {s(a, b)}).Reachable cur b
  | [], cur, h => by
      simp only [validBypass, decide_eq_true_eq] at h
      subst h
      exact SimpleGraph.Reachable.refl _
  | nxt :: rest, cur, h => by
      simp only [validBypass, Bool.and_eq_true] at h
      have hstep : (G.deleteEdges {s(a, b)}).Adj cur nxt := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
          decide_eq_false_iff_not] at h
        exact ⟨h.1.1, fun hsym => hsym.elim h.1.2.1 h.1.2.2⟩
      exact hstep.reachable.trans (reachable_of_validBypass a b rest nxt h.2)

lemma bypassPath_valid :
    ∀ a b : Fin 30, adjBool a b = true → validBypass a b a (bypassPath a b) = true := by
  decide

lemma G_bridgeless : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [SimpleGraph.isBridge_iff, not_not]
    exact reachable_of_validBypass a b (bypassPath a b) a (bypassPath_valid a b he)

lemma mate_involutive : ∀ u : Fin 30, mate (mate u) = u := by decide

lemma mate_adj : ∀ u : Fin 30, G.Adj u (mate u) := by decide

abbrev M₁ : G.Subgraph where
  verts := Set.univ
  Adj u v := v = mate u
  adj_sub h := h ▸ mate_adj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by rw [h, mate_involutive]⟩

lemma M₁_perfect : M₁.IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  intro u _
  exact ⟨mate u, rfl, fun _ hw => hw⟩

def extEdge (e : Fin 15) : Sym2 (Fin 30) := s(endA e, endB e)

lemma extEdge_injective : Function.Injective extEdge := by
  intro e1 e2 h
  revert e1 e2 h
  decide

def cutSet (maskS : Fin 1024) : Set (Fin 30) :=
  {u : Fin 30 | maskS.val.testBit (u.val / 3) = true}

def crosses (maskS : Fin 1024) (e : Fin 15) : Bool :=
  maskS.val.testBit ((endA e).val / 3) != maskS.val.testBit ((endB e).val / 3)

def crossingFinset (maskS : Fin 1024) : Finset (Fin 15) :=
  Finset.univ.filter (fun e => crosses maskS e = true)

lemma ext_adj_decomp :
    ∀ a b : Fin 30, adjBool a b = true → a.val / 3 ≠ b.val / 3 →
      (a = endA (edgeIdx a) ∧ b = endB (edgeIdx a)) ∨
      (a = endB (edgeIdx a) ∧ b = endA (edgeIdx a)) := by
  decide

lemma endA_adj_endB : ∀ e : Fin 15, G.Adj (endA e) (endB e) := by decide

lemma edgeCut_cutSet (maskS : Fin 1024) :
    edgeCut G (cutSet maskS) = ((crossingFinset maskS).image extEdge : Set (Sym2 (Fin 30))) := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    simp only [edgeCut, Set.mem_ofPred, SimpleGraph.mem_edgeSet, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, crossingFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hab, u, v, heq, hu, hv⟩
      simp only [cutSet, Set.mem_ofPred] at hu hv
      have hdiff : maskS.val.testBit (a.val / 3) ≠ maskS.val.testBit (b.val / 3) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro hc
          exact hv (hc ▸ hu)
        · intro hc
          exact hv (hc.symm ▸ hu)
      have htri : a.val / 3 ≠ b.val / 3 := fun ht => hdiff (congrArg _ ht)
      refine ⟨edgeIdx a, ?_, ?_⟩
      · rcases ext_adj_decomp a b hab htri with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [crosses, bne_iff_ne, ← ha, ← hb]
          exact hdiff
        · rw [crosses, bne_iff_ne, ← hb, ← ha]
          exact hdiff.symm
      · rcases ext_adj_decomp a b hab htri with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [extEdge, ← ha, ← hb]
        · rw [extEdge, ← hb, ← ha, Sym2.eq_swap]
    · rintro ⟨e, hcr, heq⟩
      rw [crosses, bne_iff_ne] at hcr
      have hG : G.Adj a b := by
        have hsub : extEdge e ∈ G.edgeSet :=
          (SimpleGraph.mem_edgeSet G).mpr (endA_adj_endB e)
        rwa [heq, SimpleGraph.mem_edgeSet] at hsub
      refine ⟨hG, ?_⟩
      cases hA : maskS.val.testBit ((endA e).val / 3)
      · have hB : maskS.val.testBit ((endB e).val / 3) = true := by
          cases hb : maskS.val.testBit ((endB e).val / 3)
          · exact False.elim (hcr (hA.trans hb.symm))
          · rfl
        refine ⟨endB e, endA e, ?_, hB, ?_⟩
        · rw [← heq, extEdge, Sym2.eq_swap]
        · simp [cutSet, hA]
      · have hB : maskS.val.testBit ((endB e).val / 3) = false := by
          cases hb : maskS.val.testBit ((endB e).val / 3)
          · rfl
          · exact False.elim (hcr (hA.trans hb.symm))
        refine ⟨endA e, endB e, ?_, hA, ?_⟩
        · rw [← heq, extEdge]
        · simp [cutSet, hB]

def ebit (f : Fin 30 → Fin 30) (e : Fin 15) : Bool :=
  decide (f (endA e) = endB e)

lemma edgeIdx_spec : ∀ u : Fin 30, u = endA (edgeIdx u) ∨ u = endB (edgeIdx u) := by decide

lemma exit_iff_ebit (f : Fin 30 → Fin 30) (hf_inv : ∀ u, f (f u) = u) (u : Fin 30) :
    decide (f u = mate u) = ebit f (edgeIdx u) := by
  rcases edgeIdx_spec u with hu | hu
  · conv_lhs => rw [hu]
    rfl
  · conv_lhs => rw [hu]
    unfold ebit endB
    rw [mate_involutive]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg f h
      rw [hf_inv] at h'
      exact h'.symm
    · have h' := congrArg f h
      rw [hf_inv] at h'
      exact h'.symm

def triVert (t : Fin 10) (p : Fin 3) : Fin 30 := ⟨3 * t.val + p.val, by omega⟩

lemma tri_adj_cases :
    ∀ (t : Fin 10) (p : Fin 3) (w : Fin 30),
      adjBool (triVert t p) w = true →
      w = triVert t 0 ∨ w = triVert t 1 ∨ w = triVert t 2 ∨ w = mate (triVert t p) := by
  decide

lemma tri_distinct :
    ∀ (t : Fin 10) (p q : Fin 3),
      (triVert t p = triVert t q → p = q) ∧ mate (triVert t p) ≠ triVert t q := by
  decide

lemma tri_exit_parity (f : Fin 30 → Fin 30)
    (hf_adj : ∀ u, adjBool u (f u) = true) (hf_inv : ∀ u, f (f u) = u) (t : Fin 10) :
    let b0 := decide (f (triVert t 0) = mate (triVert t 0))
    let b1 := decide (f (triVert t 1) = mate (triVert t 1))
    let b2 := decide (f (triVert t 2) = mate (triVert t 2))
    b0.toNat + b1.toNat + b2.toNat = 1 ∨ (b0 = true ∧ b1 = true ∧ b2 = true) := by
  have hneq : ∀ p : Fin 3, f (triVert t p) ≠ triVert t p := by
    intro p hp
    have hadj := hf_adj (triVert t p)
    rw [hp, adjBool_loopless] at hadj
    exact Bool.false_ne_true hadj
  have hnot_mate : ∀ p q : Fin 3, f (triVert t p) ≠ triVert t q ∨
      decide (f (triVert t p) = mate (triVert t p)) = false := by
    intro p q
    by_cases h : f (triVert t p) = triVert t q
    · right
      rw [decide_eq_false_iff_not]
      intro hm
      exact (tri_distinct t p q).2 (hm.symm.trans h)
    · exact Or.inl h
  rcases tri_adj_cases t 0 (f (triVert t 0)) (hf_adj (triVert t 0)) with h0 | h0 | h0 | h0
  · exact False.elim (hneq 0 h0)
  · have h1 : f (triVert t 1) = triVert t 0 := by rw [← h0, hf_inv]
    have h2 : f (triVert t 2) = mate (triVert t 2) := by
      rcases tri_adj_cases t 2 (f (triVert t 2)) (hf_adj (triVert t 2)) with h2 | h2 | h2 | h2
      · exfalso
        have : triVert t 2 = triVert t 1 := by rw [← hf_inv (triVert t 2), h2, h0]
        exact absurd ((tri_distinct t 2 1).1 this) (by decide)
      · exfalso
        have : triVert t 2 = triVert t 0 := by rw [← hf_inv (triVert t 2), h2, h1]
        exact absurd ((tri_distinct t 2 0).1 this) (by decide)
      · exact False.elim (hneq 2 h2)
      · exact h2
    have hb0 : decide (f (triVert t 0) = mate (triVert t 0)) = false :=
      (hnot_mate 0 1).resolve_left (not_not.mpr h0)
    have hb1 : decide (f (triVert t 1) = mate (triVert t 1)) = false :=
      (hnot_mate 1 0).resolve_left (not_not.mpr h1)
    have hb2 : decide (f (triVert t 2) = mate (triVert t 2)) = true := decide_eq_true h2
    left
    rw [hb0, hb1, hb2]
    rfl
  · have h2 : f (triVert t 2) = triVert t 0 := by rw [← h0, hf_inv]
    have h1 : f (triVert t 1) = mate (triVert t 1) := by
      rcases tri_adj_cases t 1 (f (triVert t 1)) (hf_adj (triVert t 1)) with h1 | h1 | h1 | h1
      · exfalso
        have : triVert t 1 = triVert t 2 := by rw [← hf_inv (triVert t 1), h1, h0]
        exact absurd ((tri_distinct t 1 2).1 this) (by decide)
      · exact False.elim (hneq 1 h1)
      · exfalso
        have : triVert t 1 = triVert t 0 := by rw [← hf_inv (triVert t 1), h1, h2]
        exact absurd ((tri_distinct t 1 0).1 this) (by decide)
      · exact h1
    have hb0 : decide (f (triVert t 0) = mate (triVert t 0)) = false :=
      (hnot_mate 0 2).resolve_left (not_not.mpr h0)
    have hb2 : decide (f (triVert t 2) = mate (triVert t 2)) = false :=
      (hnot_mate 2 0).resolve_left (not_not.mpr h2)
    have hb1 : decide (f (triVert t 1) = mate (triVert t 1)) = true := decide_eq_true h1
    left
    rw [hb0, hb1, hb2]
    rfl
  · have hb0 : decide (f (triVert t 0) = mate (triVert t 0)) = true := decide_eq_true h0
    rcases tri_adj_cases t 1 (f (triVert t 1)) (hf_adj (triVert t 1)) with h1 | h1 | h1 | h1
    · exfalso
      have : mate (triVert t 0) = triVert t 1 := by rw [← h0, ← h1, hf_inv]
      exact (tri_distinct t 0 1).2 this
    · exact False.elim (hneq 1 h1)
    · have h2 : f (triVert t 2) = triVert t 1 := by rw [← h1, hf_inv]
      have hb1 : decide (f (triVert t 1) = mate (triVert t 1)) = false :=
        (hnot_mate 1 2).resolve_left (not_not.mpr h1)
      have hb2 : decide (f (triVert t 2) = mate (triVert t 2)) = false :=
        (hnot_mate 2 1).resolve_left (not_not.mpr h2)
      left
      rw [hb0, hb1, hb2]
      rfl
    · have hb1 : decide (f (triVert t 1) = mate (triVert t 1)) = true := decide_eq_true h1
      have h2 : f (triVert t 2) = mate (triVert t 2) := by
        rcases tri_adj_cases t 2 (f (triVert t 2)) (hf_adj (triVert t 2)) with h2 | h2 | h2 | h2
        · exfalso
          have : mate (triVert t 0) = triVert t 2 := by rw [← h0, ← h2, hf_inv]
          exact (tri_distinct t 0 2).2 this
        · exfalso
          have : mate (triVert t 1) = triVert t 2 := by rw [← h1, ← h2, hf_inv]
          exact (tri_distinct t 1 2).2 this
        · exact False.elim (hneq 2 h2)
        · exact h2
      right
      exact ⟨hb0, hb1, decide_eq_true h2⟩

def singletonMask (t : Fin 10) : Fin 1024 :=
  ⟨2 ^ t.val, by revert t; decide⟩

lemma singleton_cut_spec :
    ∀ t : Fin 10,
      (crossingFinset (singletonMask t)).card = 3 ∧
      ∀ e ∈ crossingFinset (singletonMask t),
        e = edgeIdx (triVert t 0) ∨ e = edgeIdx (triVert t 1) ∨ e = edgeIdx (triVert t 2) := by
  decide

def bit15 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (e : Fin 15) : Bool :=
  match e.val with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => !(b0 || b4)
  | 11 => !(b1 || b0)
  | 12 => !(b2 || b1)
  | 13 => !(b3 || b2)
  | _ => !(b4 || b3)

def sumOne3 (x y z : Bool) : Bool :=
  decide (x.toNat + y.toNat + z.toNat = 1)

def isPetersenPM10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  let s0 := !(b0 || b4)
  let s1 := !(b1 || b0)
  let s2 := !(b2 || b1)
  let s3 := !(b3 || b2)
  let s4 := !(b4 || b3)
  sumOne3 b0 b4 s0 && sumOne3 b1 b0 s1 && sumOne3 b2 b1 s2 &&
  sumOne3 b3 b2 s3 && sumOne3 b4 b3 s4 &&
  sumOne3 b5 b8 s0 && sumOne3 b6 b9 s1 && sumOne3 b7 b5 s2 &&
  sumOne3 b8 b6 s3 && sumOne3 b9 b7 s4

def witness10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Fin 1024 :=
  let code : ℕ :=
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
    (if b9 then 512 else 0)
  if code = 0 then ⟨31, by decide⟩
  else if code = 101 then ⟨313, by decide⟩
  else if code = 202 then ⟨428, by decide⟩
  else if code = 404 then ⟨167, by decide⟩
  else if code = 562 then ⟨355, by decide⟩
  else ⟨334, by decide⟩

lemma petersen_pm10_cut :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      isPetersenPM10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true →
      let m := witness10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      (crossingFinset m).card = 5 ∧
      ∀ e ∈ crossingFinset m, bit15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 e = true := by
  decide

lemma third_of_sum_one : ∀ x y z : Bool, x.toNat + y.toNat + z.toNat = 1 → z = !(x || y) := by
  decide

lemma tri_port_edges :
    (edgeIdx (triVert 0 0) = 0 ∧ edgeIdx (triVert 0 1) = 4 ∧ edgeIdx (triVert 0 2) = 10) ∧
    (edgeIdx (triVert 1 0) = 1 ∧ edgeIdx (triVert 1 1) = 0 ∧ edgeIdx (triVert 1 2) = 11) ∧
    (edgeIdx (triVert 2 0) = 2 ∧ edgeIdx (triVert 2 1) = 1 ∧ edgeIdx (triVert 2 2) = 12) ∧
    (edgeIdx (triVert 3 0) = 3 ∧ edgeIdx (triVert 3 1) = 2 ∧ edgeIdx (triVert 3 2) = 13) ∧
    (edgeIdx (triVert 4 0) = 4 ∧ edgeIdx (triVert 4 1) = 3 ∧ edgeIdx (triVert 4 2) = 14) ∧
    (edgeIdx (triVert 5 0) = 5 ∧ edgeIdx (triVert 5 1) = 8 ∧ edgeIdx (triVert 5 2) = 10) ∧
    (edgeIdx (triVert 6 0) = 6 ∧ edgeIdx (triVert 6 1) = 9 ∧ edgeIdx (triVert 6 2) = 11) ∧
    (edgeIdx (triVert 7 0) = 7 ∧ edgeIdx (triVert 7 1) = 5 ∧ edgeIdx (triVert 7 2) = 12) ∧
    (edgeIdx (triVert 8 0) = 8 ∧ edgeIdx (triVert 8 1) = 6 ∧ edgeIdx (triVert 8 2) = 13) ∧
    (edgeIdx (triVert 9 0) = 9 ∧ edgeIdx (triVert 9 1) = 7 ∧ edgeIdx (triVert 9 2) = 14) := by
  decide

lemma involution_has_odd_cut (f : Fin 30 → Fin 30)
    (hf_adj : ∀ u, adjBool u (f u) = true) (hf_inv : ∀ u, f (f u) = u) :
    ∃ maskS : Fin 1024,
      Odd (crossingFinset maskS).card ∧
      ∀ e ∈ crossingFinset maskS, ebit f e = true := by
  have htri : ∀ t : Fin 10,
      (ebit f (edgeIdx (triVert t 0))).toNat +
      (ebit f (edgeIdx (triVert t 1))).toNat +
      (ebit f (edgeIdx (triVert t 2))).toNat = 1 ∨
      (ebit f (edgeIdx (triVert t 0)) = true ∧
       ebit f (edgeIdx (triVert t 1)) = true ∧
       ebit f (edgeIdx (triVert t 2)) = true) := by
    intro t
    have hp := tri_exit_parity f hf_adj hf_inv t
    simpa only [exit_iff_ebit f hf_inv] using hp
  by_cases hall3 : ∃ t : Fin 10,
      ebit f (edgeIdx (triVert t 0)) = true ∧
      ebit f (edgeIdx (triVert t 1)) = true ∧
      ebit f (edgeIdx (triVert t 2)) = true
  · obtain ⟨t, hb0, hb1, hb2⟩ := hall3
    obtain ⟨hcard, hmem⟩ := singleton_cut_spec t
    refine ⟨singletonMask t, hcard ▸ (by decide : Odd 3), ?_⟩
    intro e he
    rcases hmem e he with rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
  · have hsum1 : ∀ t : Fin 10,
        (ebit f (edgeIdx (triVert t 0))).toNat +
        (ebit f (edgeIdx (triVert t 1))).toNat +
        (ebit f (edgeIdx (triVert t 2))).toNat = 1 := by
      intro t
      exact (htri t).resolve_right (fun h3 => hall3 ⟨t, h3⟩)
    obtain ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩, ⟨e30, e31, e32⟩,
      ⟨e40, e41, e42⟩, ⟨e50, e51, e52⟩, ⟨e60, e61, e62⟩, ⟨e70, e71, e72⟩,
      ⟨e80, e81, e82⟩, ⟨e90, e91, e92⟩⟩ := tri_port_edges
    have hs0 := hsum1 0; rw [e00, e01, e02] at hs0
    have hs1 := hsum1 1; rw [e10, e11, e12] at hs1
    have hs2 := hsum1 2; rw [e20, e21, e22] at hs2
    have hs3 := hsum1 3; rw [e30, e31, e32] at hs3
    have hs4 := hsum1 4; rw [e40, e41, e42] at hs4
    have hs5 := hsum1 5; rw [e50, e51, e52] at hs5
    have hs6 := hsum1 6; rw [e60, e61, e62] at hs6
    have hs7 := hsum1 7; rw [e70, e71, e72] at hs7
    have hs8 := hsum1 8; rw [e80, e81, e82] at hs8
    have hs9 := hsum1 9; rw [e90, e91, e92] at hs9
    have hb10 : ebit f 10 = !(ebit f 0 || ebit f 4) := third_of_sum_one _ _ _ hs0
    have hb11 : ebit f 11 = !(ebit f 1 || ebit f 0) := third_of_sum_one _ _ _ hs1
    have hb12 : ebit f 12 = !(ebit f 2 || ebit f 1) := third_of_sum_one _ _ _ hs2
    have hb13 : ebit f 13 = !(ebit f 3 || ebit f 2) := third_of_sum_one _ _ _ hs3
    have hb14 : ebit f 14 = !(ebit f 4 || ebit f 3) := third_of_sum_one _ _ _ hs4
    rw [hb10] at hs0 hs5
    rw [hb11] at hs1 hs6
    rw [hb12] at hs2 hs7
    rw [hb13] at hs3 hs8
    rw [hb14] at hs4 hs9
    have hpm : isPetersenPM10 (ebit f 0) (ebit f 1) (ebit f 2) (ebit f 3) (ebit f 4)
        (ebit f 5) (ebit f 6) (ebit f 7) (ebit f 8) (ebit f 9) = true := by
      simp only [isPetersenPM10, sumOne3, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩
    obtain ⟨hcard, hmem⟩ := petersen_pm10_cut
      (ebit f 0) (ebit f 1) (ebit f 2) (ebit f 3) (ebit f 4)
      (ebit f 5) (ebit f 6) (ebit f 7) (ebit f 8) (ebit f 9) hpm
    refine ⟨witness10 (ebit f 0) (ebit f 1) (ebit f 2) (ebit f 3) (ebit f 4)
        (ebit f 5) (ebit f 6) (ebit f 7) (ebit f 8) (ebit f 9),
      hcard ▸ (by decide : Odd 5), ?_⟩
    intro e he
    have hbit := hmem e he
    fin_cases e <;> simp_all [bit15]

noncomputable def partner {M₂ : G.Subgraph} (hM₂ : M₂.IsPerfectMatching) (u : Fin 30) : Fin 30 :=
  (hM₂.1 (hM₂.2 u)).choose

lemma partner_adj {M₂ : G.Subgraph} (hM₂ : M₂.IsPerfectMatching) (u : Fin 30) :
    M₂.Adj u (partner hM₂ u) :=
  (hM₂.1 (hM₂.2 u)).choose_spec.1

lemma partner_eq_iff {M₂ : G.Subgraph} (hM₂ : M₂.IsPerfectMatching) (u v : Fin 30) :
    M₂.Adj u v ↔ v = partner hM₂ u :=
  ⟨(hM₂.1 (hM₂.2 u)).choose_spec.2 v, fun h => h ▸ partner_adj hM₂ u⟩

lemma partner_G_adj {M₂ : G.Subgraph} (hM₂ : M₂.IsPerfectMatching) (u : Fin 30) :
    adjBool u (partner hM₂ u) = true :=
  M₂.adj_sub (partner_adj hM₂ u)

lemma partner_involutive {M₂ : G.Subgraph} (hM₂ : M₂.IsPerfectMatching) (u : Fin 30) :
    partner hM₂ (partner hM₂ u) = u :=
  ((partner_eq_iff hM₂ (partner hM₂ u) u).mp (M₂.adj_symm (partner_adj hM₂ u))).symm

lemma every_pm_has_odd_cut (M₂ : G.Subgraph) (hM₂ : M₂.IsPerfectMatching) :
    ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet) := by
  obtain ⟨maskS, hodd, hbits⟩ :=
    involution_has_odd_cut (partner hM₂) (partner_G_adj hM₂) (partner_involutive hM₂)
  refine ⟨cutSet maskS, ?_, ?_⟩
  · rw [edgeCut_cutSet maskS]
    intro z hz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨e, he, rfl⟩ := hz
    have hfe : partner hM₂ (endA e) = endB e := of_decide_eq_true (hbits e he)
    refine ⟨?_, ?_⟩
    · rw [extEdge, SimpleGraph.Subgraph.mem_edgeSet]
      rfl
    · rw [extEdge, SimpleGraph.Subgraph.mem_edgeSet, ← hfe]
      exact partner_adj hM₂ (endA e)
  · rw [edgeCut_cutSet maskS, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ extEdge_injective]
    exact hodd

end OpgH2Disproof

theorem OMA.disproof : ¬ (OMA.R_opg_intersecting_two_perfect_matchings_R1.H2) := by
  intro hH2
  obtain ⟨M₂, hM₂, hNoCut⟩ :=
    hH2 (Fin 30) OpgH2Disproof.G OpgH2Disproof.G_regular OpgH2Disproof.G_bridgeless
      OpgH2Disproof.M₁ OpgH2Disproof.M₁_perfect
  exact hNoCut (OpgH2Disproof.every_pm_has_odd_cut M₂ hM₂)
