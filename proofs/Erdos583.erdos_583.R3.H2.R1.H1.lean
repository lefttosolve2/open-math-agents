import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1

/-!
# Gallai's path bound on at most six vertices

Step `H1` of reduction `Erdos583.erdos_583.R3.H2.R1`: a connected graph on `n ≤ 6` vertices with
`n` even has a decomposition into at most `⌈n/2⌉` edge-disjoint paths. We prove this for every
connected graph on two, four or six vertices; the cyclic-chord hypothesis is not used.

A graph on `Fin n` is encoded by the list of its `n(n-1)/2` adjacency bits (pairs in triangular
order). A Boolean checker accepts a bit list when either some candidate list of at most `n/2`
vertex lists is a valid path decomposition (every list is a repetition-free chain of adjacent
vertices, the edge indices of all lists are distinct, and every edge index of the graph occurs),
or a breadth-first search from vertex `0` stops at a proper vertex set closed under adjacency
(so the graph is disconnected). Candidates come from a greedy peeling procedure run with a few
vertex orders, plus explicit decompositions of `K₆` and of `K₆` minus one edge. Soundness of the
checker is proved once for all bit lists; that it accepts every bit list is a finite computation
checked by `decide +kernel`, split into 64 chunks of 512 graphs for six vertices.
-/

open SimpleGraph Erdos583

namespace Q12E583

-- Encoding and the Boolean checker

/-- Triangular index of the unordered pair `{i, j}`. -/
def eidx {n : ℕ} (i j : Fin n) : ℕ :=
  bif Nat.blt i.val j.val then j.val * (j.val - 1) / 2 + i.val
  else i.val * (i.val - 1) / 2 + j.val

/-- Adjacency read from a bit list. -/
def adjB {n : ℕ} (bits : List Bool) (i j : Fin n) : Bool :=
  (i != j) && bits.getD (eidx i j) false

/-- Bit `t` of a natural number. -/
def bitAt (r t : ℕ) : Bool := r / 2 ^ t % 2 == 1

/-- Adjacency read from a natural number mask. -/
def radj {n : ℕ} (r : ℕ) (u v : Fin n) : Bool := !(Nat.beq u.val v.val) && bitAt r (eidx u v)

/-- Repetition test for vertex lists. -/
def nodupF {n : ℕ} : List (Fin n) → Bool
  | [] => true
  | a :: l => !(l.any (fun b => Nat.beq a.val b.val)) && nodupF l

/-- Repetition test for lists of naturals. -/
def nodupN : List ℕ → Bool
  | [] => true
  | a :: l => !(l.any (fun b => Nat.beq a b)) && nodupN l

/-- Membership test for lists of naturals. -/
def memN (t : ℕ) (l : List ℕ) : Bool := l.any (fun b => Nat.beq t b)

/-- The mask of a bit list. -/
def maskOf : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * maskOf l

/-- Extend a path greedily from its current end `v`, scanning candidates in the order `ord`. -/
def grow {n : ℕ} (ord : List (Fin n)) : ℕ → ℕ → List (Fin n) → Fin n → List (Fin n) × ℕ
  | 0, r, path, _ => (path, r)
  | fuel + 1, r, path, v =>
    match ord.find? (fun u => radj r v u && !(path.any (fun w => Nat.beq w.val u.val))) with
    | none => (path, r)
    | some u => grow ord fuel (r - 2 ^ eidx v u) (u :: path) u

/-- Remaining degree of `v` in the mask `r`. -/
def degR {n : ℕ} (r : ℕ) (ord : List (Fin n)) (v : Fin n) : ℕ :=
  (ord.filter (fun u => radj r v u)).length

/-- Start a new path at the first vertex of odd remaining degree, else of positive degree. -/
def pickStart {n : ℕ} (r : ℕ) (ord : List (Fin n)) : Option (Fin n) :=
  match ord.find? (fun v => degR r ord v % 2 == 1) with
  | some v => some v
  | none => ord.find? (fun v => degR r ord v != 0)

/-- Greedy peeling of at most `k` paths (a failure is marked by an empty path). -/
def peel {n : ℕ} (ord : List (Fin n)) : ℕ → ℕ → List (List (Fin n))
  | 0, r => if r = 0 then [] else [[]]
  | k + 1, r =>
    if r = 0 then [] else
    match pickStart r ord with
    | none => [[]]
    | some s =>
      let pr := grow ord n r [s] s
      pr.1 :: peel ord k pr.2

/-- Consecutive vertices are adjacent. -/
def chainB {n : ℕ} (A : Fin n → Fin n → Bool) : List (Fin n) → Bool
  | a :: b :: l => A a b && chainB A (b :: l)
  | _ => true

/-- Edge indices of consecutive pairs. -/
def idxL {n : ℕ} : List (Fin n) → List ℕ
  | a :: b :: l => eidx a b :: idxL (b :: l)
  | _ => []

/-- All pairs `(i, j)` with `i < j`, in triangular order. -/
def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap
    (fun j => ((List.finRange n).filter (fun i => decide (i < j))).map (fun i => (i, j)))

/-- `L` is a decomposition of the graph `A` into at most `c` paths. -/
def validB {n : ℕ} (c : ℕ) (A : Fin n → Fin n → Bool) (L : List (List (Fin n))) : Bool :=
  Nat.ble L.length c &&
  L.all (fun l => !l.isEmpty && nodupF l && chainB A l) &&
  nodupN (L.flatMap idxL) &&
  (allPairs n).all (fun p => !(A p.1 p.2) || memN (eidx p.1 p.2) (L.flatMap idxL))

/-- Breadth-first search. -/
def bfs {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ → List (Fin n) → List (Fin n) → List (Fin n)
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | k + 1, u :: q, vis =>
    let new := (List.finRange n).filter (fun v => A u v && !(vis.contains v))
    bfs A k (q ++ new) (vis ++ new)

/-- The search from `z` stops at a proper vertex set closed under adjacency. -/
def discB {n : ℕ} (A : Fin n → Fin n → Bool) (z : Fin n) : Bool :=
  let R := bfs A n [z] [z]
  (List.finRange n).any (fun v => !R.contains v) && R.contains z &&
  R.all (fun u => (List.finRange n).all (fun v => !(A u v) || R.contains v))

/-- The checker. -/
def okGraph {n : ℕ} (c : ℕ) (strats : List (List (Fin n))) (exc : List (List (List (Fin n))))
    (z : Fin n) (bits : List Bool) : Bool :=
  let m := maskOf bits
  strats.any (fun ord => validB c (radj m) (peel ord c m)) ||
    exc.any (fun L => validB c (radj m) L) || discB (radj m) z

/-- Bits of a graph. -/
def bitsOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (allPairs n).map (fun p => decide (G.Adj p.1 p.2))

def strats6 : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5], [5, 2, 3, 4, 1, 0], [4, 5, 1, 0, 2, 3], [0, 3, 4, 5, 1, 2],
   [3, 4, 1, 5, 2, 0], [0, 5, 2, 3, 1, 4], [2, 0, 5, 3, 4, 1]]

def exc6 : List (List (List (Fin 6))) :=
  [[[0, 1, 2, 3, 4], [1, 3, 5, 0, 2, 4], [2, 5, 1, 4, 0, 3]],
    [[0, 1, 2, 3, 4], [1, 4, 5, 2, 0, 3], [2, 4, 0, 5, 1, 3]],
    [[0, 1, 2, 3, 4], [1, 3, 5, 4, 0, 2], [2, 4, 1, 5, 0, 3]],
    [[0, 1, 2, 3, 4], [1, 3, 5, 4, 0, 2], [1, 4, 2, 5, 0, 3]],
    [[0, 1, 2, 3, 4], [0, 2, 4, 1, 5, 3], [1, 3, 0, 4, 5, 2]],
    [[0, 1, 2, 3, 5], [1, 4, 5, 2, 0, 3], [2, 4, 0, 5, 1, 3]],
    [[0, 1, 2, 3, 5], [1, 3, 4, 5, 0, 2], [2, 5, 1, 4, 0, 3]],
    [[0, 1, 2, 3, 5], [1, 3, 4, 5, 0, 2], [1, 5, 2, 4, 0, 3]],
    [[0, 1, 2, 3, 5], [0, 2, 4, 5, 1, 3], [1, 4, 3, 0, 5, 2]],
    [[0, 1, 2, 4, 5], [1, 4, 3, 5, 0, 2], [2, 5, 1, 3, 0, 4]],
    [[0, 1, 2, 4, 5], [1, 4, 3, 5, 0, 2], [1, 5, 2, 3, 0, 4]],
    [[0, 1, 2, 4, 5], [0, 2, 3, 5, 1, 4], [1, 3, 4, 0, 5, 2]],
    [[0, 1, 3, 4, 5], [1, 4, 0, 2, 5, 3], [1, 5, 0, 3, 2, 4]],
    [[0, 1, 3, 4, 5], [0, 3, 5, 1, 2, 4], [1, 4, 0, 5, 2, 3]],
    [[0, 2, 3, 4, 5], [0, 3, 5, 1, 2, 4], [2, 5, 0, 4, 1, 3]],
    [[0, 1, 2, 3, 4, 5], [1, 3, 5, 0, 2, 4], [2, 5, 1, 4, 0, 3]]]

def strats4 : List (List (Fin 4)) := [[0, 1, 2, 3], [3, 2, 1, 0]]

def strats2 : List (List (Fin 2)) := [[0, 1]]

-- Soundness

/-- The edges of consecutive pairs of a vertex list. -/
def edgesOf {V : Type*} : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: edgesOf (b :: l)
  | _ => []

theorem edges_ofSupport {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (h : l.IsChain G.Adj),
      (Walk.ofSupport l hne h).edges = edgesOf l
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | a :: b :: l, _, h => by
    have ih := edges_ofSupport (b :: l) (List.cons_ne_nil b l) h.of_cons
    exact congrArg (List.cons s(a, b)) ih

theorem bitAt_maskOf : ∀ (l : List Bool) (t : ℕ), bitAt (maskOf l) t = l.getD t false
  | [], t => by simp [bitAt, maskOf]
  | b :: l, 0 => by cases b <;> simp [bitAt, maskOf]
  | b :: l, t + 1 => by
    have h2 : maskOf (b :: l) / 2 = maskOf l := by
      simp only [maskOf]
      cases b <;> simp <;> omega
    rw [List.getD_cons_succ, ← bitAt_maskOf l t]
    unfold bitAt
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, h2]

theorem beq_val {n : ℕ} (i j : Fin n) : (!Nat.beq i.val j.val) = (i != j) := by
  by_cases h : i = j
  · subst h
    rw [Nat.beq_refl]
    simp
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hb : Nat.beq i.val j.val = false := by
      cases e : Nat.beq i.val j.val
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hv
    rw [hb]
    simp [h]

theorem radj_maskOf {n : ℕ} (bits : List Bool) (i j : Fin n) :
    radj (maskOf bits) i j = adjB bits i j := by
  simp only [radj, adjB, bitAt_maskOf, beq_val]

theorem nodupF_sound {n : ℕ} : ∀ l : List (Fin n), nodupF l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupF, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodupF_sound l h.2⟩
    have h3 : l.any (fun b => Nat.beq a.val b.val) = true :=
      List.any_eq_true.mpr ⟨a, ha, Nat.beq_refl _⟩
    rw [h.1] at h3
    exact Bool.noConfusion h3

theorem nodupN_sound : ∀ l : List ℕ, nodupN l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupN, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodupN_sound l h.2⟩
    have h3 : l.any (fun b => Nat.beq a b) = true :=
      List.any_eq_true.mpr ⟨a, ha, Nat.beq_refl _⟩
    rw [h.1] at h3
    exact Bool.noConfusion h3

theorem memN_sound {t : ℕ} {l : List ℕ} (h : memN t l = true) : t ∈ l := by
  obtain ⟨b, hb, e⟩ := List.any_eq_true.mp h
  rw [Nat.eq_of_beq_eq_true e]
  exact hb

theorem pairwise_mem {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: L, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    rw [List.mem_cons] at ha hb
    rcases ha with ha1 | ha2
    · rcases hb with hb1 | hb2
      · exact absurd (ha1.trans hb1.symm) hab
      · rw [ha1]
        exact h.1 b hb2
    · rcases hb with hb1 | hb2
      · rw [hb1]
        exact hR _ _ (h.1 a ha2)
      · exact pairwise_mem hR h.2 a ha2 b hb2 hab

theorem edgesOf_sub {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V), l.IsChain G.Adj → ∀ e ∈ edgesOf l, e ∈ G.edgeSet
  | [], _, e, he => by simp [edgesOf] at he
  | [_], _, e, he => by simp [edgesOf] at he
  | a :: b :: l, h, e, he => by
    rw [List.isChain_cons_cons] at h
    simp only [edgesOf, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact edgesOf_sub (b :: l) h.2 e he

/-- A list of vertex lists that are paths, pairwise edge-disjoint and covering all edges gives a
path decomposition. -/
theorem decomp_of_lists {V : Type*} (G : SimpleGraph V) (L : List (List V))
    (hL : ∀ l ∈ L, l ≠ [] ∧ l.IsChain G.Adj ∧ l.Nodup)
    (hdisj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ e, e ∈ edgesOf l₁ → e ∈ edgesOf l₂ → l₁ = l₂)
    (hcov : ∀ x y, G.Adj x y → ∃ l ∈ L, s(x, y) ∈ edgesOf l) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ L.length := by
  classical
  let sub : List V → G.Subgraph := fun l =>
    if h : l ≠ [] ∧ l.IsChain G.Adj then (Walk.ofSupport l h.1 h.2).toSubgraph else ⊥
  have hsub : ∀ l (hl : l ∈ L),
      sub l = (Walk.ofSupport l (hL l hl).1 (hL l hl).2.1).toSubgraph := by
    intro l hl
    simp only [sub]
    rw [dif_pos (And.intro (hL l hl).1 (hL l hl).2.1)]
  have hsub_edge : ∀ l ∈ L, ∀ e, e ∈ (sub l).edgeSet ↔ e ∈ edgesOf l := by
    intro l hl e
    rw [hsub l hl, Walk.mem_edges_toSubgraph, edges_ofSupport]
  refine ⟨(L.map sub).toFinset, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rw [List.mem_toFinset, List.mem_map] at hH
    obtain ⟨l, hl, rfl⟩ := hH
    refine ⟨_, _, Walk.ofSupport l (hL l hl).1 (hL l hl).2.1, ?_, hsub l hl⟩
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact (hL l hl).2.2
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
    obtain ⟨l₁, hl₁, rfl⟩ := hH₁
    obtain ⟨l₂, hl₂, rfl⟩ := hH₂
    show Disjoint (sub l₁).edgeSet (sub l₂).edgeSet
    rw [Set.disjoint_left]
    intro e he₁ he₂
    rw [hsub_edge l₁ hl₁] at he₁
    rw [hsub_edge l₂ hl₂] at he₂
    exact hne (congrArg sub (hdisj l₁ hl₁ l₂ hl₂ e he₁ he₂))
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
    simp only [Set.mem_iUnion, exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨H, -, he⟩
      exact H.adj_sub (by simpa using he)
    · intro hxy
      obtain ⟨l, hl, he⟩ := hcov x y hxy
      exact ⟨sub l, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
        by simpa using (hsub_edge l hl _).mpr he⟩
  · exact (List.toFinset_card_le _).trans (by simp)

theorem chainB_sound {n : ℕ} {G : SimpleGraph (Fin n)} {A : Fin n → Fin n → Bool}
    (hb : ∀ i j, A i j = true ↔ G.Adj i j) :
    ∀ l : List (Fin n), chainB A l = true → l.IsChain G.Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact .cons_cons ((hb a b).mp h.1) (chainB_sound hb (b :: l) h.2)

theorem idxL_eq {n : ℕ} (hcomm : ∀ a b : Fin n, eidx a b = eidx b a) :
    ∀ l : List (Fin n), idxL l = (edgesOf l).map (Sym2.lift ⟨fun a b => eidx a b, hcomm⟩)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := idxL_eq hcomm (b :: l)
    show eidx a b :: idxL (b :: l) = _
    rw [ih]
    rfl

theorem mem_allPairs {n : ℕ} {i j : Fin n} : (i, j) ∈ allPairs n ↔ i < j := by
  simp [allPairs, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange]

theorem valid_sound {n c : ℕ} {G : SimpleGraph (Fin n)} {A : Fin n → Fin n → Bool}
    (hb : ∀ i j, A i j = true ↔ G.Adj i j)
    (hcomm : ∀ a b : Fin n, eidx a b = eidx b a)
    (hinj : ∀ a b x y : Fin n, a ≠ b → x ≠ y → eidx a b = eidx x y →
      (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (L : List (List (Fin n))) (hv : validB c A L = true) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ c := by
  classical
  simp only [validB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨hlen, hpaths⟩, hnd'⟩, hcov⟩ := hv
  have hnd : (L.flatMap idxL).Nodup := nodupN_sound _ hnd'
  let eid : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun a b => eidx a b, hcomm⟩
  have hidx : ∀ l : List (Fin n), idxL l = (edgesOf l).map eid := idxL_eq hcomm
  have hpath : ∀ l ∈ L, l ≠ [] ∧ l.IsChain G.Adj ∧ l.Nodup := by
    intro l hl
    have h := hpaths l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact ⟨h.1.1, chainB_sound hb l h.2, nodupF_sound l h.1.2⟩
  have hdisj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ e, e ∈ edgesOf l₁ → e ∈ edgesOf l₂ → l₁ = l₂ := by
    intro l₁ hl₁ l₂ hl₂ e he₁ he₂
    by_contra hne
    rw [List.nodup_flatMap] at hnd
    have hdj : List.Disjoint (idxL l₁) (idxL l₂) :=
      pairwise_mem (R := fun a b => List.Disjoint (idxL a) (idxL b))
        (fun a b h => List.Disjoint.symm h) hnd.2 l₁ hl₁ l₂ hl₂ hne
    have h1 : eid e ∈ idxL l₁ := by rw [hidx]; exact List.mem_map_of_mem he₁
    have h2 : eid e ∈ idxL l₂ := by rw [hidx]; exact List.mem_map_of_mem he₂
    exact hdj h1 h2
  have hcover : ∀ x y, G.Adj x y → ∃ l ∈ L, s(x, y) ∈ edgesOf l := by
    intro x y hxy
    have hne : x ≠ y := G.ne_of_adj hxy
    have hmem : eidx x y ∈ L.flatMap idxL := by
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : ((!A x y) || memN (eidx x y) (L.flatMap idxL)) = true :=
          hcov (x, y) (mem_allPairs.mpr h)
        rw [(hb x y).mpr hxy] at h'
        simp only [Bool.not_true, Bool.false_or] at h'
        exact memN_sound h'
      · have h' : ((!A y x) || memN (eidx y x) (L.flatMap idxL)) = true :=
          hcov (y, x) (mem_allPairs.mpr h)
        rw [(hb y x).mpr hxy.symm] at h'
        simp only [Bool.not_true, Bool.false_or] at h'
        rw [hcomm x y]
        exact memN_sound h'
    obtain ⟨l, hl, hli⟩ := List.mem_flatMap.mp hmem
    rw [hidx] at hli
    obtain ⟨e, he, hee⟩ := List.mem_map.mp hli
    refine ⟨l, hl, ?_⟩
    have hadj : e ∈ G.edgeSet := edgesOf_sub l (hpath l hl).2.1 e he
    revert he hee hadj
    induction e using Sym2.inductionOn with
    | _ a b =>
    intro he hee hadj
    have hab : a ≠ b := G.ne_of_adj hadj
    have hee' : eidx a b = eidx x y := hee
    rcases hinj a b x y hab hne hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · rw [Sym2.eq_swap]
      exact he
  obtain ⟨D, hD1, hD2, hD3⟩ := decomp_of_lists G L hpath hdisj hcover
  exact ⟨D, hD1, hD2, hD3.trans hlen⟩

theorem walk_closed {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u w, P u → G.Adj u w → P w) : ∀ {u w : V}, G.Walk u w → P u → P w
  | _, _, .nil, h => h
  | _, _, .cons ha p, h => walk_closed P hP p (hP _ _ h ha)

theorem disc_sound {n : ℕ} {G : SimpleGraph (Fin n)} {A : Fin n → Fin n → Bool}
    (hb : ∀ i j, A i j = true ↔ G.Adj i j) (z : Fin n)
    (hd : discB A z = true) : ¬ G.Connected := by
  intro hG
  unfold discB at hd
  generalize bfs A n [z] [z] = R at hd
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.or_eq_true] at hd
  obtain ⟨⟨⟨v, -, hv⟩, hz⟩, hcl⟩ := hd
  have hzR : z ∈ R := List.contains_iff_mem.mp hz
  have hvR : v ∉ R := by
    intro h
    rw [List.contains_iff_mem.mpr h] at hv
    exact Bool.noConfusion hv
  have key : ∀ u w, u ∈ R → G.Adj u w → w ∈ R := by
    intro u w hu huw
    rcases hcl u hu w (List.mem_finRange w) with h | h
    · rw [(hb u w).mpr huw] at h
      exact absurd h (by decide)
    · exact List.contains_iff_mem.mp h
  obtain ⟨p⟩ := hG.preconnected z v
  exact hvR (walk_closed (fun x => x ∈ R) key p hzR)

theorem bridge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htab : ∀ i j : Fin n, i ≠ j → (allPairs n).getD (eidx i j) (i, i) = (i, j) ∨
      (allPairs n).getD (eidx i j) (i, i) = (j, i))
    (i j : Fin n) : adjB (bitsOf G) i j = true ↔ G.Adj i j := by
  by_cases hij : i = j
  · subst hij
    simp [adjB]
  · have hd : decide (G.Adj i i) = false := by simp
    have hget : (bitsOf G).getD (eidx i j) false =
        decide (G.Adj ((allPairs n).getD (eidx i j) (i, i)).1
          ((allPairs n).getD (eidx i j) (i, i)).2) := by
      rw [← hd]
      exact List.getD_map (l := allPairs n) (d := (i, i))
        (f := fun p => decide (G.Adj p.1 p.2))
    simp only [adjB, hget]
    rcases htab i j hij with hp | hp <;> rw [hp] <;> simp [hij, G.adj_comm]

theorem gallai_of {n c : ℕ} (strats : List (List (Fin n))) (exc : List (List (List (Fin n))))
    (z : Fin n)
    (hcomm : ∀ a b : Fin n, eidx a b = eidx b a)
    (hinj : ∀ a b x y : Fin n, a ≠ b → x ≠ y → eidx a b = eidx x y →
      (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (htab : ∀ i j : Fin n, i ≠ j → (allPairs n).getD (eidx i j) (i, i) = (i, j) ∨
      (allPairs n).getD (eidx i j) (i, i) = (j, i))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (hok : okGraph c strats exc z (bitsOf G) = true) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ c := by
  have hb : ∀ i j, radj (maskOf (bitsOf G)) i j = true ↔ G.Adj i j := by
    intro i j
    rw [radj_maskOf]
    exact bridge G htab i j
  simp only [okGraph, Bool.or_eq_true, List.any_eq_true] at hok
  rcases hok with (⟨ord, -, hv⟩ | ⟨L, -, hv⟩) | hd
  · exact valid_sound hb hcomm hinj _ hv
  · exact valid_sound hb hcomm hinj _ hv
  · exact absurd hG (disc_sound hb z hd)

-- Finite facts

theorem comm6 : ∀ a b : Fin 6, eidx a b = eidx b a := by decide +kernel
theorem inj6 : ∀ a b x y : Fin 6, a ≠ b → x ≠ y → eidx a b = eidx x y →
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by decide +kernel
theorem tab6 : ∀ i j : Fin 6, i ≠ j → (allPairs 6).getD (eidx i j) (i, i) = (i, j) ∨
    (allPairs 6).getD (eidx i j) (i, i) = (j, i) := by decide +kernel
theorem comm4 : ∀ a b : Fin 4, eidx a b = eidx b a := by decide +kernel
theorem inj4 : ∀ a b x y : Fin 4, a ≠ b → x ≠ y → eidx a b = eidx x y →
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by decide +kernel
theorem tab4 : ∀ i j : Fin 4, i ≠ j → (allPairs 4).getD (eidx i j) (i, i) = (i, j) ∨
    (allPairs 4).getD (eidx i j) (i, i) = (j, i) := by decide +kernel
theorem comm2 : ∀ a b : Fin 2, eidx a b = eidx b a := by decide +kernel
theorem inj2 : ∀ a b x y : Fin 2, a ≠ b → x ≠ y → eidx a b = eidx x y →
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by decide +kernel
theorem tab2 : ∀ i j : Fin 2, i ≠ j → (allPairs 2).getD (eidx i j) (i, i) = (i, j) ∨
    (allPairs 2).getD (eidx i j) (i, i) = (j, i) := by decide +kernel

theorem all2 : ∀ b0 : Bool, okGraph 1 strats2 [] 0 [b0] = true := by decide +kernel

theorem all4 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    okGraph 2 strats4 [] 0 [b0, b1, b2, b3, b4, b5] = true := by decide +kernel

theorem chunk00 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk01 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk02 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk03 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk04 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk05 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk06 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk07 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, false, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk08 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk09 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk10 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk11 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk12 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk13 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk14 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk15 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, false, true, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk16 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk17 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk18 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk19 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk20 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk21 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk22 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk23 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, false, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk24 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk25 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk26 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk27 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk28 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk29 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk30 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk31 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [false, true, true, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk32 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk33 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk34 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk35 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk36 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk37 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk38 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk39 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, false, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk40 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk41 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk42 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk43 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk44 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk45 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk46 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk47 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, false, true, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk48 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk49 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk50 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk51 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk52 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk53 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk54 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk55 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, false, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk56 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, false, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk57 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, false, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk58 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, false, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk59 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, false, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk60 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, true, false, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk61 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, true, false, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk62 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, true, true, false, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem chunk63 : ∀ b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0
      [true, true, true, true, true, true, b6, b7, b8, b9, b10, b11, b12, b13, b14] = true := by
  decide +kernel

theorem all6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    okGraph 3 strats6 exc6 0 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] =
      true := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04
  · exact chunk05
  · exact chunk06
  · exact chunk07
  · exact chunk08
  · exact chunk09
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
  · exact chunk40
  · exact chunk41
  · exact chunk42
  · exact chunk43
  · exact chunk44
  · exact chunk45
  · exact chunk46
  · exact chunk47
  · exact chunk48
  · exact chunk49
  · exact chunk50
  · exact chunk51
  · exact chunk52
  · exact chunk53
  · exact chunk54
  · exact chunk55
  · exact chunk56
  · exact chunk57
  · exact chunk58
  · exact chunk59
  · exact chunk60
  · exact chunk61
  · exact chunk62
  · exact chunk63

-- The three cases

theorem gallai2 (G : SimpleGraph (Fin 2)) (hG : G.Connected) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ 1 := by
  classical
  exact gallai_of strats2 [] 0 comm2 inj2 tab2 G hG (all2 _)

theorem gallai4 (G : SimpleGraph (Fin 4)) (hG : G.Connected) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ 2 := by
  classical
  exact gallai_of strats4 [] 0 comm4 inj4 tab4 G hG (all4 _ _ _ _ _ _)

theorem gallai6 (G : SimpleGraph (Fin 6)) (hG : G.Connected) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ 3 := by
  classical
  exact gallai_of strats6 exc6 0 comm6 inj6 tab6 G hG (all6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Q12E583

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R3_H2_R1.H1 := by
  intro n hn G hG hEven _
  interval_cases n
  · exact (hG.nonempty.elim fun x => x.elim0)
  · exact absurd hEven (by decide)
  · obtain ⟨D, h1, h2, h3⟩ := Q12E583.gallai2 G hG
    exact ⟨D, h1, h2, h3.trans (by norm_num)⟩
  · exact absurd hEven (by decide)
  · obtain ⟨D, h1, h2, h3⟩ := Q12E583.gallai4 G hG
    exact ⟨D, h1, h2, h3.trans (by norm_num)⟩
  · exact absurd hEven (by decide)
  · obtain ⟨D, h1, h2, h3⟩ := Q12E583.gallai6 G hG
    exact ⟨D, h1, h2, h3.trans (by norm_num)⟩
