import OMAReductions.R_oeis_a194443_R2
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A194443
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a194433.R1.H2 (note 2398323)
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a194697 (note 2399589)
-- The reference process below uses the A194433 statement by julianibarz,
-- the A194433.R1 frontier by sturdy4days and the no-crossing beam argument
-- in A194433.R1.H1.R1.H1. All the facts needed about it are proved here.
-- The corner projection, two-level arrival recurrence and its cancellation
-- connect the seven counts of A194443 to the actual narrow graph.

namespace FrontSource.Seed

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidate segments proposed from all exposed (degree-1) endpoints of S. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- Stage-1 seed of A194432: cross of 4 unit toothpicks centered at the origin. -/
def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

/-- The A194432 structure of toothpicks and D-toothpicks after stage n. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))

/-- A194433(n): number of toothpicks and D-toothpicks added at stage n. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

end FrontSource.Seed

namespace FrontSource.Slant

open FrontSource.Seed

theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) := by
  intro Canonical
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [Canonical,h]
    · unfold Canonical
      rw [h]
      exact (mk_swap p q).trans h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := by
  intro rot turn
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [turn,h]
    · simp [turn,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @FrontSource.Slant.turn_mk
  exact fun (e : Edge) (he : Canonical e) => by
    let x := e.1
    let y := e.2
    have first : turn e = mkEdge (rot x) (rot y) := rfl
    have second := congrArg (fun z => turn (turn z)) (turn_mk (rot x) (rot y))
    have third := congrArg turn (turn_mk (rot (rot x)) (rot (rot y)))
    have fourth := turn_mk (rot (rot (rot x))) (rot (rot (rot y)))
    exact (congrArg (fun z => turn (turn (turn z))) first).trans
      (second.trans (third.trans (fourth.trans (by simpa only [x,y,rot,neg_neg] using he))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @FrontSource.Slant.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), isDiag (turn e) = isDiag e := by
  intro rot turn
  exact fun (e : Edge) => by
    unfold turn
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    simp [rot,isDiag,and_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @FrontSource.Slant.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  exact fun (S : Finset Edge) (v u : Point) => by
    simp only [neighbors,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hv⟩,hu⟩
      refine ⟨e,he,?_⟩
      split at hu <;> grind
    · rintro ⟨e,he,h|h⟩
      · exact ⟨e,⟨he,Or.inl h.1⟩,by simp [h.1,h.2]⟩
      · exact ⟨e,⟨he,Or.inr h.2⟩,by grind⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  intro Canonical
  exact fun {S : Finset Edge} (canon : ∀ e ∈ S, Canonical e) (v u : Point) => by
    rw [neighbor_iff]
    constructor
    · rintro ⟨e,he,h|h⟩
      · rw [←h.1,←h.2,canon e he]
        exact he
      · rw [mk_swap,←h.1,←h.2,canon e he]
        exact he
    · intro h
      refine ⟨_,h,?_⟩
      rcases mk_cases v u with hh|hh <;> simp [hh]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @FrontSource.Slant.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @FrontSource.Slant.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have rot_inj : Function.Injective rot := @FrontSource.Slant.rot_inj
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (v : Point) => by
    ext u
    let w : Point := (u.2,-u.1)
    have rw' : rot w = u := by simp [w,rot]
    rw [←rw',neighbor_mk canon,←turn_mk,mem_turn hc (mkEdge v w) (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · rintro hm
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      rwa [←rot_inj h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ rawCandidates S ↔
        ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e := by
  exact fun (S : Finset Edge) (e : Edge) => by
    simp only [rawCandidates, Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hh⟩
      split at hh
      · exact ⟨v,hv,by assumption,by simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩
      · simp at hh
    · rintro ⟨v,hv,hd,hh⟩
      exact ⟨v,hv,by simpa only [hd,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @FrontSource.Slant.turn_mk
  have rot_inj : Function.Injective rot := @FrontSource.Slant.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @FrontSource.Slant.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @FrontSource.Slant.dirs_turn
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (loops : ∀ e ∈ S, e.1 ≠ e.2) => by
    intro e he
    obtain ⟨v,hv,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : rot u ∈ neighbors S (rot v) := by
      rw [neighbors_turn hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (rot v)).card = 1 := by
      rw [neighbors_turn hc canon,Finset.card_image_of_injective _ rot_inj,hd]
    have hv' : rot v ∈ vertices S := (vertex_iff _ _).2 ⟨_,hu'⟩
    have huv : v ≠ u := by
      rintro rfl
      obtain ⟨f,hf,h|h⟩ := (neighbor_iff _ _ _).1 hu <;> exact loops f hf (h.1.trans h.2.symm)
    have hdiff : (v.1-u.1,v.2-u.2) ≠ (0,0) := by
      simp only [ne_eq,Prod.ext_iff] at huv ⊢
      grind
    have hh := dirs_turn _ _ hdiff hb
    apply (raw_witness _ _).2
    refine ⟨_,hv',hd',_,hu',rot b,?_,?_⟩
    · convert hh using 2; simp [rot]; omega
    · rw [turn_mk]
      simp [rot,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @FrontSource.Slant.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @FrontSource.Slant.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @FrontSource.Slant.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @FrontSource.Slant.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @FrontSource.Slant.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @FrontSource.Slant.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @FrontSource.Slant.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_unit :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
        (_h : e ∈ rawCandidates S), UnitEdge e := by
  intro UnitEdge
  exact fun {S : Finset Edge} (hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 h
    obtain ⟨f,hf,h⟩ := (neighbor_iff _ _ _).1 hu
    have hf' := hs _ hf
    have hbds : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
      unfold UnitEdge at hf'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have valid : -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 ∧ (b.1 ≠ 0 ∨ b.2 ≠ 0) := by
      by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
        simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega
    rcases mk_cases v (v.1+b.1,v.2+b.2) with hh|hh <;>
      rw [hh] <;> simp only [UnitEdge,ne_eq,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have raw_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @FrontSource.Slant.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @FrontSource.Slant.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @FrontSource.Slant.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @FrontSource.Slant.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @FrontSource.Slant.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants (structureAt n) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @FrontSource.Slant.added_invariants
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,Invariants,Closed]
      rcases n with _|n
      · change Closed initialCross ∧ (∀ e ∈ initialCross, Canonical e) ∧ ∀ e ∈ initialCross, UnitEdge e
        constructor
        · intro e he
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl <;> decide
        constructor <;> intro e he <;>
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he <;>
          rcases he with rfl|rfl|rfl|rfl <;> first | exact canon_mk _ _ | (unfold UnitEdge; decide)
      · obtain ⟨hc,hcan,hu⟩ := ih (n+1) (by omega)
        obtain ⟨hac,hacan,hau⟩ := added_invariants ⟨hc,hcan,hu⟩
        change Invariants (structureAt (n+1) ∪ addedEdges (structureAt (n+1)))
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he|he
          · exact Finset.mem_union_left _ (hc _ he)
          · exact Finset.mem_union_right _ (hac _ he)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hcan e) (hacan e)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hu e) (hau e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_twice :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := by
  intro mirror
  exact fun (b : Bool) (p : Point) => by
    cases b <;> simp [mirror]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := by
  intro mirror mirrored
  exact fun (b : Bool) (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [mirrored,h]
    · simp [mirrored,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := by
  intro Canonical EdgeMapClosed mirror mirrored
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @FrontSource.Slant.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @FrontSource.Slant.mirrored_mk
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (he : Canonical e) => by
    refine ⟨fun h => ?_,hc _⟩
    have hh := hc _ h
    change mirrored b (mkEdge (mirror b e.1) (mirror b e.2)) ∈ S at hh
    rwa [mirrored_mk,mirror_twice,mirror_twice,he] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @FrontSource.Slant.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @FrontSource.Slant.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @FrontSource.Slant.mem_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) (v : Point) => by
    ext u
    let w := mirror b u
    have hw : mirror b w = u := mirror_twice b u
    rw [←hw,neighbor_mk canon,←mirrored_mk,mem_mirrored hc _ (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp h
      have h' := congrArg (mirror b) hh
      rw [mirror_twice,mirror_twice] at h'
      rwa [←h']

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := by
  intro mirror
  exact fun (t : Bool) (d b : Point) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    cases t <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [mirror,branchDirs] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @FrontSource.Slant.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @FrontSource.Slant.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @FrontSource.Slant.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @FrontSource.Slant.dirs_mirror
  exact fun {t : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror t) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    intro e he
    obtain ⟨v,_,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : mirror t u ∈ neighbors S (mirror t v) := by
      rw [neighbors_mirror hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (mirror t v)).card = 1 := by
      rw [neighbors_mirror hc canon,Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice t)),hd]
    have hh := dirs_mirror t _ _ hb
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hu'⟩,hd',_,hu',mirror t b,?_,?_⟩
    · cases t <;> convert hh using 2 <;> simp [mirror] <;> omega
    · change _ = mirrored t _
      rw [mirrored_mk]
      cases t <;> simp [mirror,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := by
  intro mirror mirrored
  exact fun (b : Bool) (e : Edge) => by
    unfold mirrored
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [mirror,isDiag]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := by
  intro mirror mirrored
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @FrontSource.Slant.mirrored_mk
  exact fun (b : Bool) (e : Edge) => by
    change mirrored b (mkEdge _ _) = oppDiag (mkEdge (mirror b e.1) (mirror b e.2))
    rw [mirrored_mk,opp_mk]
    cases b <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @FrontSource.Slant.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @FrontSource.Slant.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @FrontSource.Slant.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @FrontSource.Slant.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @FrontSource.Slant.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @FrontSource.Slant.opp_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    have hr := raw_mirror hc canon
    have hf : EdgeMapClosed (mirror b) (freeCandidates S) := by
      intro e he
      obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
      change mirrored b e ∈ freeCandidates S
      refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
      · exact fun h => hn ((mem_mirrored hc _ (raw_canon he)).1 h)
      · rwa [diag_mirrored,←opp_mirrored,mem_mirrored hc (oppDiag e) (canon_mk _ _)]
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change mirrored b e ∈ addedEdges S
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rwa [diag_mirrored,←opp_mirrored,mem_mirrored hf (oppDiag e) (canon_mk _ _)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := by
  intro EdgeMapClosed mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @FrontSource.Slant.added_mirror
  exact fun (b : Bool) (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,EdgeMapClosed]
      rcases n with _|n
      · change EdgeMapClosed (mirror b) initialCross
        intro e he
        simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> cases b <;> decide
      · have hc := ih (n+1) (by omega)
        have can := (structure_invariants (n+1)).2.1
        intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (hc _ he)
        · exact Finset.mem_union_right _ (added_mirror hc can _ he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
  intro UnitEdge
  exact fun {S : Finset Edge} (h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (hv : u ∈ neighbors S v) => by
    obtain ⟨e,he,hp⟩ := (neighbor_iff _ _ _).1 hv
    have hh := h _ he
    unfold UnitEdge at hh
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 := by
  exact fun {v u b : Point}
      (lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
      simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bound_next :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := by
  intro peak FrontBound
  exact fun {n : ℕ} {v u b : Point} (hv : FrontBound n v u)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (width : b.1 ≤ 1) => by
    obtain ⟨lim,front⟩ := hv
    unfold FrontBound
    simp only [Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,fun eq => ?_⟩
    have f : v.1 = n := by omega
    have bx : b.1 = 1 := by omega
    obtain ⟨hy,par,ux,shape,tip⟩ := front f
    have dx : v.1-u.1=1 := by omega
    split at shape
    next ev =>
      simp [branchDirs,dx,shape] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega
    next ev =>
      have ny : v.2-u.2 ≠ 0 := by omega
      simp [branchDirs,dx,ny] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := by
  intro peak FrontBound
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @FrontSource.Slant.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @FrontSource.Slant.bound_next
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,neighbors]
      rcases n with _|n
      · intro p q h
        obtain ⟨e,he,h⟩ := (neighbor_iff _ _ _).1 h
        simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold FrontBound peak <;> decide
      · let t := n+1
        have hold := ih t (by dsimp [t]; omega)
        intro p q h
        obtain ⟨e,he,hpair⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he|he
        · have hbefore := hold p q ((neighbor_iff _ _ _).2 ⟨_,he,hpair⟩)
          refine ⟨by have := hbefore.1; dsimp [t] at *; omega,?_⟩
          intro eq
          have := hbefore.1
          dsimp [t] at *
          omega
        · obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have hv := hold v u hu
          have wh := (direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) hb).2.1
          let z : Point := (v.1+b.1,v.2+b.2)
          have hz : FrontBound (t+1) z v := bound_next hv hb wh
          have hvz : FrontBound (t+1) v z := by
            have hl := hv.1
            constructor <;> dsimp [t] at * <;> omega
          rcases mk_cases v z with hh|hh <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at hpair <;>
            rw [hh] at hpair <;> rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hvz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := by
  intro peak
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @FrontSource.Slant.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := by
  intro peak frontPoint frontPrev
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @FrontSource.Slant.bounds_at
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n) => by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hh := ((bounds_at n _ _ h).2 rfl)
      exact Prod.ext hh.2.2.1 (hh.2.2.2.2 rfl)
    · rintro rfl
      exact (neighbor_mk (structure_invariants n).2.1 _ _).2 hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_from_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := by
  intro peak frontPoint frontPrev
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @FrontSource.Slant.tip_neighbors
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)) => by
    have hq := tip_neighbors hp
    have hn : frontPrev n ∈ neighbors (structureAt n) (frontPoint n) := by simp [hq]
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hn⟩,by simp [hq],_,hn,_,?_,rfl⟩
    simpa [frontPoint,frontPrev] using hb

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem edge_absent :
    ∀ {n : ℕ} {p q : Point} (_h : q ∉ vertices (structureAt n)), mkEdge p q ∉ structureAt n := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_absent :
    ∀ {S : Finset Edge} {p q : Point} (_hp : p ∉ vertices S) (_hq : q ∉ vertices S), mkEdge p q ∉ rawCandidates S := by
  exact fun {S : Finset Edge} {p q : Point} (hp : p ∉ vertices S) (hq : q ∉ vertices S) => by
    intro he
    obtain ⟨v,hv,_,_,_,b,_,eq⟩ := (raw_witness _ _).1 he
    rcases in_mk_edge eq with hh|hh
    · exact hp (hh.1 ▸ hv)
    · exact hq (hh.1 ▸ hv)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @FrontSource.Slant.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (odd : n%2 ≠ 0) (s : ℤ) (hs : s=1 ∨ s= -1) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s)
    have hb : (1,s) ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have he : peak n - ((n:ℤ)-1)/2 = 0 := by unfold peak; omega
      simpa [branchDirs,he] using hs
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hb
    have right (y : ℤ) : ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
      intro h
      have hx := (vertex_bound h).1
      dsimp at hx
      omega
    have across : ((n:ℤ),peak n+s) ∉ vertices (structureAt n) := by
      intro h
      have hx := ((vertex_bound h).2 rfl).2
      dsimp only at hx
      omega
    have id : oppDiag e = mkEdge ((n:ℤ),peak n+s) ((n:ℤ)+1,peak n) := opp_mk _ _
    have hfree : e ∈ freeCandidates (structureAt n) := by
      refine Finset.mem_filter.mpr ⟨hr,edge_absent (right _),?_⟩
      rintro ⟨_,ho⟩
      rw [id] at ho
      exact edge_absent (right _) ho
    refine Finset.mem_filter.mpr ⟨hfree,?_⟩
    rintro ⟨_,ho⟩
    change oppDiag e ∈ freeCandidates (structureAt n) at ho
    rw [id] at ho
    exact raw_absent across (right _) (Finset.mem_filter.mp ho).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem axial_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @FrontSource.Slant.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (even : n%2 = 0) (b : Point) (hb : b=(1,0) ∨ b=(0,1)) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2)
    have hd : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have ho : peak n - ((n:ℤ)-1)/2 = 1 := by unfold peak; omega
      simpa [branchDirs,ho] using hb
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hd
    have dn : isDiag e = false := by
      dsimp only [e]
      rw [diag_mk]
      rcases hb with rfl|rfl <;> simp [frontPoint]
    have noVertex : ((n:ℤ)+b.1,peak n+b.2) ∉ vertices (structureAt n) := by
      intro h
      have lim := vertex_bound h
      rcases hb with rfl|rfl <;> simp at lim
    have hf : e ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨hr,edge_absent noVertex,by simp [dn]⟩
    change e ∈ addedEdges (structureAt n)
    exact Finset.mem_filter.mpr ⟨hf,by simp [dn]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := by
  intro peak frontPoint frontPrev
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @FrontSource.Slant.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @FrontSource.Slant.axial_tip
  exact fun (n : ℕ) (hn : 1 ≤ n) => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ t =>
        have h0 := ih (by omega)
        let m := t+1
        change mkEdge (frontPoint (m+1)) (frontPrev (m+1)) ∈ structureAt m ∪ addedEdges (structureAt m)
        apply Finset.mem_union_right
        rw [mk_swap]
        have hprev : frontPrev (m+1) = frontPoint m := by
          apply Prod.ext <;> simp [frontPrev, frontPoint, peak]
        rw [hprev]
        by_cases he : m%2 ≠ 0
        · convert diagonal_tip h0 he 1 (Or.inl rfl) using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega
        · have hh := axial_tip h0 (by omega) (1,0) (Or.inl rfl)
          convert hh using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_dirs :
    ∀ {n : ℕ} {z d : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)), (1,d) ∈ branchDirs ((n:ℤ)-u.1,z-u.2) ↔
          (if n%2=0 then d=0 else d= -1 ∨ d=1) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @FrontSource.Slant.bounds_at
  exact fun {n : ℕ} {z d : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)) => by
    have h := ((bounds_at n _ _ hu).2 rfl)
    obtain ⟨_,_,ux,shape,_⟩ := h
    dsimp only at ux shape
    have dx : (n:ℤ)-u.1=1 := by omega
    rw [dx]
    split at shape
    next odd =>
      have dy : z-u.2 = 0 := by omega
      simp [branchDirs,dy,odd,or_comm]
    next even =>
      have dy : z-u.2 ≠ 0 := by omega
      have ev : n%2=0 := by omega
      simp [branchDirs,dy,ev]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem right_absent :
    ∀ (n : ℕ) (y : ℤ), ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  exact fun (n : ℕ) (y : ℤ) => by
    intro h
    have ht := (vertex_bound h).1
    dsimp only at ht
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := by
  intro ColumnLeaf
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  exact fun {n : ℕ} {z y : ℤ} (leaf : ColumnLeaf n z)
      (step : if n%2=0 then y=z else y=z-1 ∨ y=z+1) => by
    let e := mkEdge ((n:ℤ),z) ((n:ℤ)+1,y)
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) ((n:ℤ),z) := by simp [only]
    have hv : ((n:ℤ),z) ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hd := (column_dirs (d := y-z) hu).2 (by by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at step ⊢ <;> omega)
    have raw : e ∈ rawCandidates (structureAt n) := by
      apply (raw_witness _ _).2
      exact ⟨_,hv,leaf,u,hu,(1,y-z),hd,by simp [e]⟩
    have other : oppDiag e = mkEdge ((n:ℤ),y) ((n:ℤ)+1,z) := opp_mk _ _
    have free : e ∈ freeCandidates (structureAt n) := by
      apply Finset.mem_filter.mpr
      refine ⟨raw,edge_absent (right_absent n y),?_⟩
      rintro ⟨_, h⟩
      exact edge_absent (right_absent n z) (other ▸ h)
    change e ∈ addedEdges (structureAt n)
    apply Finset.mem_filter.mpr
    refine ⟨free,?_⟩
    rintro ⟨diag, h⟩
    rw [other] at h
    have different : z ≠ y := by simpa [e,diag_mk] using diag
    have across : ((n:ℤ),y) ∉ vertices (structureAt n) := by
      intro hy
      have hz' := ((vertex_bound hv).2 rfl).2
      have hy' := ((vertex_bound hy).2 rfl).2
      dsimp only at hz' hy'
      split at step <;> omega
    exact raw_absent across (right_absent n z) (Finset.mem_filter.mp h).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := by
  intro ColumnLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @FrontSource.Slant.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @FrontSource.Slant.outgoing_column_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (y : ℤ) (v : Point) => by
    rw [neighbor_mk (structure_invariants _).2.1, mk_swap, structure_next hn, Finset.mem_union]
    constructor
    · rintro (old | new)
      · exact False.elim (edge_absent (right_absent n y) old)
      obtain ⟨s, hs, leaf, u, hu, b, dir, eq⟩ := (raw_witness _ _).1 (added_raw new)
      have bound := (vertex_bound hs).1
      have width := (direction_bounds (unit_neighbor (structure_invariants n).2.2 hu) dir).2.1
      rcases in_mk_edge eq with ⟨rfl, target⟩ | ⟨bad, _⟩
      · have tx := congrArg Prod.fst target
        have ty := congrArg Prod.snd target
        dsimp only at tx ty
        have sx : s.1=(n:ℤ) := by omega
        have bx : b.1=1 := by omega
        refine ⟨s.2, Prod.ext sx rfl, ?_, ?_⟩
        · change (neighbors (structureAt n) ((n:ℤ),s.2)).card = 1
          rwa [← sx]
        · have dir' : (1,b.2) ∈ branchDirs ((n:ℤ)-u.1,s.2-u.2) := by rwa [← sx, ← bx]
          have hu' : u ∈ neighbors (structureAt n) ((n:ℤ),s.2) := by rwa [← sx]
          have d := (column_dirs hu').1 dir'
          by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at d ⊢ <;> omega
      · rw [bad] at hs
        exact False.elim (right_absent n y hs)
    · rintro ⟨z,rfl,leaf,step⟩
      exact Or.inr (outgoing_column_added leaf step)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := by
  intro bit
  exact fun (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) := by
  exact fun (f : ℕ → ℤ → ZMod 2)
      (step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
      (j t : ℕ) (y : ℤ) => by
    induction j generalizing t y with
    | zero => simpa using step t y
    | succ j ih =>
      have time : t+2^(j+1) = (t+2^j)+2^j := by rw [pow_succ]; omega
      rw [time, ih, ih, ih]
      have left : y-(2:ℤ)^j-2^j = y-2^(j+1) := by ring
      have right : y+(2:ℤ)^j+2^j = y+2^(j+1) := by ring
      rw [left, right, sub_add_cancel, add_sub_cancel_right]
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination f t y * two

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_at_power :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := by
  intro bit
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @FrontSource.Slant.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @FrontSource.Slant.bit_succ
  exact fun (j : ℕ) (y : ℤ) => by
    have h := power_step bit bit_succ j 0 y
    simp only [zero_add, bit_zero] at h
    have positive : (0 : ℤ) < 2^j := pow_pos (by decide) _
    rw [h]
    split_ifs <;> first | decide | omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ_ne_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
          (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => by
    have law : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
    exact law _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_next :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
          (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := by
  intro ColumnLeaf ColumnNeighborLaw
  exact fun {n : ℕ} (law : ColumnNeighborLaw n) (y : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) ((n:ℤ)+1,y)
    change N.card = 1 ↔ _
    by_cases even : n%2 = 0
    · rw [if_pos even]
      have mem (v : Point) : v ∈ N ↔ v = ((n:ℤ),y) ∧ ColumnLeaf n y := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp [even]
      by_cases l : ColumnLeaf n y
      · have e : N = {((n:ℤ),y)} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]
    · rw [if_neg even]
      let a : Point := (n,y-1)
      let b : Point := (n,y+1)
      have distinct : a ≠ b := by
        intro h
        have hh := congrArg Prod.snd h
        dsimp [a,b] at hh
        omega
      have mem (v : Point) : v ∈ N ↔
          (v=a ∧ ColumnLeaf n (y-1)) ∨ (v=b ∧ ColumnLeaf n (y+1)) := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp only [even, if_false]
        constructor
        · rintro ⟨z,rfl,l,h|h⟩
          · have zz : z = y+1 := by omega
            exact Or.inr ⟨by rw [zz],zz ▸ l⟩
          · have zz : z = y-1 := by omega
            exact Or.inl ⟨by rw [zz],zz ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨y-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨y+1,rfl,l,Or.inl (by omega)⟩
      have e : N = (if ColumnLeaf n (y-1) then {a} else ∅) ∪
          (if ColumnLeaf n (y+1) then {b} else ∅) := by
        ext v
        by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;> simp [mem,l,r]
      rw [e]
      by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;>
        simp [l,r,Xor,distinct]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_one :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := by
  intro ColumnLeaf
  exact fun (y : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro leaf
      change (neighbors (structureAt 1) (1,y)).card=1 at leaf
      have ne : (neighbors (structureAt 1) (1,y)).Nonempty := Finset.card_pos.mp (by omega)
      have v := (vertex_iff (structureAt 1) (1,y)).2 ne
      rw [vertices_one] at v
      simpa using v
    · rintro rfl
      unfold ColumnLeaf
      decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := by
  intro ColumnLeaf bit ColumnNeighborLaw
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @FrontSource.Slant.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @FrontSource.Slant.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @FrontSource.Slant.columnLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base => intro y; simp [columnLeaf_one,bit]
    | succ n hn ih =>
      intro y
      rw [columnLeaf_next (laws n hn)]
      by_cases h : n % 2 = 0
      · rw [if_pos h,show (n+1)/2=n/2 by omega,ih]
      · rw [if_neg h,show (n+1)/2=n/2+1 by omega,bit_succ_ne_zero]
        simp only [Xor,ih,not_not]
        tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
        {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf ColumnNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @FrontSource.Slant.bit_at_power
  have columnLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := @FrontSource.Slant.columnLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have positive : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    rw [columnLeaf_iff_bit laws positive, pow_succ, Nat.mul_div_cancel _ (by decide : 0<2),
      bit_at_power]
    change (if y = -(2:ℤ)^j ∨ y = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outer_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf
  let ColumnNeighborLaw (n : ℕ) : Prop :=
    ∀ (y : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
  have column_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := @FrontSource.Slant.column_neighbors
  have columnLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @FrontSource.Slant.columnLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => columnLeaf_dyadic (fun _ hn => column_neighbors hn) hk y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := by
  intro Proposes
  exact fun {S v e} (h : Proposes S v e) => by
    obtain ⟨hh,u,hu,b,hb,h⟩ := h
    exact (raw_witness _ _).2 ⟨v,(vertex_iff _ _).2 ⟨u,hu⟩,hh,u,hu,b,hb,h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := by
  intro Proposes
  exact fun {S e} (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,hf⟩ := (raw_witness _ _).1 h
    exact ⟨v,hf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem local_turn :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
        color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := by
  intro UnitEdge color nextColor
  exact fun {v u b : Point} (hv : UnitEdge (mkEdge v u))
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 ∧ v ≠ u := by
      rcases mk_cases v u with he|he <;> rw [he] at hv <;>
        simp only [UnitEdge,ne_eq,Prod.ext_iff] at hv ⊢ <;> omega
    rw [diag_mk,diag_mk]
    by_cases hx : v.1 = u.1 <;> by_cases hy : v.2 = u.2 <;>
      simp_all [branchDirs,sub_eq_zero] <;> rcases hb with rfl|rfl <;>
      simp_all [color,nextColor,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_origin :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
          color v = c ∧ color z = nextColor t c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @FrontSource.Slant.local_turn
  exact fun {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (prop : Proposes S v e) (he : e ∈ freeCandidates S) => by
    have fresh := age v e prop he
    obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
    obtain ⟨ht,hc⟩ := prof v fresh u hu
    have hu' := (neighbor_mk inv.2.1 v u).1 hu
    have turn := local_turn (inv.2.2 _ hu') hb
    rw [ht,hc] at turn
    exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_source_color :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @FrontSource.Slant.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @FrontSource.Slant.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := by
  intro UnitEdge color
  exact fun {e : Edge} (unit : UnitEdge e) (diag : isDiag e = true) => by
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag
    unfold UnitEdge at unit
    unfold oppDiag
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with h|h <;>
      rw [h] <;> dsimp [color] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_eq_added :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @FrontSource.Slant.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @FrontSource.Slant.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @FrontSource.Slant.opposite_changes_color
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    ext e
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    intro he
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rintro ⟨hd,hcross⟩
    have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
    have hc := diag_source_color inv age prof he hd
    have hc' := diag_source_color inv age prof hcross (opposite_is_diagonal hd)
    exact opposite_changes_color hu hd (hc'.trans hc.symm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_profile :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @FrontSource.Slant.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @FrontSource.Slant.free_origin
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    intro p hp q hq
    obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
    have hfree := (Finset.mem_filter.mp he).1
    obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
    obtain ⟨z,rfl,hv,ht,_,hz⟩ := free_origin inv age prof hv hfree
    rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
      | exact False.elim (hp hv)
      | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @FrontSource.Slant.raw_of_proposes
  exact fun {S : Finset Edge} (accepted : addedEdges S = freeCandidates S) => by
    intro v e proposal free old
    have inStep : S ⊆ step S := Finset.subset_union_left
    have inclusion : neighbors S v ⊆ neighbors (step S) v := by
      intro u hu
      obtain ⟨f, hf, ends⟩ := (neighbor_iff S v u).1 hu
      exact (neighbor_iff (step S) v u).2 ⟨f, inStep hf, ends⟩
    have positive := Finset.card_pos.mpr ((vertex_iff S v).1 old)
    have eqNeighbors : neighbors S v = neighbors (step S) v :=
      Finset.eq_of_subset_of_card_le inclusion (proposal.1 ▸ positive)
    have earlier : Proposes S v e := by
      unfold Proposes at proposal ⊢
      rwa [eqNeighbors]
    obtain ⟨_, absent, clear⟩ := Finset.mem_filter.mp free
    have wasFree : e ∈ freeCandidates S := by
      exact Finset.mem_filter.mpr ⟨raw_of_proposes earlier, fun h => absent (inStep h),
        fun h => clear ⟨h.1, inStep h.2⟩⟩
    exact absent (Finset.mem_union_right S (accepted.symm ▸ wasFree))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seed_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    Profile (structureAt 2) (structureAt 1) true 1 := by
  intro color Profile
  exact by
    have check : ∀ v ∈ vertices (structureAt 2) \ vertices (structureAt 1),
        ∀ u ∈ neighbors (structureAt 2) v,
          isDiag (mkEdge v u) = true ∧ color v = 1 := by decide +kernel
    intro v fresh u hu
    have seen := (vertex_iff (structureAt 2) v).2 ⟨u, hu⟩
    exact check v (Finset.mem_sdiff.mpr ⟨seen, fresh⟩) u hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_color_formula :
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
          ((((n + 2) / 2 : ℕ) : ℤ) % 2) := by
  intro nextColor
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · simp only [nextColor, he, decide_true, if_true]
      omega
    · simp only [nextColor, he, decide_false, Bool.false_eq_true, if_false]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stages_from_two :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
        Profile (structureAt (k + 2)) (structureAt (k + 1))
          (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Proposes AllFreeFresh Profile
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @FrontSource.Slant.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @FrontSource.Slant.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @FrontSource.Slant.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @FrontSource.Slant.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.next_color_formula
  exact fun (k : ℕ) => by
    induction k with
    | zero =>
      exact ⟨fresh_step (S := structureAt 1) (by decide +kernel), seed_profile⟩
    | succ k ih =>
      have inv := structure_invariants (k + 2)
      have profile := next_profile inv ih.1 ih.2
      rw [next_orientation, next_color_formula] at profile
      exact ⟨fresh_step (free_eq_added inv ih.1 ih.2), profile⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := by
  intro Proposes AllFreeFresh
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
          ((((n + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Profile
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem no_same_stage_cross :
    ∀ (n : ℕ), addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @FrontSource.Slant.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @FrontSource.Slant.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem anchored_mk_injective :
    ∀ (v : Point), Function.Injective (mkEdge v) := by
  exact fun (v : Point) => by
    intro x y h
    rcases mk_cases v x with hx|hx <;> rcases mk_cases v y with hy|hy <;>
      rw [hx,hy] at h <;> simp only [Prod.mk.injEq] at h <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_card :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
        (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hd : (neighbors S v).card = 1)
      (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd
    obtain ⟨dx, dy⟩ := diag u (by simp [hu])
    have different : mkEdge v (v.1 + (v.1-u.1),v.2) ≠ mkEdge v (v.1,v.2 + (v.2-u.2)) := by
      intro eq
      have h := congrArg Prod.fst (anchored_mk_injective v eq)
      dsimp only at h
      omega
    simp [leafBranches, hu, branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy, different]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_added :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
        (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hv : v ∈ vertices S)
      (hd : (neighbors S v).card = 1) (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    intro e he
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at he
    obtain ⟨u,hu,b,hb,rfl⟩ := he
    have raw := (raw_witness _ _).2 ⟨v,hv,hd,u,hu,b,hb,rfl⟩
    obtain ⟨dx,dy⟩ := diag u hu
    have axis : v.1 = v.1 + b.1 ∨ v.2 = v.2 + b.2 := by
      simp [branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy] at hb
      rcases hb with rfl|rfl <;> simp
    have fresh : mkEdge v (v.1 + b.1,v.2 + b.2) ∉ S := by
      intro existing
      have next : (v.1 + b.1,v.2 + b.2) ∈ neighbors S v := by
        apply (neighbor_iff _ _ _).2
        refine ⟨_,existing,?_⟩
        rcases mk_cases v (v.1 + b.1,v.2 + b.2) with h|h <;> simp [h]
      exact axis.elim (diag _ next).1 (diag _ next).2
    have axial : isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = false := by
      rw [diag_mk]
      rcases axis with h|h <;> simp [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨raw, fresh, by simp [axial]⟩, by simp [axial]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_freshLeaves :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := by
  intro freshLeaves
  exact fun {S old : Finset Edge} {v : Point} => by
    simp [freshLeaves, and_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem incoming_diagonal :
    ∀ {v u : Point} (_hd : isDiag (mkEdge v u) = true), v.1 ≠ u.1 ∧ v.2 ≠ u.2 := by
  exact fun {v u : Point} (hd : isDiag (mkEdge v u) = true) => by
    rcases mk_cases v u with h|h <;> simpa [h, isDiag, ne_comm] using hd

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
        {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := by
  intro UnitEdge color
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @FrontSource.Slant.unit_neighbor
  exact fun {S : Finset Edge} (unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (hu : u ∈ neighbors S v) (hd : isDiag (mkEdge v u) = true)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim := unit_neighbor unit hu
    obtain ⟨hx,hy⟩ := incoming_diagonal hd
    have dx : v.1-u.1 ≠ 0 := by omega
    have dy : v.2-u.2 ≠ 0 := by omega
    simp [branchDirs,dx,dy] at hb
    rcases hb with rfl|rfl <;> unfold color <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_witness :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
          mkEdge v (v.1+b.1,v.2+b.2) = e := by
  intro leafBranches
  exact fun (S : Finset Edge) (v : Point) (e : Edge) => by
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_branches_pairwise_disjoint :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := by
  intro UnitEdge color Profile leafBranches freshLeaves
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have branch_changes_color : ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := @FrontSource.Slant.branch_changes_color
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @FrontSource.Slant.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (phase : Profile S old true c) => by
    intro v hfv w hfw vw
    apply Finset.disjoint_left.mpr
    intro e ev ew
    obtain ⟨u,hu,b,hb,eb⟩ := (branch_witness _ _ _).mp ev
    obtain ⟨t,ht,d,_,ed⟩ := (branch_witness _ _ _).mp ew
    obtain ⟨hd,hvcolor⟩ := phase v (mem_freshLeaves.mp hfv).2.1 u hu
    have hwcolor := (phase w (mem_freshLeaves.mp hfw).2.1 t ht).2
    have flip := branch_changes_color unit hu hd hb
    rcases in_mk_edge (eb.trans ed.symm) with eq|eq
    · exact vw eq.1
    · exact flip (by rw [eq.2, hvcolor, hwcolor])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_eq_fresh_branches :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := by
  intro color Proposes AllFreeFresh Profile leafBranches freshLeaves
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @FrontSource.Slant.exists_proposes
  have leafBranches_added : ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
      (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := @FrontSource.Slant.leafBranches_added
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @FrontSource.Slant.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    ext e
    constructor
    · intro he
      have hf : e ∈ freeCandidates S := (Finset.mem_filter.mp he).1
      obtain ⟨v,prop⟩ := exists_proposes (added_raw he)
      have hv := sources v e prop hf
      obtain ⟨degree,h⟩ := prop
      have witness := h
      obtain ⟨u,hu,_⟩ := witness
      exact Finset.mem_biUnion.mpr ⟨v,mem_freshLeaves.mpr
        ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,hv,degree⟩,(branch_witness _ _ _).mpr h⟩
    · intro he
      obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp he
      obtain ⟨vertex,new,degree⟩ := mem_freshLeaves.mp hv
      exact leafBranches_added vertex degree (fun u hu => incoming_diagonal (phase v new u hu).1) h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_card_of_diagonal_profile :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := by
  intro UnitEdge color Proposes AllFreeFresh Profile freshLeaves
  let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
    (neighbors S v).biUnion fun u ↦
      (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
  have leafBranches_card : ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
      (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := @FrontSource.Slant.leafBranches_card
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have fresh_branches_pairwise_disjoint : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := @FrontSource.Slant.fresh_branches_pairwise_disjoint
  have added_eq_fresh_branches : ∀ {S old : Finset Edge} {c : ℤ}
      (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := @FrontSource.Slant.added_eq_fresh_branches
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    rw [added_eq_fresh_branches sources phase, Finset.card_biUnion (fresh_branches_pairwise_disjoint unit phase)]
    calc
      _ = ∑ _v ∈ freshLeaves S old, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨_,new,degree⟩ := mem_freshLeaves.mp hv
        exact leafBranches_card degree (fun u hu => incoming_diagonal (phase v new u hu).1)
      _ = _ := by simp [Nat.mul_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_count_of_diagonal_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := by
  intro color Proposes AllFreeFresh Profile freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have added_card_of_diagonal_profile : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := @FrontSource.Slant.added_card_of_diagonal_profile
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have ha : a (n+1) = (addedEdges (structureAt n)).card := by
      cases n with
      | zero => omega
      | succ n => rfl
    exact ha.trans (added_card_of_diagonal_profile (structure_invariants n).2.2 sources phase)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro rot
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @FrontSource.Slant.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @FrontSource.Slant.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @FrontSource.Slant.stage_reflection
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot freshLeaves
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @FrontSource.Slant.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @FrontSource.Slant.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have vertex_rot : ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @FrontSource.Slant.vertex_rot
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_rot n v).mpr hv,fun h => old ((vertex_rot _ v).mp h),?_⟩
    rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
      Finset.card_image_of_injective _ rot_inj, degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro mirror freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @FrontSource.Slant.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @FrontSource.Slant.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @FrontSource.Slant.stage_reflection
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have vertex_mirror : ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @FrontSource.Slant.vertex_mirror
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_mirror n v).mpr hv,fun h => old ((vertex_mirror _ v).mp h),?_⟩
    rw [neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice true)), degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_subset :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @FrontSource.Slant.vertex_bound
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @FrontSource.Slant.tip_neighbors
  have peak_link : ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := @FrontSource.Slant.peak_link
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @FrontSource.Slant.mem_freshLeaves
  have fresh_rot : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @FrontSource.Slant.fresh_rot
  have fresh_mirror : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @FrontSource.Slant.fresh_mirror
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    have hg := tip_neighbors (peak_link n (by omega))
    have hv : frontPoint n ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
      refine mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨frontPrev n, by simp [hg]⟩,?_,by simp [hg]⟩
      intro old
      have bound := (vertex_bound old).1
      dsimp [frontPoint] at bound
      omega
    have hw := fresh_mirror n hv
    intro p hp
    simp only [frontierTips, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      repeat first | exact hv | exact hw | apply fresh_rot n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_card :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    simp only [frontierTips,frontPoint,peak,rot,mirror,neg_neg]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem sixteen_iff_fresh_tips :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := by
  intro rot mirror peak frontPoint color Proposes AllFreeFresh Profile freshLeaves frontierTips
  have stage_count_of_diagonal_profile : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := @FrontSource.Slant.stage_count_of_diagonal_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @FrontSource.Slant.frontierTips_subset
  have frontierTips_card : ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := @FrontSource.Slant.frontierTips_card
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have cnt := stage_count_of_diagonal_profile hn sources phase
    have tips := frontierTips_card n hn
    constructor
    · intro eq
      exact (Finset.eq_of_subset_of_card_le (frontierTips_subset n hn) (by omega)).symm
    · intro eq
      rw [eq,tips] at cnt
      exact cnt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_iff_no_other_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (k : ℕ) (_hk : 1 ≤ k), a (2^k+1) = 16 ↔
          freshLeaves (structureAt (2^k)) (structureAt (2^k-1)) ⊆ frontierTips (2^k) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @FrontSource.Slant.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.stage_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @FrontSource.Slant.frontierTips_subset
  have sixteen_iff_fresh_tips : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := @FrontSource.Slant.sixteen_iff_fresh_tips
  exact fun (k : ℕ) (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : 2 ≤ (2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
    have he : (2:ℕ)^(j+1) % 2 = 0 := by simp [pow_succ]
    have phase := stage_profile _ hn
    simp only [he, decide_true] at phase
    rw [sixteen_iff_fresh_tips hn (stage_age _ hn) phase]
    exact ⟨fun eq => eq.le, fun h => Finset.Subset.antisymm h (frontierTips_subset _ hn)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_coordinates :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
          ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
          ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (x y : ℤ) => by
    simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_peak :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := by
  intro peak
  exact fun {k : ℕ} (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [peak,pow_succ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_boundary_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
        (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := by
  intro rot mirror peak frontPoint frontierTips
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
    (neighbors (structureAt n) ((n:ℤ),y)).card = 1
  have rot_inj : Function.Injective rot := @FrontSource.Slant.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @FrontSource.Slant.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have outer_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @FrontSource.Slant.outer_dyadic
  have frontierTips_coordinates : ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
        ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
        ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := @FrontSource.Slant.frontierTips_coordinates
  have dyadic_peak : ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := @FrontSource.Slant.dyadic_peak
  exact fun {k : ℕ} (hk : 1≤k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)) => by
    let n : ℕ := 2^k
    let degreeOne (a b : ℤ) := (neighbors (structureAt n) (a,b)).card=1
    have turnOne {a b : ℤ} (h : degreeOne a b) : degreeOne (-b) a := by
      change (neighbors (structureAt n) (rot (a,b))).card=1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj]
      exact h
    have right {a b : ℤ} (ha : a=(n:ℤ)) (deg : degreeOne a b) :
        b=peak n ∨ b= -peak n := by
      subst a
      have h := (outer_dyadic hk b).mp deg
      rw [← dyadic_peak hk] at h
      exact h.symm
    apply (frontierTips_coordinates n x y).mpr
    have h : degreeOne x y := degree
    rcases face with hx|hx|hy|hy
    · exact Or.inl ⟨Or.inl hx, right hx h⟩
    · have q := right (by omega : -x=(n:ℤ)) (turnOne (turnOne h))
      exact Or.inl ⟨Or.inr hx, by rcases q with q|q <;> omega⟩
    · have h3 := turnOne (turnOne (turnOne h))
      have q := right (by rw [neg_neg]; exact hy : - -y=(n:ℤ)) h3
      exact Or.inr ⟨Or.inl hy, by rcases q with q|q <;> omega⟩
    · exact Or.inr ⟨Or.inr hy, right (by omega : -y=(n:ℤ)) (turnOne h)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem birth_neighbor_iff :
    let obstructed (S : Finset Edge) (e : Edge) : Prop :=
      isDiag e = true ∧ oppDiag e ∈ S
    ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
        (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
        mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := by
  intro obstructed
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  exact fun {m : ℕ} (hm : 1 ≤ m) {w : Point} (absent : w ∉ vertices (structureAt m))
      (u : Point) => by
    have ne : mkEdge w u ∉ structureAt m := by rw [mk_swap]; exact edge_absent absent
    rw [neighbor_mk (structure_invariants _).2.1, structure_next hm, Finset.mem_union,
      or_iff_right ne, no_same_stage_cross]
    simp [freeCandidates,obstructed,ne]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := by
  intro slantHeight
  exact fun (n : ℕ) => by
    unfold slantHeight
    push_cast
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_lt_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := by
  intro slantHeight
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @FrontSource.Slant.slantHeight_succ
  exact fun (n : ℕ) => by
    rw [slantHeight_succ]
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem inherited :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := by
  intro slantHeight SlantAt
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @FrontSource.Slant.slantHeight_lt_succ
  exact fun {n : ℕ} {v u : Point} (below : v.1 + v.2 ≤ slantHeight n) => by
    have strict := below.trans_lt (slantHeight_lt_succ n)
    exact ⟨strict.le, fun e => (strict.ne e).elim⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem moving :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
        (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := by
  intro slantHeight SlantAt
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @FrontSource.Slant.slantHeight_succ
  exact fun {n : ℕ} {v b : Point} (below : v.1 + v.2 ≤ slantHeight n)
      (dx : b.1 ≤ 1) (dy : b.2 ≤ 1) (axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0) => by
    unfold SlantAt
    rw [slantHeight_succ]
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp only [even, odd, if_pos, if_false, add_sub_cancel_left]
      rcases axis even with h | h <;> omega
    · have even' : (n + 1) % 2 = 0 := by omega
      simp only [even, even', if_true, if_false, add_sub_cancel_left]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem even_axes :
    ∀ {n : ℕ} (_positive : 0 < n) (_even : n % 2 = 0)
        {v u b : Point} (_hu : u ∈ neighbors (structureAt n) v)
        (_leaf : (neighbors (structureAt n) v).card = 1)
        (_dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
        (_added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)), b.1 = 0 ∨ b.2 = 0 := by
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @FrontSource.Slant.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @FrontSource.Slant.stage_profile
  exact fun {n : ℕ} (positive : 0 < n) (even : n % 2 = 0)
      {v u b : Point} (hu : u ∈ neighbors (structureAt n) v)
      (leaf : (neighbors (structureAt n) v).card = 1)
      (dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
      (added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)) => by
    have hn : 2 ≤ n := by omega
    have fresh := stage_age n hn v _ ⟨leaf, u, hu, b, dir, rfl⟩ (Finset.mem_filter.mp added).1
    have orientation := (stage_profile n hn v fresh u hu).1
    rw [diag_mk] at orientation
    simp only [even, decide_true, Bool.and_eq_true, bne_iff_ne] at orientation
    have nx : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr orientation.1
    have ny : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr orientation.2
    simp [branchDirs, nx, ny] at dir
    rcases dir with rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_at :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := by
  intro slantHeight SlantAt
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @FrontSource.Slant.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @FrontSource.Slant.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @FrontSource.Slant.moving
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [structureAt, neighbors]
      rcases n with _ | n
      · intro v u hu
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hu
        simp only [structureAt, initialCross, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold SlantAt slantHeight <;> decide
      · let t := n + 1
        have old := ih t (by dsimp [t]; omega)
        intro p q hp
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hp
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he | he
        · exact inherited (old p q ((neighbor_iff _ _ _).2 ⟨e, he, ends⟩)).1
        · obtain ⟨v, _, leaf, u, hu, b, dir, rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have start := (old v u hu).1
          have bd := direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) dir
          let z : Point := (v.1+b.1, v.2+b.2)
          have hz : SlantAt (t+1) z v :=
            moving start bd.2.1 bd.2.2.2 (fun even => even_axes (by dsimp [t]; omega) even hu leaf dir he)
          have hv : SlantAt (t+1) v z := inherited start
          rcases mk_cases v z with eq | eq <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at ends <;>
            rw [eq] at ends <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact hz | exact hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_vertex_bound :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @FrontSource.Slant.slant_at
  exact fun {n : ℕ} {v : Point} (hv : v ∈ vertices (structureAt n)) => by
    obtain ⟨u, hu⟩ := (vertex_iff _ _).1 hv
    exact (slant_at n v u hu).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbor_shape :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v u : Point}
        (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @FrontSource.Slant.slant_at
  exact fun {n : ℕ} {v u : Point}
      (hu : u ∈ neighbors (structureAt n) v) (hv : v.1 + v.2 = slantHeight n) => (slant_at n v u hu).2 hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_point_sum :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := by
  intro slantPoint slantHeight
  exact fun (n : ℕ) (i : ℤ) => by
    simp only [slantPoint,slantHeight]
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_absent :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @FrontSource.Slant.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @FrontSource.Slant.slant_point_sum
  exact fun (n : ℕ) (j : ℤ) => by
    intro hp
    have hh := slant_vertex_bound hp
    rw [slant_point_sum] at hh
    dsimp [slantHeight] at hh
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outward_step :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ {n : ℕ} {i j : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
          ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @FrontSource.Slant.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @FrontSource.Slant.slant_point_sum
  exact fun {n : ℕ} {i j : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    have h := slant_neighbor_shape hu (slant_point_sum n i)
    by_cases ev : n%2=0
    · simp only [ev,if_true] at h hij
      rw [h.1,h.2]
      simp only [branchDirs,one_ne_zero,if_false,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [ev,if_false] at h hij
      rcases h with h|h <;> rw [h.1,h.2] <;>
        simp only [branchDirs,one_ne_zero,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_added :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := by
  intro slantPoint SlantLeaf
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @FrontSource.Slant.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @FrontSource.Slant.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @FrontSource.Slant.outward_step
  exact fun {n : ℕ} {i j : ℤ} (leaf : SlantLeaf n i)
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    obtain ⟨u, unique⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) (slantPoint n i) := by simp [unique]
    let s := slantPoint n i
    let t := slantPoint (n+1) j
    have hs : s ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hraw : mkEdge s t ∈ rawCandidates (structureAt n) := by
      refine (raw_witness _ _).2 ⟨s,hs,leaf,u,hu,_,outward_step hu hij,?_⟩
      simp [s,t]
    rw [no_same_stage_cross]
    refine Finset.mem_filter.mpr ⟨hraw,edge_absent (next_absent n j),?_⟩
    rintro ⟨hd,hx⟩
    change oppDiag (mkEdge s t) ∈ _ at hx
    rw [opp_mk] at hx
    apply edge_absent (p := (s.1,t.2)) (q := (t.1,s.2)) _ hx
    intro hv
    have bound := slant_vertex_bound hv
    simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at hd
    dsimp [s,t,slantPoint,slantHeight] at hd bound
    split at hij <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbors :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
          ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
            (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
  intro slantPoint SlantLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @FrontSource.Slant.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @FrontSource.Slant.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @FrontSource.Slant.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @FrontSource.Slant.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @FrontSource.Slant.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @FrontSource.Slant.slant_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (v : Point) => by
    constructor
    · intro hv
      have shape := slant_neighbor_shape hv (slant_point_sum (n+1) j)
      let i := v.1-(n:ℤ)/2
      have pos : v = slantPoint n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
        dsimp [slantPoint] at shape
        dsimp [i,slantPoint]
        simp only [Prod.ext_iff]
        split at shape <;> split <;> omega
      refine ⟨i,pos.1,?_,pos.2⟩
      have he := (neighbor_mk (structure_invariants _).2.1 _ _).1 hv
      rw [mk_swap, structure_next hn] at he
      rcases Finset.mem_union.mp he with ho|ha
      · exact False.elim (edge_absent (next_absent n j) ho)
      obtain ⟨w,hw,hdeg,u,hu,b,hb,eq⟩ := (raw_witness _ _).1 (added_raw ha)
      rcases in_mk_edge eq with ⟨h,_⟩|⟨h,_⟩
      · simpa [SlantLeaf,h,pos.1] using hdeg
      · exact False.elim (next_absent n j (h ▸ hw))
    · rintro ⟨i,rfl,hl,hij⟩
      apply (neighbor_mk (structure_invariants _).2.1 _ _).2
      rw [mk_swap,structure_next hn]
      exact Finset.mem_union_right _ (slant_added hl hij)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_next :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
          (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  exact fun {n : ℕ} (law : SlantNeighborLaw n) (j : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) (slantPoint (n+1) j)
    change N.card = 1 ↔ _
    by_cases he : n%2=0
    · rw [if_pos he]
      let a := slantPoint n (j-1)
      let b := slantPoint n j
      have distinct : a ≠ b := by
        intro h
        have eq := congrArg Prod.snd h
        dsimp [a,b,slantPoint] at eq
        omega
      have mem (v : Point) : v ∈ N ↔
          (v = a ∧ SlantLeaf n (j-1)) ∨ (v = b ∧ SlantLeaf n j) := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp only [he, if_true]
        constructor
        · rintro ⟨i,rfl,l,h|h⟩
          · subst j
            exact Or.inr ⟨rfl,l⟩
          · have eq : i=j-1 := by omega
            exact Or.inl ⟨by rw [eq],eq ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨j-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨j,rfl,l,Or.inl rfl⟩
      have e : N = (if SlantLeaf n (j-1) then {a} else ∅) ∪ (if SlantLeaf n j then {b} else ∅) := by
        ext v
        by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [mem,l,r]
      rw [e]
      by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [Xor,l,r,distinct]
    · rw [if_neg he]
      have mem (v : Point) : v ∈ N ↔ v = slantPoint n j ∧ SlantLeaf n j := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp [he]
      by_cases l : SlantLeaf n j
      · have e : N = {slantPoint n j} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_one :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := by
  intro slantPoint SlantLeaf
  exact fun (i : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro h
      have leaf : (neighbors (structureAt 1) (slantPoint 1 i)).card = 1 := h
      have seen : (neighbors (structureAt 1) (slantPoint 1 i)).Nonempty := Finset.card_pos.mp (by omega)
      have mem := (vertex_iff _ _).mpr seen
      rw [vertices_one] at mem
      simp [slantPoint] at mem
      omega
    · rintro (rfl|rfl) <;> unfold SlantLeaf <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_iff_bit :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := by
  intro bit slantPoint SlantLeaf SlantNeighborLaw
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @FrontSource.Slant.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @FrontSource.Slant.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @FrontSource.Slant.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @FrontSource.Slant.slantLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base =>
      intro i
      have row := bit_at_power 0 (2*i-1)
      simp only [pow_zero] at row
      change SlantLeaf 1 i ↔ bit 1 (2*i-1) ≠ 0
      rw [slantLeaf_one,row]
      split_ifs <;> simp <;> omega
    | succ n hn ih =>
      intro i
      rw [slantLeaf_next (laws n hn)]
      by_cases he : n%2=0
      · rw [if_pos he,show (n+1+1)/2=(n+1)/2+1 by omega, bit_succ_ne_zero]
        simp only [Nat.cast_add, Nat.cast_one]
        have plus : 2*i-((((n+1)/2:ℕ):ℤ)+1)-1 = 2*(i-1)-(((n+1)/2:ℕ):ℤ) := by ring
        have minus : 2*i-((((n+1)/2:ℕ):ℤ)+1)+1 = 2*i-(((n+1)/2:ℕ):ℤ) := by ring
        rw [plus,minus]
        simp only [Xor,ih,not_not]
        tauto
      · rw [if_neg he,show (n+1+1)/2=(n+1)/2 by omega,ih]

end FrontSource.Slant

namespace BeamLaw
open FrontSource.Seed FrontSource.Slant
private theorem nextContains (t : ℕ) : structureAt t ⊆ structureAt (t+1) := by
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t => rw [structure_next (by omega : 1 ≤ t+1)]; exact Finset.subset_union_left

theorem histories {i j : ℕ} (time : i≤j) : structureAt i ⊆ structureAt j := by
  induction j, time using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact ih.trans (nextContains j)
def Adjacent (p w : Point) : Prop := -1≤p.1-w.1 ∧ p.1-w.1≤1 ∧ -1≤p.2-w.2 ∧ p.2-w.2≤1

def beam (n : ℕ) : Point := (n,(n:ℤ)/2)

/-- A diagonal proposed later cannot cross an earlier segment, and the two
diagonals of a unit cell cannot be installed together. -/
theorem planarHistory (n : ℕ) (p q : Point) (diag : isDiag (mkEdge p q)=true) :
    ¬(mkEdge p q∈structureAt n ∧ oppDiag (mkEdge p q)∈structureAt n) := by
  let e := mkEdge p q
  let f := oppDiag e
  have turn : oppDiag f=e := by dsimp only [f,e]; rw [opp_mk,opp_mk]
  have second : isDiag f=true := opposite_is_diagonal diag
  change ¬(e∈structureAt n ∧ f∈structureAt n)
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    by_cases base : n=0
    · subst n
      have seed : ∀ v∈initialCross, isDiag v=false := by decide +kernel
      intro both
      have h := seed e both.1
      exact Bool.noConfusion (diag.symm.trans h)
    have pp : 1≤n := by omega
    rw [structure_next pp]
    intro ⟨a,b⟩
    have clean {x : Edge} (new : x∈addedEdges (structureAt n)) :
        x∈freeCandidates (structureAt n) ∧ ¬(isDiag x=true ∧ oppDiag x∈freeCandidates (structureAt n)) :=
      Finset.mem_filter.mp new
    have older {x : Edge} (new : x∈freeCandidates (structureAt n)) :
        ¬(isDiag x=true ∧ oppDiag x∈structureAt n) :=
      (Finset.mem_filter.mp new).2.2
    rcases Finset.mem_union.mp a with old|new
    · rcases Finset.mem_union.mp b with prev|fresh
      · exact ih ⟨old,prev⟩
      · exact older (clean fresh).1 ⟨second,turn ▸ old⟩
    · rcases Finset.mem_union.mp b with prev|fresh
      · exact older (clean new).1 ⟨diag,prev⟩
      · exact (clean new).2 ⟨diag,(clean fresh).1⟩

theorem noCrossBeam {t : ℕ} {p q : Point} (pos : 1≤q.1) (lower : p.2<p.1/2)
    (upper : q.1/2<q.2) (near : Adjacent p q) : mkEdge p q∉structureAt t := by
  intro present
  let a:=q.1.toNat
  have inc : p.1=q.1+1 ∧ p.2=q.2-1 ∧ p.1/2=q.2 ∧ q.1/2=p.2 := by
    dsimp [Adjacent] at near;omega
  have link : mkEdge (beam (a+1)) (beam a)∈structureAt (a+1) := by
    simpa [beam] using peak_link (a+1) (by omega)
  have across : oppDiag (mkEdge p q)=mkEdge (beam (a+1)) (beam a) := by
    rw [opp_mk]
    congr 1 <;> apply Prod.ext <;> dsimp [beam,a] <;> omega
  apply planarHistory (max t (a+1)) p q (by simp only [diag_mk,Bool.and_eq_true,bne_iff_ne];omega)
  exact ⟨histories (le_max_left ..) present,across ▸ histories (le_max_right ..) link⟩
end BeamLaw

namespace NarrowInvariant
open OMA.S_oeis_a194443 Finset

lemma freshOfFree {A S : Finset Edge} (st : S = A ∪ addedEdges A)
    (clear : addedEdges A = freeCandidates A) {p : Point}
    (one : (neighbors S p).card = 1) (nz : p ≠ (0,0))
    (right : p.1 ≤ 2*p.2) (left : p.2 ≤ 2*p.1)
    {u : Point} (near : u ∈ neighbors S p)
    {d : Point} (turn : d ∈ branchDirs (p.1-u.1,p.2-u.2))
    (offer : mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates S) :
    p ∉ vertices A := by
  intro was
  have sub : A ⊆ S := by rw [st]; exact subset_union_left
  have ns : neighbors A p ⊆ neighbors S p := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨sub h1,h2⟩,rfl⟩
  have nonempty : (neighbors A p).Nonempty := by
    obtain ⟨e,he,h⟩ := mem_biUnion.mp was
    have touch : e.1=p ∨ e.2=p := by simp at h; tauto
    exact ⟨_,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,touch⟩,rfl⟩⟩
  have same : neighbors A p = neighbors S p :=
    eq_of_subset_of_card_le ns (one ▸ card_pos.mpr nonempty)
  have old : mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates A := by
    refine mem_filter.mpr ⟨?_,fun h => (mem_filter.mp offer).2.1 (sub h),?_⟩
    · apply mem_biUnion.mpr
      refine ⟨p,was,?_⟩
      rw [same,if_pos ⟨one,nz,right,left⟩]
      exact mem_biUnion.mpr ⟨u,near,mem_image.mpr ⟨d,List.mem_toFinset.mpr turn,rfl⟩⟩
    · rintro ⟨diag,h⟩
      exact (mem_filter.mp offer).2.2 ⟨diag,sub h⟩
  apply (mem_filter.mp offer).2.1
  rw [st,clear]
  exact mem_union_right _ old

def hist (m : ℕ) := structureAt (m+1)
def level (m : ℕ) : ℤ := m + 2 + (m:ℤ)/2
def bound (m : ℕ) (p : Point) : Prop :=
  p.1 ≤ (m:ℤ)+1 ∧ p.2 ≤ (m:ℤ)+1 ∧ p.1+p.2 ≤ level m
def color (m : ℕ) (p : Point) : Prop := (p.1+p.2)%2 = level m % 2
def directed (m : ℕ) (p u : Point) : Prop :=
  let a := p.1-u.1
  let b := p.2-u.2
  (-1:ℤ) ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
  (a ≠ 0 ∨ b ≠ 0) ∧
  ((m:ℤ)%2 = 0 → a ≠ 0 ∧ b ≠ 0) ∧ ((m:ℤ)%2 = 1 → a = 0 ∨ b = 0)

structure Inv (m : ℕ) : Prop where
  extent : ∀ p ∈ vertices (hist m), bound m p
  lit : ∀ p, p ∉ vertices (structureAt m) → p ≠ (0,0) →
    ∀ u ∈ neighbors (hist m) p, directed m p u ∧ color m p
  clear : addedEdges (structureAt m) = freeCandidates (structureAt m)

lemma order (p u : Point) :
    mkEdge p u = (p,u) ∨ mkEdge p u = (u,p) := by
  unfold mkEdge
  split <;> simp

lemma vertex {S : Finset Edge} {e : Edge} {p : Point} (h : e ∈ S)
    (atp : p=e.1 ∨ p=e.2) : p ∈ vertices S :=
  mem_biUnion.mpr ⟨e,h,by simpa only [mem_insert,mem_singleton] using atp⟩

lemma nearM {S : Finset Edge} {p u : Point} (h : u ∈ neighbors S p) :
    ∃ e ∈ S, e=(p,u) ∨ e=(u,p) := by
  obtain ⟨⟨a,b⟩,inc,rfl⟩ := mem_image.mp h
  obtain ⟨h,ab⟩ := mem_filter.mp inc
  refine ⟨(a,b),h,?_⟩
  dsimp only at ab ⊢
  rcases ab with rfl|rfl <;> split <;> simp_all

lemma orient {S : Finset Edge} {p u : Point} (h : mkEdge p u ∈ S) :
    u ∈ neighbors S p := by
  rcases order p u with eq|eq <;> rw [eq] at h
  · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,by simp⟩,by simp⟩
  · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,by simp⟩,by dsimp only; split <;> simp_all⟩

lemma goodTurn {m : ℕ} {p u d : Point} (lim : bound m p)
    (lit : directed m p u ∧ color m p)
    (hd : d ∈ branchDirs (p.1-u.1,p.2-u.2)) :
    bound (m+1) (p.1+d.1,p.2+d.2) ∧ directed (m+1) (p.1+d.1,p.2+d.2) p ∧
      color (m+1) (p.1+d.1,p.2+d.2) := by
  unfold branchDirs at hd
  split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd <;>
    rcases hd with rfl|rfl <;> dsimp [bound,directed,color,level] at lim lit ⊢ <;> omega

lemma proposed {m : ℕ} (ih : Inv m) {e : Edge} (h : e ∈ freeCandidates (hist m)) :
    ∃ p q : Point, p ∈ vertices (hist m) ∧ color m p ∧ e=mkEdge p q ∧
      bound (m+1) q ∧ directed (m+1) q p ∧ color (m+1) q := by
  obtain ⟨p,hp,fan⟩ := mem_biUnion.mp (mem_filter.mp h).1
  dsimp only at fan
  split at fan
  next src =>
    obtain ⟨u,hu,direct⟩ := mem_biUnion.mp fan
    obtain ⟨d,hd,rfl⟩ := mem_image.mp direct
    have dir := List.mem_toFinset.mp hd
    have absent : p ∉ vertices (structureAt m) := by
      cases m with
      | zero => simp [structureAt, vertices]
      | succ m =>
        exact freshOfFree rfl ih.clear src.1 src.2.1 src.2.2.1 src.2.2.2 hu dir h
    have on := ih.lit p absent src.2.1 u hu
    exact ⟨p,_,hp,on.2,rfl,goodTurn (ih.extent p hp) on dir⟩
  next => simp at fan

lemma diagTag {m : ℕ} (ih : Inv m) {e : Edge}
    (h : e ∈ freeCandidates (hist m)) (diag : isDiag e = true) :
    (e.1.1+e.1.2)%2 = level (m+1)%2 ∧
    (e.1.1+e.2.2)%2 ≠ level (m+1)%2 ∧ (e.2.1+e.1.2)%2 ≠ level (m+1)%2 := by
  obtain ⟨p,q,_,_,rfl,_,dir,c⟩ := proposed ih h
  rcases order p q with h|h <;> rw [h] at diag ⊢ <;> simp [isDiag] at diag <;>
    dsimp [directed,color] at dir c ⊢ <;> omega

lemma noCross {m : ℕ} (ih : Inv m) :
    addedEdges (hist m) = freeCandidates (hist m) := by
  apply filter_true_of_mem
  intro e he
  rintro ⟨diag,opp⟩
  have c := diagTag ih he diag
  have d : isDiag (oppDiag e) = true := by
    unfold oppDiag mkEdge
    split <;> simp [isDiag] at diag ⊢ <;> omega
  have alt := (diagTag ih opp d).1
  unfold oppDiag mkEdge at alt
  split at alt
  · exact c.2.1 alt
  · exact c.2.2 alt

lemma seedInv : Inv 0 := by
  constructor
  · intro p hp
    simp [hist,structureAt,seed,mkEdge,ptLe,vertices] at hp
    rcases hp with rfl|rfl <;> unfold bound <;> decide
  · intro p _ nz u hu
    obtain ⟨e,he,h⟩ := nearM hu
    simp [hist,structureAt,seed,mkEdge,ptLe] at he
    rw [he] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (nz rfl).elim
    · unfold directed color
      decide
  · decide

lemma nextInv {m : ℕ} (ih : Inv m) : Inv (m+1) := by
  have st : hist (m+1) = hist m ∪ freeCandidates (hist m) := by
    rw [← noCross ih]
    rfl
  constructor
  · intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    rw [st,mem_union] at he
    simp only [mem_insert,mem_singleton] at hv
    have lift (h : v ∈ vertices (hist m)) : bound (m+1) v := by
      have g := ih.extent v h
      dsimp [bound,level] at g ⊢
      omega
    rcases he with he|he
    · exact lift (vertex he hv)
    · obtain ⟨p,q,hp,_,rfl,hq,_⟩ := proposed ih he
      have d : v=p ∨ v=q := by
        rcases order p q with f|f <;> rw [f] at hv <;> dsimp only at hv <;> tauto
      rcases d with rfl|rfl
      · exact lift hp
      · exact hq
  · intro v absent _ u hu
    obtain ⟨e,he,h⟩ := nearM hu
    rw [st,mem_union] at he
    rcases he with he|he
    · apply (absent (vertex he ?_)).elim
      rcases h with rfl|rfl <;> simp
    · obtain ⟨p,q,hp,_,rfl,_,hq⟩ := proposed ih he
      have vp : v ≠ p := by rintro rfl; exact absent hp
      have g : v=q ∧ u=p := by
        rcases order p q with f|f <;> rw [f] at h <;> simp only [Prod.mk.injEq] at h <;>
          grind
      rw [g.1,g.2]
      exact hq
  · exact noCross ih

theorem invariant (m : ℕ) : Inv m := by
  induction m with
  | zero => exact seedInv
  | succ _ h => exact nextInv h

/-- No two unblocked candidates ever cross at the same time. -/
theorem clearEveryStage (m : ℕ) :
    addedEdges (structureAt m) = freeCandidates (structureAt m) :=
  (invariant m).clear

end NarrowInvariant

-- The three symmetry lemmas follow the WideTransfer construction for A194696.

namespace NarrowBridge
open OMA.S_oeis_a194443 FrontSource.Slant NarrowInvariant Finset
open BeamLaw

abbrev P := FrontSource.Seed.structureAt
abbrev PF := FrontSource.Seed.freeCandidates

def sh (p : Point) : Point := (p.1+1,p.2+1)
def pull (p : Point) : Point := (p.1-1,p.2-1)
@[simp] lemma sh_pull (p : Point) : sh (pull p) = p := by simp [sh,pull]
@[simp] lemma pull_sh (p : Point) : pull (sh p) = p := by simp [sh,pull]
lemma sh_inj {p q : Point} : sh p = sh q ↔ p=q := by simp [sh, Prod.ext_iff]

def W (p : Point) : Prop :=
  0≤p.1 ∧ 0≤p.2 ∧ p.1≤2*p.2+1 ∧ p.2≤2*p.1+1

lemma putW {p : Point} (w : W p) :
    sh p ≠ (0,0) ∧ (sh p).1 ≤ 2*(sh p).2 ∧ (sh p).2 ≤ 2*(sh p).1 := by
  simp only [sh, ne_eq, Prod.mk.injEq]
  unfold W at w
  omega

lemma pullW {p : Point} (nz : p ≠ (0,0)) (a : p.1 ≤ 2*p.2) (b : p.2 ≤ 2*p.1) :
    W (pull p) := by
  simp only [ne_eq,Prod.ext_iff] at nz
  dsimp [W,pull]
  omega

lemma vtx (S : Finset Edge) (p : Point) :
    p ∈ vertices S ↔ ∃ u, u ∈ neighbors S p := vertex_iff S p

lemma swap (p q : Point) : mkEdge q p = mkEdge p q := mk_swap p q

lemma pNear (n : ℕ) (p q : Point) :
    q ∈ neighbors (P n) p ↔ mkEdge p q ∈ P n :=
  neighbor_mk (structure_invariants n).2.1 p q

lemma nNear (n : ℕ) (p q : Point) :
    q ∈ neighbors (hist n) p ↔ mkEdge p q ∈ hist n := by
  apply neighbor_mk
  induction n with
  | zero =>
    intro e he
    have eq : e = mkEdge (0,0) (1,1) := mem_singleton.mp he
    rw [eq]
    exact canon_mk _ _
  | succ n ih =>
    intro e he
    change e ∈ hist n ∪ addedEdges (hist n) at he
    rw [noCross (invariant n),mem_union] at he
    rcases he with h|h
    · exact ih e h
    · obtain ⟨v,w,_,_,rfl,_⟩ := proposed (invariant n) h
      exact canon_mk _ _

lemma rotateP {t : ℕ} {p q : Point} (h : q ∈ neighbors (P t) p) :
    (-q.2,q.1) ∈ neighbors (P t) (-p.2,p.1) := by
  have a := structure_invariants t
  have b := neighbors_turn a.1 a.2.1 p
  dsimp only at b
  change _ ∈ FrontSource.Seed.neighbors _ _
  rw [b]
  exact mem_image.mpr ⟨q,h,rfl⟩

lemma reflectP {t : ℕ} {p q : Point} (h : q ∈ neighbors (P t) p) :
    (q.1,-q.2) ∈ neighbors (P t) (p.1,-p.2) := by
  have b := neighbors_mirror (b := true) (stage_reflection true t) (structure_invariants t).2.1 p
  dsimp only at b
  change _ ∈ FrontSource.Seed.neighbors _ _
  rw [b]
  exact mem_image.mpr ⟨q,h,rfl⟩

lemma swaps {t : ℕ} {p q : Point} (h : q ∈ neighbors (P t) p) :
    (q.2,q.1) ∈ neighbors (P t) (p.2,p.1) := by
  simpa only [neg_neg] using rotateP (reflectP h)

lemma swSeen {t : ℕ} {p : Point} (h : p ∈ vertices (P t)) :
    p.swap ∈ vertices (P t) := by
  obtain ⟨u,hu⟩ := (vtx _ _).mp h
  exact (vtx _ _).mpr ⟨u.swap, swaps hu⟩

lemma boxP {t : ℕ} {p : Point} (h : p ∈ vertices (P t)) :
    p.1 ≤ (t:ℤ) ∧ p.2 ≤ (t:ℤ) :=
  ⟨(vertex_bound h).1,(vertex_bound (swSeen h)).1⟩

lemma growP {t : ℕ} (ht : 1≤t) : P (t+1) = P t ∪ PF (P t) := by
  exact (structure_next ht).trans (congrArg _ (no_same_stage_cross t))

lemma growN (t : ℕ) : hist (t+1) = hist t ∪ freeCandidates (hist t) := by
  rw [← noCross (invariant t)]
  rfl

lemma monoP {t n : ℕ} (ht : 1≤t) (le : t≤n) : P t ⊆ P n := by
  induction n,le using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hj ih =>
    rw [growP (by omega : 1≤j)]
    exact ih.trans subset_union_left

lemma beamAge {t : ℕ} (ht : 1≤t) {p u : Point}
    (nonzero : p ≠ (0,0)) (onBeam : p.2 = p.1/2) (pos : 0≤p.1) (fresh : p ∉ vertices (P (t-1)))
    (adj : u ∈ neighbors (P t) p) :
    p.1 = (t:ℤ) ∧ u = ((t:ℤ)-1,((t:ℤ)-1)/2) := by
  simp only [ne_eq,Prod.ext_iff] at nonzero
  have atMost := (boxP ((vtx _ _).mpr ⟨u,adj⟩)).1
  have now : p.1 = (t:ℤ) := by
    by_contra no
    let i := max 1 p.1.toNat
    have lo : 1 ≤ i := by dsimp [i];omega
    have endt : i ≤ t-1 := by dsimp [i];omega
    have past := monoP lo endt
    have link : mkEdge ((i:ℤ),(i:ℤ)/2) ((i:ℤ)-1,((i:ℤ)-1)/2) ∈ P i := peak_link i lo
    apply fresh
    have eq : p=((i:ℤ),(i:ℤ)/2) := by
      apply Prod.ext <;> dsimp [i] <;> omega
    rw [eq,vtx]
    exact ⟨_,orient (past link)⟩
  refine ⟨now,?_⟩
  have ep : p=((t:ℤ),(t:ℤ)/2) := by apply Prod.ext <;> dsimp <;> omega
  have h : neighbors (P t) ((t:ℤ),(t:ℤ)/2) = {((t:ℤ)-1,((t:ℤ)-1)/2)} :=
    tip_neighbors (peak_link t ht)
  rwa [ep,h,mem_singleton] at adj

lemma origin {t : ℕ} (ht : 1≤t) : (0,0) ∈ vertices (P t) := by
  have h : mkEdge (0,0) (1,0) ∈ P t :=
    monoP le_rfl ht (by decide)
  exact (vtx _ _).mpr ⟨_,orient h⟩

lemma classifyP {t : ℕ} (ht : 1≤t) {p u : Point} (w : W p)
    (nz : p ≠ (0,0)) (fresh : p ∉ vertices (P (t-1))) (adj : u ∈ neighbors (P t) p) :
    (p.1 < 2*p.2 ∧ p.2 < 2*p.1) ∨
    (p.1 = (t:ℤ) ∧ u = ((t:ℤ)-1,((t:ℤ)-1)/2)) ∨
    (p.2 = (t:ℤ) ∧ u = (((t:ℤ)-1)/2,(t:ℤ)-1)) := by
  by_cases a : 2*p.2 ≤ p.1
  · exact Or.inr (Or.inl (beamAge ht nz (by unfold W at w;omega) w.1 fresh adj))
  by_cases b : 2*p.1 ≤ p.2
  case neg => exact Or.inl ⟨by omega,by omega⟩
  have sn : p.swap ≠ (0,0) := by
    intro h
    exact nz (congrArg Prod.swap h)
  have sf : p.swap ∉ vertices (P (t-1)) := fun h => fresh (swSeen h)
  obtain ⟨l,r⟩ := beamAge (p:=p.swap) (u:=u.swap) ht sn
    (by dsimp;unfold W at w;omega) w.2.1 sf (swaps adj)
  exact Or.inr (Or.inr ⟨l,congrArg Prod.swap r⟩)

lemma insideP {t : ℕ} (ht : 1≤t) {p u : Point} (w : W p)
    (old : p ∉ vertices (P t)) (adj : u ∈ neighbors (P (t+1)) p) : W u := by
  have nz : p ≠ (0,0) := by rintro rfl; exact old (origin ht)
  have past : p ∉ vertices (P (t+1-1)) := by simpa using old
  rcases classifyP (by omega) w nz past adj with inner|⟨_,rfl⟩|⟨_,rfl⟩
  · have across {a b : Point} (above : a.1 < 2*a.2) (pos : 1≤a.1)
        (edge : b ∈ neighbors (P (t+1)) a) : b.1/2≤b.2 := by
      by_contra! low
      have near := unit_neighbor (structure_invariants (t+1)).2.2 edge
      apply noCrossBeam (t:=t+1) (p:=b) (q:=a) pos low (by omega)
        (by dsimp [Adjacent];omega)
      rw [mk_swap]
      exact (pNear _ _ _).mp edge
    have ax := across inner.1 (by unfold W at w;omega) adj
    have ay := across (a:=p.swap) (b:=u.swap) inner.2
      (by dsimp;unfold W at w;omega) (swaps adj)
    dsimp at ay
    have near := unit_neighbor (structure_invariants (t+1)).2.2 adj
    unfold W
    omega
  · dsimp [W];omega
  · dsimp [W];omega

lemma insideN {t : ℕ} {p u : Point} (old : sh p ∉ vertices (hist t))
    (adj : sh u ∈ neighbors (hist (t+1)) (sh p)) : W u := by
  have e := (nNear _ _ _).mp adj
  rw [growN,mem_union] at e
  have add := e.resolve_left (fun h => old ((vtx _ _).mpr ⟨_,orient h⟩))
  obtain ⟨v,hv,fan⟩ := mem_biUnion.mp (mem_filter.mp add).1
  dsimp only at fan
  split at fan
  next good =>
    have ok := pullW good.2.1 good.2.2.1 good.2.2.2
    obtain ⟨a,_,h⟩ := mem_biUnion.mp fan
    obtain ⟨d,_,h⟩ := mem_image.mp h
    have neq : v ≠ sh p := by rintro rfl; exact old hv
    have eq : v = sh u := by
      rcases order v (v.1+d.1,v.2+d.2) with l|l <;>
        rcases order (sh p) (sh u) with r|r <;> rw [l,r] at h <;>
        simp only [Prod.mk.injEq] at h <;> tauto
    simpa only [eq,pull_sh] using ok
  next => simp at fan

def Hot (S A : Finset Edge) (v u : Point) : Prop :=
  v ∉ vertices A ∧ neighbors S v = {u}

def Shoot (S A : Finset Edge) (p q : Point) : Prop :=
  ∃ u, Hot S A p u ∧ (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2)

def OpenAt (S : Finset Edge) (p q : Point) : Prop :=
  mkEdge p q ∉ S ∧ ¬ (isDiag (mkEdge p q) = true ∧ oppDiag (mkEdge p q) ∈ S)

lemma openSwap (S : Finset Edge) (p q : Point) : OpenAt S q p ↔ OpenAt S p q := by
  unfold OpenAt
  rw [swap p q]

lemma resolved {S A : Finset Edge} {v u d p q : Point} (hot : Hot S A v u)
    (dir : d ∈ branchDirs (v.1-u.1,v.2-u.2))
    (hit : mkEdge v (v.1+d.1,v.2+d.2) = mkEdge p q) :
    Shoot S A p q ∨ Shoot S A q p := by
  have ends : (v=p ∧ (v.1+d.1,v.2+d.2)=q) ∨ (v=q ∧ (v.1+d.1,v.2+d.2)=p) := by
    rcases order v (v.1+d.1,v.2+d.2) with l|l <;>
      rcases order p q with r|r <;> rw [l,r] at hit <;>
      simp only [Prod.mk.injEq] at hit <;> tauto
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨u,hot,by simpa using dir⟩
  · exact Or.inr ⟨u,hot,by simpa using dir⟩

lemma freeP {t : ℕ} (ht : 1≤t) (p q : Point) :
    mkEdge p q ∈ PF (P t) ↔
      (Shoot (P t) (P (t-1)) p q ∨ Shoot (P t) (P (t-1)) q p) ∧ OpenAt (P t) p q := by
  have send {p q : Point} (hit : Shoot (P t) (P (t-1)) p q) :
      mkEdge p q ∈ FrontSource.Seed.rawCandidates (P t) := by
    obtain ⟨u,⟨_,n⟩,d⟩ := hit
    apply raw_of_proposes (v:=p)
    refine ⟨?_,u,?_,_,d,?_⟩
    · change (neighbors (P t) p).card=1; rw [n];simp
    · change u ∈ neighbors (P t) p; rw [n];simp
    · simp; rfl
  constructor
  · intro he
    obtain ⟨v,one⟩ := exists_proposes (mem_filter.mp he).1
    have fresh : v ∉ vertices (P (t-1)) := by
      by_cases big : 2≤t
      · exact stage_age t big v _ one he
      · rw [show t-1=0 by omega]
        exact (by change v ∉ vertices (∅ : Finset Edge); simp [vertices])
    obtain ⟨one,u,hu,d,hd,eq⟩ := one
    have uniq : neighbors (P t) v = {u} := by
      obtain ⟨a,ha⟩ := card_eq_one.mp (show (neighbors (P t) v).card=1 from one)
      have au : u ∈ neighbors (P t) v := hu
      rw [ha,mem_singleton] at au
      exact au.symm ▸ ha
    exact ⟨resolved (S:=P t) (A:=P (t-1)) (v:=v) (u:=u) ⟨fresh,uniq⟩ hd eq,
        (mem_filter.mp he).2⟩
  · rintro ⟨h,op⟩
    refine mem_filter.mpr ⟨?_,op⟩
    rcases h with h|h
    · exact send h
    · rw [swap q p];exact send h

lemma freeN {t : ℕ} {p q : Point} (wp : W p) (wq : W q) :
    mkEdge (sh p) (sh q) ∈ freeCandidates (hist t) ↔
      (Shoot (hist t) (structureAt t) (sh p) (sh q) ∨
       Shoot (hist t) (structureAt t) (sh q) (sh p)) ∧ OpenAt (hist t) (sh p) (sh q) := by
  have send {p q : Point} (w : W p) (hit : Shoot (hist t) (structureAt t) (sh p) (sh q)) :
      mkEdge (sh p) (sh q) ∈ rawCandidates (hist t) := by
    obtain ⟨u,⟨_,n⟩,d⟩ := hit
    apply mem_biUnion.mpr
    refine ⟨sh p,(vtx _ _).mpr ⟨u,by rw [n];simp⟩,?_⟩
    dsimp only
    rw [if_pos ⟨by rw [n];simp,putW w⟩]
    exact mem_biUnion.mpr ⟨u,by rw [n];simp,mem_image.mpr ⟨_,List.mem_toFinset.mpr d,by simp⟩⟩
  constructor
  · intro he
    obtain ⟨v,_,fan⟩ := mem_biUnion.mp (mem_filter.mp he).1
    dsimp only at fan
    split at fan
    next ok =>
      obtain ⟨u,hu,h⟩ := mem_biUnion.mp fan
      obtain ⟨d,hd,rfl'⟩ := mem_image.mp h
      have direct := List.mem_toFinset.mp hd
      have fresh : v ∉ vertices (structureAt t) := by
        cases t with
        | zero => simp [structureAt,vertices]
        | succ t =>
          exact freshOfFree rfl (clearEveryStage _) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 hu direct (rfl' ▸ he)
      have uniq : neighbors (hist t) v = {u} := by
        obtain ⟨a,ha⟩ := card_eq_one.mp ok.1
        rw [ha,mem_singleton] at hu
        exact hu.symm ▸ ha
      exact ⟨resolved (S:=hist t) (A:=structureAt t) (v:=v) (u:=u)
        ⟨fresh,uniq⟩ direct rfl',(mem_filter.mp he).2⟩
    next => simp at fan
  · rintro ⟨h,op⟩
    refine mem_filter.mpr ⟨?_,op⟩
    rcases h with h|h
    · exact send wp h
    · rw [swap (sh q) (sh p)];exact send wq h

structure Agree (t : ℕ) : Prop where
  links : ∀ {p q}, W p → W q → (mkEdge p q ∈ P t ↔ mkEdge (sh p) (sh q) ∈ hist t)
  seen : ∀ {p}, W p → (p ∈ vertices (P t) ↔ sh p ∈ vertices (hist t))
  tips : ∀ {p}, W p → ∀ u, Hot (P t) (P (t-1)) p u ↔ Hot (hist t) (structureAt t) (sh p) (sh u)

lemma sendEq {t : ℕ} (agr : Agree t) {p : Point} (w : W p) (q : Point) :
    Shoot (P t) (P (t-1)) p q ↔ Shoot (hist t) (structureAt t) (sh p) (sh q) := by
  constructor
  · rintro ⟨u,leaf,d⟩
    refine ⟨sh u,(agr.tips w u).mp leaf,?_⟩
    simpa [sh] using d
  · rintro ⟨v,leaf,d⟩
    let u := pull v
    have vu : v = sh u := (sh_pull _).symm
    rw [vu] at leaf d
    exact ⟨u,(agr.tips w u).mpr leaf,by simpa [sh] using d⟩

lemma farBoth {t : ℕ} {p q : Point} (outside : (t:ℤ)<p.2 ∨ (t:ℤ)<q.1) :
    mkEdge p q ∉ P t ∧ mkEdge (sh p) (sh q) ∉ hist t := by
  constructor
  · intro h
    have a := boxP ((vtx _ _).mpr ⟨_,orient h⟩)
    rw [swap q p] at h
    have b := boxP ((vtx _ _).mpr ⟨_,orient h⟩)
    omega
  · intro h
    have a := (invariant t).extent _ ((vtx _ _).mpr ⟨_,orient h⟩)
    rw [swap (sh q) (sh p)] at h
    have b := (invariant t).extent _ ((vtx _ _).mpr ⟨_,orient h⟩)
    dsimp [bound,sh] at a b
    omega

lemma opposed {t : ℕ} (ht : 1≤t) (agr : Agree t) {p q : Point} (w : W p)
    (shoot : Shoot (P t) (P (t-1)) p q) (diag : p.1≠q.1 ∧ p.2≠q.2) :
    mkEdge (p.1,q.2) (q.1,p.2) ∈ P t ↔
      mkEdge (sh (p.1,q.2)) (sh (q.1,p.2)) ∈ hist t := by
  obtain ⟨u,⟨fresh,one⟩,turn⟩ := shoot
  have adj : u ∈ neighbors (P t) p := by rw [one]; simp
  have nz : p ≠ (0,0) := by
    rintro rfl
    by_cases g : 2≤t
    · exact fresh (origin (by omega))
    rw [show t=1 by omega] at one
    have size : (neighbors (P 1) (0,0)).card=4 := by decide
    rw [one,card_singleton] at size
    omega
  rcases classifyP ht w nz fresh adj with inner|side
  · have lim := direction_bounds (unit_neighbor (structure_invariants t).2.2 adj) turn
    dsimp only at lim
    apply agr.links <;> dsimp [W] at w ⊢ <;> omega
  · have far : (t:ℤ)<q.2 ∨ (t:ℤ)<q.1 := by
      rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
        unfold branchDirs at turn <;> split_ifs at turn <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at turn <;> omega
    have no := farBoth (p:=(p.1,q.2)) (q:=(q.1,p.2)) (t:=t) far
    exact iff_of_false no.1 no.2

lemma dg (p q : Point) : isDiag (mkEdge p q)=true ↔ p.1≠q.1 ∧ p.2≠q.2 := by
  have h : isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := diag_mk p q
  simp [h]

lemma opp (p q : Point) : oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) :=
  opp_mk p q

lemma opens {t : ℕ} (ht : 1≤t) (agr : Agree t) {p q : Point} (a : W p) (b : W q)
    (hit : Shoot (P t) (P (t-1)) p q) :
    OpenAt (P t) p q ↔ OpenAt (hist t) (sh p) (sh q) := by
  unfold OpenAt
  rw [agr.links a b,dg,dg,opp,opp]
  have diag : ((sh p).1 ≠ (sh q).1 ∧ (sh p).2 ≠ (sh q).2) ↔ p.1≠q.1 ∧ p.2≠q.2 := by
    simp [sh]
  rw [diag]
  by_cases d : p.1≠q.1 ∧ p.2≠q.2
  · rw [opposed ht agr a hit d]
    rfl
  · simp [d]

lemma agreeEdges {t : ℕ} (ht : 1≤t) (agr : Agree t) {p q : Point} (a : W p) (b : W q) :
    mkEdge p q ∈ P (t+1) ↔ mkEdge (sh p) (sh q) ∈ hist (t+1) := by
  rw [growP ht,growN,mem_union,mem_union,agr.links a b,freeP ht,freeN a b,
    ← sendEq agr a q,← sendEq agr b p]
  by_cases f : Shoot (P t) (P (t-1)) p q
  · rw [opens ht agr a b f]
  by_cases g : Shoot (P t) (P (t-1)) q p
  · rw [← openSwap _ p q,← openSwap _ (sh p) (sh q),opens ht agr b a g]
  tauto

lemma nextAgree {t : ℕ} (ht : 1≤t) (agr : Agree t) : Agree (t+1) := by
  have near {p : Point} (w : W p) (abs : p ∉ vertices (P t)) (u : Point) :
      u ∈ neighbors (P (t+1)) p ↔ sh u ∈ neighbors (hist (t+1)) (sh p) := by
    by_cases v : W u
    · rw [pNear,nNear]
      exact agreeEdges ht agr w v
    · exact iff_of_false (fun h => v (insideP ht w abs h))
        (fun h => v (insideN (mt (agr.seen w).mpr abs) h))
  constructor
  · exact fun a b => agreeEdges ht agr a b
  · intro p w
    by_cases old : p ∈ vertices (P t)
    · have extend {S T : Finset Edge} {v : Point} (inc : S ⊆ T) (h : v ∈ vertices S) :
          v ∈ vertices T := by
        obtain ⟨e,he,h⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨_,inc he,h⟩
      exact iff_of_true (extend (by rw [growP ht]; exact subset_union_left) old)
        (extend (by rw [growN]; exact subset_union_left) ((agr.seen w).mp old))
    · rw [vtx,vtx]
      constructor
      · rintro ⟨u,h⟩
        exact ⟨sh u,(near w old _).mp h⟩
      · rintro ⟨v,h⟩
        exact ⟨pull v,(near w old _).mpr (by simpa)⟩
  · intro p w u
    change (p ∉ vertices (P t) ∧ neighbors (P (t+1)) p = {u}) ↔
      (sh p ∉ vertices (hist t) ∧ neighbors (hist (t+1)) (sh p) = {sh u})
    rw [← agr.seen w]
    apply and_congr_right
    intro old
    constructor
    · intro h
      ext v
      rw [← sh_pull v,← near w old _,h,mem_singleton,mem_singleton,sh_inj]
    · intro h
      ext v
      rw [near w old _,h,mem_singleton,mem_singleton,sh_inj]

lemma firstAgree : Agree 1 := by
  have vp : vertices (P 1) = {(0,0),(1,0),(0,1),(-1,0),(0,-1)} := by decide
  have vn : vertices (hist 1) = {(0,0),(1,1),(2,1),(1,2)} := by decide
  have seen {p : Point} (hp : W p) : p ∈ vertices (P 1) ↔ sh p ∈ vertices (hist 1) := by
    rw [vp,vn]
    simp only [mem_insert,mem_singleton,sh,Prod.ext_iff]
    unfold W at hp
    omega
  constructor
  · intro p q a b
    have pe : P 1 = {((0,0),(1,0)),((0,0),(0,1)),((-1,0),(0,0)),((0,-1),(0,0))} := by decide
    have ne : hist 1 = {((0,0),(1,1)),((1,1),(2,1)),((1,1),(1,2))} := by decide
    rw [pe,ne]
    unfold mkEdge
    have ord : ptLe (sh p) (sh q) = ptLe p q := by
      apply Bool.eq_iff_iff.mpr
      simp [ptLe,sh]
    rw [ord]
    unfold W at a b
    split <;> simp only [mem_insert,mem_singleton,Prod.mk.injEq,sh] <;>
      simp only [Prod.ext_iff] <;> omega
  · exact fun h => seen h
  · intro p a u
    have obtainV {S A : Finset Edge} {v w : Point} (h : Hot S A v w) : v ∈ vertices S :=
      (vtx _ _).mpr ⟨w,by rw [h.2]; simp⟩
    by_cases old : p ∈ vertices (P 1)
    case neg =>
      exact iff_of_false (fun h => old (obtainV h)) (fun h => old ((seen a).mpr (obtainV h)))
    have cases : p=(0,0) ∨ p=(1,0) ∨ p=(0,1) := by
      rw [vp] at old
      simp only [mem_insert,mem_singleton,Prod.ext_iff] at old ⊢
      unfold W at a
      omega
    rcases cases with rfl|rfl|rfl
    · have c : (neighbors (P 1) (0,0)).card=4 := by decide
      apply iff_of_false
      · intro h;rw [h.2,card_singleton] at c;omega
      · exact fun h => h.1 (by decide)
    · unfold Hot
      rw [show neighbors (P 1) (1,0) = {(0,0)} by decide,
          show neighbors (hist 1) (sh (1,0)) = {sh (0,0)} by decide]
      simp only [show (1,0) ∉ vertices (P (1-1)) by decide,
        show sh (1,0) ∉ vertices (structureAt 1) by decide, singleton_inj, sh_inj]
    · unfold Hot
      rw [show neighbors (P 1) (0,1) = {(0,0)} by decide,
          show neighbors (hist 1) (sh (0,1)) = {sh (0,0)} by decide]
      simp only [show (0,1) ∉ vertices (P (1-1)) by decide,
        show sh (0,1) ∉ vertices (structureAt 1) by decide, singleton_inj, sh_inj]

theorem project (t : ℕ) (ht : 1≤t) : Agree t := by
  induction t,ht using Nat.le_induction with
  | base => exact firstAgree
  | succ t h ih => exact nextAgree h ih

end NarrowBridge

-- Pascal-row calculation only. In the slant coordinates at time t=n-2,
-- p_i=(floor(t/2)+i,t-i), the index increases by (1,-1).
-- The original narrow graph translates both coordinates by one.
-- In the growth rule a horizontal arrival emits (1,1) and (1,-1),
-- while a vertical arrival emits (1,1) and (-1,1). The two
-- tangent directions can duplicate a segment only between consecutive
-- indices. In the Pascal model this is precisely the pattern 1,0,1.
-- The full H1 also needs a correspondence with the actual eligible tips
-- and a proof excluding births from behind the front that land on it.
-- No assumption about the actual graph is used in this counting lemma.
namespace NarrowPascal
open Finset

private lemma digit (n i : ℕ) :
    Nat.choose n i % 2 =
      Nat.choose (n%2) (i % 2) * Nat.choose (n/2) (i/2) % 2 := by
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

private lemma binary (n i : ℕ) :
    Nat.choose n i % 2 = 1 ↔ i % 2 ≤ n%2 ∧ Nat.choose (n/2) (i/2) % 2 = 1 := by
  rw [digit n i]
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a <;>
    rcases (show i % 2=0 ∨ i % 2=1 by omega) with b|b <;>
    rw [a,b] <;> norm_num

private lemma full (k i : ℕ) (hi : i < 2^k) : Nat.choose (2^k-1) i % 2 = 1 := by
  induction k generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    decide
  | succ k ih =>
    have hk : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ'] at hi ⊢
    rw [binary,show (2*2^k-1)/2=2^k-1 by omega]
    exact ⟨by omega,ih _ (by omega)⟩

private lemma prevEven (m i : ℕ) (hi : i < 2^(m+1)) :
    Nat.choose (2^(m+1)-2) i % 2 = 1 ↔ i % 2=0 := by
  have h : 0 < (2:ℕ)^m := by positivity
  rw [pow_succ'] at hi ⊢
  rw [binary,show (2*2^m-2)/2 = 2^m-1 by omega, full m _ (by omega)]
  omega

private lemma gap2 (n i : ℕ) (hn : n/2%2=0)
    (left : Nat.choose n i % 2=1) (right : Nat.choose n (i+2) % 2=1) : False := by
  have lo := ((binary _ _).mp ((binary _ _).mp left).2).1
  have hi := ((binary _ _).mp ((binary _ _).mp right).2).1
  omega

/-- Left endpoint indices of a double proposal in row r.
Index i ranges over 1,...,r-1. Its horizontal parent is at index i-1.
The vertical parent of i+1 is at index i+1. Both require the shared
parent at index i to be absent. -/
def overlaps (r : ℕ) : Finset ℕ :=
  (Ico 1 r).filter fun i =>
    Nat.choose (r-1) (i-1) % 2=1 ∧ Nat.choose (r-1) i % 2=0 ∧
    Nat.choose (r-1) (i+1) % 2=1

/-- A tip reached horizontally at i and one reached vertically at i+1.
The two current coefficients encode degree one, while the two earlier
coefficients select the incoming directions. -/
lemma overlaps_iff (r i : ℕ) :
    i ∈ overlaps r ↔
      1 ≤ i ∧ i < r ∧
      (Nat.choose r i % 2 = 1 ∧ Nat.choose (r-1) (i-1) % 2 = 1) ∧
      (Nat.choose r (i+1) % 2 = 1 ∧ Nat.choose (r-1) (i+1) % 2 = 1) := by
  rw [overlaps,mem_filter,mem_Ico]
  by_cases h : 1 ≤ i ∧ i < r
  · have hi := Nat.sub_add_cancel h.1
    have hr := Nat.sub_add_cancel (show 1 ≤ r by omega)
    have a := Nat.choose_succ_succ (r-1) (i-1)
    simp only [Nat.succ_eq_add_one,hr,hi] at a
    have b := Nat.choose_succ_succ (r-1) i
    simp only [Nat.succ_eq_add_one,hr] at b
    rw [a,b]
    omega
  · tauto

/-- Restoring the seed translation, both tangential proposals have the
same unordered endpoints. Distinct left indices give distinct endpoints. -/
lemma tangent (t i : ℕ) :
    let p := fun a : ℕ => (((t:ℤ)/2+a+1,(t:ℤ)-a+1) : ℤ × ℤ)
    p i + (1,-1) = p (i+1) ∧ p (i+1) + (-1,1) = p i ∧
      Function.Injective p := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext <;> dsimp <;> omega
  · apply Prod.ext <;> dsimp <;> omega
  · intro a b e
    have eq := congrArg Prod.fst e
    dsimp only at eq
    omega

/-- For odd t, row (t-1)/2 precedes row (t+1)/2. The formulas give
the incoming steps at i and i+1 and the exact tested level n+n/2-1. -/
lemma previous (t i : ℕ) (odd : t%2=1) (hi : 1 ≤ i) :
    let p := fun u a : ℕ => (((u:ℤ)/2+a+1,(u:ℤ)-a+1) : ℤ × ℤ)
    let r := (t+1)/2
    let n := t+2
    (t-1+1)/2 = r-1 ∧
    p t i - p (t-1) (i-1) = (1,0) ∧
    p t (i+1) - p (t-1) (i+1) = (0,1) ∧
    (∀ a, (p t a).1 + (p t a).2 = (↑(n+n/2-1 : ℕ) : ℤ)) := by
  dsimp only
  refine ⟨by omega,?_,?_,?_⟩
  · apply Prod.ext <;> dsimp <;> omega
  · apply Prod.ext <;> dsimp <;> omega
  · intro a
    omega

lemma firstIndices (m i : ℕ) :
    i ∈ overlaps (2^(m+1)-1) ↔ 1 ≤ i ∧ i < 2^(m+1)-1 ∧ i % 2=1 := by
  rw [overlaps,mem_filter,mem_Ico]
  by_cases hi : 1 ≤ i ∧ i < 2^(m+1)-1
  · rw [show 2^(m+1)-1-1 = 2^(m+1)-2 by omega,prevEven m (i-1) (by omega),
        prevEven m (i+1) (by omega)]
    have a := prevEven m i (by omega)
    omega
  · tauto

lemma firstCount (m : ℕ) : (overlaps (2^(m+1)-1)).card = 2^m-1 := by
  rw [← card_range (2^m-1)]
  symm
  apply card_bij (fun i _ => 2*i+1)
  · intro i hi
    rw [mem_range] at hi
    rw [firstIndices,pow_succ' (2:ℕ) m]
    omega
  · intro i _ j _ eq
    omega
  · intro j hj
    rw [firstIndices,pow_succ' (2:ℕ) m] at hj
    exact ⟨j/2,mem_range.mpr (by omega),by omega⟩

lemma noOverlap (r : ℕ) (hr : (r-1)/2%2=0) : overlaps r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨b,a,_,c⟩ := mem_filter.mp hi
  have lo := (mem_Ico.mp b).1
  apply gap2 _ _ hr a
  rwa [show i-1+2=i+1 by omega]

theorem correction (k j : ℕ) (hj : j=1 ∨ j=3 ∨ j=5) :
    let H : ℕ := 2^(k+3)
    let n := 2*H-j
    let t := n-2
    let r := (t+1)/2
    r = H-1-j/2 ∧ (overlaps r).card = if j=1 then H/2-1 else 0 := by
  have big : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  have twice : (2:ℕ)^(k+3)=2*2^(k+2) := pow_succ' _ _
  have four : (2:ℕ)^(k+2)=2*2^(k+1) := pow_succ' _ _
  dsimp only
  constructor
  · omega
  rcases hj with rfl|rfl|rfl
  · rw [if_pos rfl,show (2*2^(k+3)-1-2+1)/2 = 2^(k+3)-1 by omega,
      show 2^(k+3)/2=2^(k+2) by omega]
    exact firstCount (k+2)
  · rw [if_neg (by decide),noOverlap _ (by omega),card_empty]
  · rw [if_neg (by decide),noOverlap _ (by omega),card_empty]

/-- With increasing x-coordinates, these pairs already have canonical
order. The count is conditional on the Pascal model for front tips. -/
theorem segmentCount (k j : ℕ) (hj : j=1 ∨ j=3 ∨ j=5) :
    let H : ℕ := 2^(k+3)
    let t := 2*H-j-2
    let r := (t+1)/2
    let p := fun a : ℕ => (((t:ℤ)/2+a+1,(t:ℤ)-a+1) : ℤ × ℤ)
    ((overlaps r).image fun i => (p i,p (i+1))).card =
      if j=1 then H/2-1 else 0 := by
  dsimp only
  rw [card_image_of_injective]
  · exact (correction k j hj).2
  · intro a b h
    exact (tangent (2*2^(k+3)-j-2) 0).2.2 (congrArg Prod.fst h)

/-- The proposed undirected edges on an odd slant. This is the Pascal model
only. Matching it with actual births remains a geometric problem. -/
abbrev Pt := ℤ × ℤ
abbrev Seg := Pt × Pt
def front (t : ℕ) (i : ℤ) : Pt := ((t:ℤ)/2+i+1,(t:ℤ)-i+1)
def neEdge (t : ℕ) (i : ℕ) : Seg :=
  (front t i, front t i + (1,1))
def tangentEdge (t : ℕ) (i : ℤ) : Seg :=
  (front t i, front t (i+1))
def east (r i : ℕ) : Prop :=
  1 ≤ i ∧ Nat.choose (r-1) (i-1) % 2 = 1
instance eastDec (r i : ℕ) : Decidable (east r i) := by unfold east; infer_instance
def live (r : ℕ) : Finset ℕ := (range (r+1)).filter fun i => Nat.choose r i % 2 = 1
def hor (r : ℕ) := (live r).filter (east r)
def ver (r : ℕ) := (live r).filter fun i => ¬ east r i
def upLeft (i : ℕ) : ℤ := (i:ℤ)-1
def positions (r : ℕ) : Finset ℤ :=
  (hor r).image Nat.cast ∪ (ver r).image upLeft
def proposed (t r : ℕ) : Finset Seg :=
  (live r).image (neEdge t) ∪ (positions r).image (tangentEdge t)

private lemma rise (r i : ℕ) (hi : i < r) :
    Nat.choose r (i+1) = Nat.choose (r-1) i + Nat.choose (r-1) (i+1) := by
  have he := Nat.choose_succ_succ (r-1) i
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at he
  exact he

lemma shared (r : ℕ) :
    (hor r).image (fun i : ℕ => (i:ℤ)) ∩ (ver r).image upLeft =
      (overlaps r).image (fun i : ℕ => (i:ℤ)) := by
  ext z
  rw [mem_inter]
  constructor
  · rintro ⟨hz,hw⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,e⟩ := mem_image.mp hw
    dsimp [upLeft] at e
    have eq : j=i+1 := by omega
    subst j
    have yi := mem_filter.mp hi
    have yj := mem_filter.mp hj
    have y1 : i+1 ∈ live r ∧ ¬ east r (i+1) := yj
    simp only [live,mem_filter,mem_range,east,Nat.add_sub_cancel] at yi y1
    have g := rise r i (by omega)
    refine mem_image.mpr ⟨i,?_,rfl⟩
    rw [overlaps_iff]
    omega
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [overlaps_iff] at hi
    have g := rise r i hi.2.1
    constructor
    · refine mem_image.mpr ⟨i,?_,rfl⟩
      simp only [hor,live,mem_filter,mem_range,east]
      omega
    · refine mem_image.mpr ⟨i+1,?_,by dsimp [upLeft];omega⟩
      apply mem_filter.mpr
      simp only [live,mem_filter,mem_range,east,Nat.add_sub_cancel]
      omega

lemma tangentCount (r : ℕ) : (positions r).card + (overlaps r).card = (live r).card := by
  have ci : Function.Injective (fun i : ℕ => (i:ℤ)) := by intro a b h;exact Int.ofNat_injective h
  have cl : Function.Injective upLeft := by intro a b h;dsimp [upLeft] at h;omega
  have eq := card_union_add_card_inter ((hor r).image (fun i : ℕ => (i:ℤ))) ((ver r).image upLeft)
  rw [shared,card_image_of_injective _ ci,card_image_of_injective _ ci,card_image_of_injective _ cl] at eq
  exact eq.trans (card_filter_add_card_filter_not (s:=live r) (east r))

lemma allEdges (t r : ℕ) :
    (proposed t r).card + (overlaps r).card = 2*(live r).card := by
  have inj : Function.Injective (front t) := by
    intro x y h
    have g := congrArg Prod.fst h
    dsimp [front] at g
    omega
  have em : Function.Injective (neEdge t) := by
    intro x y h
    have g := inj (congrArg Prod.fst h)
    omega
  have et : Function.Injective (tangentEdge t) := by
    intro x y h
    exact inj (congrArg Prod.fst h)
  have dd : Disjoint ((live r).image (neEdge t)) ((positions r).image (tangentEdge t)) := by
    rw [disjoint_left]
    intro e he ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,eq⟩ := mem_image.mp ht
    have g := inj (congrArg Prod.fst eq)
    have f := congrArg (fun v : Seg => v.2.2) eq
    simp only [neEdge,tangentEdge,front,Prod.snd_add] at f
    omega
  rw [proposed,card_union_of_disjoint dd,card_image_of_injective _ em,
      card_image_of_injective _ et,add_assoc,tangentCount]
  omega

lemma liveCard (r M : ℕ) (hr : r < M) :
    (live r).card = ∑ i ∈ range M, Nat.choose r i % 2 := by
  have eq : live r = (range M).filter (fun i => Nat.choose r i % 2=1) := by
    ext i
    simp only [live,mem_filter,mem_range]
    by_cases h : r < i
    · rw [Nat.choose_eq_zero_of_lt h];simp
    · omega
  rw [eq,card_filter]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem frontCount (k j : ℕ) (hj : j=1 ∨ j=3 ∨ j=5) :
    let H := 2^(k+3)
    let t := 2*H-j-2
    let r := H-1-j/2
    (proposed t r).card + (if j=1 then 2^(k+2)-1 else 0) =
      2 * ∑ i ∈ range H, Nat.choose r i % 2 := by
  have b : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  have e := correction k j hj
  dsimp only at e ⊢
  rw [e.1,show 2^(k+3)/2=2^(k+2) by rw [pow_succ'];omega] at e
  rw [← e.2,allEdges,liveCard _ (2^(k+3)) (by omega)]

def axisEdge (t : ℕ) (v : Pt) (i : ℕ) : Seg :=
  (front t i,front t i + v)
def axes (t r : ℕ) : Finset Seg :=
  (live r).image (axisEdge t (1,0)) ∪ (live r).image (axisEdge t (0,1))
lemma axisCount (t r : ℕ) : (axes t r).card = 2 * (live r).card := by
  have inj (v : Pt) : Function.Injective (axisEdge t v) := by
    intro a b h
    have g := congrArg (fun e : Seg => e.1.1) h
    dsimp [axisEdge,front] at g
    omega
  have dd : Disjoint ((live r).image (axisEdge t (1,0))) ((live r).image (axisEdge t (0,1))) := by
    rw [disjoint_left]
    intro e he ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,eq⟩ := mem_image.mp ht
    have g := congrArg (fun e : Seg => e.1.1) eq
    have f := congrArg (fun e : Seg => e.2.1) eq
    simp only [axisEdge,front,Prod.fst_add] at g f
    omega
  rw [axes,card_union_of_disjoint dd,card_image_of_injective _ (inj _),
      card_image_of_injective _ (inj _)]
  omega

/-- Canonical edge list arising from the Pascal model of the exposed front.
The equality with the filtered edges of the growing graph is a separate goal. -/
def model (k j : ℕ) : Finset Seg :=
  let H := 2^(k+3)
  let t := 2*H-j-2
  let r := H-1-j/2
  if j%2=0 then axes t r else proposed t r

theorem countModel (k j : ℕ) (hj : j ≤ 6) :
    (model k j).card + (if j=1 then 2^(k+2)-1 else 0) =
      2 * ∑ i ∈ range (2^(k+3)), Nat.choose (2^(k+3)-1-j/2) i % 2 := by
  dsimp only [model]
  split
  next e =>
    have b : 0 < (2:ℕ)^(k+3) := by positivity
    rw [if_neg (show j ≠ 1 by omega),add_zero,axisCount,liveCard _ (2^(k+3)) (by omega)]
  next => exact frontCount k j (by omega)

end NarrowPascal

-- Direct interface to the first geometric condition in PR #263293.
-- The H1 definition is copied verbatim to keep the other two hypotheses out of scope.
namespace AppliedNarrow
open OMA.S_oeis_a194443 Finset

def H1 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))).card +
      (if j = 1 then 2^(k+2)-1 else 0) =
        2 * ∑ i ∈ range (2^(k+3)), Nat.choose (2^(k+3)-1-j/2) i % 2

def RealFront : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
       e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))) = NarrowPascal.model k j

theorem sufficient : RealFront → H1 := by
  intro h k j hj
  dsimp only
  have g := h k j hj
  dsimp only at g
  rw [g]
  exact NarrowPascal.countModel k j hj

end AppliedNarrow

-- The plus-shaped graph has slant coordinate i. The original narrow graph
-- is shifted by (1,1). Its stage t+1 contributes births at the next step.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 FrontSource.Slant
open NarrowBridge NarrowInvariant NarrowPascal

def row (t : ℕ) := (t+1)/2
def slant (t : ℕ) (i : ℤ) : Point := (i+(t:ℤ)/2,(t:ℤ)-i)
def bit : ℕ → ℤ → ZMod 2 :=
  Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))

lemma bitChoose (r : ℕ) (i : ℤ) :
    bit r (2*i-(r:ℤ)) ≠ 0 ↔ 0 ≤ i ∧ Nat.choose r i.toNat % 2 = 1 := by
  induction r generalizing i with
  | zero =>
    by_cases h : i=0
    · subst i
      decide
    · have a : 2*i≠0 := by omega
      change (if 2*i-(0:ℤ)=0 then (1:ZMod 2) else 0) ≠ 0 ↔ _
      rw [sub_zero,if_neg a]
      by_cases lo : 0 ≤ i
      · rw [Nat.choose_eq_zero_of_lt (show 0 < i.toNat by omega)]
        simp
      · simp [lo]
  | succ r ih =>
    have e : bit (r+1) (2*i-((r+1:ℕ):ℤ)) ≠ 0 ↔
        (bit r (2*(i-1)-(r:ℤ)) ≠ 0 ∧ ¬ bit r (2*i-(r:ℤ)) ≠ 0) ∨
        (¬ bit r (2*(i-1)-(r:ℤ)) ≠ 0 ∧ bit r (2*i-(r:ℤ)) ≠ 0) := by
      have h := bit_succ_ne_zero r (2*i-((r+1:ℕ):ℤ))
      rw [show 2*i-((r+1:ℕ):ℤ)-1 = 2*(i-1)-(r:ℤ) by omega,
          show 2*i-((r+1:ℕ):ℤ)+1 = 2*i-(r:ℤ) by omega] at h
      simp only [not_ne_iff]
      exact h
    rw [e,ih,ih]
    rcases lt_trichotomy i 0 with neg|z|pos
    · omega
    · subst i
      simp
    · have a := Nat.choose_succ_succ r ((i-1).toNat)
      rw [show (i-1).toNat.succ = i.toNat by omega] at a
      rw [a]
      omega

lemma leafKey {t : ℕ} (ht : 1 ≤ t) (i : ℤ) :
    (neighbors (P t) (slant t i)).card = 1 ↔
      0 ≤ i ∧ Nat.choose (row t) i.toNat % 2 = 1 :=
  (slantLeaf_iff_bit (fun _ h => slant_neighbors h) ht i).trans (bitChoose _ _)

lemma leafNat {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    (neighbors (P t) (slant t i)).card = 1 ↔ i ∈ live (row t) := by
  rw [leafKey ht,live,mem_filter,mem_range,Int.toNat_natCast]
  constructor
  · rintro ⟨_,ok⟩
    refine ⟨?_,ok⟩
    by_contra no
    rw [Nat.choose_eq_zero_of_lt (show row t < i by omega)] at ok
    omega
  · exact fun h => ⟨by omega,h.2⟩

lemma translated (t : ℕ) (i : ℤ) : sh (slant t i) = front t i := by
  apply Prod.ext <;> dsimp [front,sh,slant]
  omega

lemma onW {t i : ℕ} (hi : i ≤ row t) : W (slant t i) := by
  dsimp [row] at hi
  dsimp [W,slant]
  omega

lemma onLevel (t : ℕ) (i : ℤ) :
    (front t i).1 + (front t i).2 = level t := by
  dsimp [front,level]
  omega

lemma fresh {t : ℕ} (ht : 1≤t) (i : ℤ) : front t i ∉ vertices (structureAt t) := by
  intro hp
  have old := (invariant (t-1)).extent (front t i) (by
    unfold hist
    rwa [Nat.sub_add_cancel ht])
  have eq := onLevel t i
  dsimp [bound,level] at old eq
  omega

/-- Incoming direction in Pascal coordinates. -/
def arriving (t i : ℕ) : Point :=
  if t%2=0 then (1,1) else if east (row t) i then (1,0) else (0,1)

lemma shiftEast {m i : ℕ} (hm : 1 ≤ m) (even : m%2=0) :
    (neighbors (P m) (slant m ((i:ℤ)-1))).card = 1 ↔ east (row (m+1)) i := by
  have idx : ((i:ℤ)-1).toNat=i-1 := by omega
  have shift : row m = row (m+1)-1 := by dsimp [row]; omega
  rw [leafKey hm,idx,shift,east]
  omega

lemma single {m : ℕ} (hm : 1 ≤ m) (i : ℕ)
    (tip : i ∈ live (row (m+1))) :
    neighbors (P (m+1)) (slant (m+1) i) =
      {slant (m+1) i - arriving (m+1) i} := by
  have card := (leafNat (t:=m+1) (by omega) i).mpr tip
  obtain ⟨u,hu⟩ := card_eq_one.mp card
  have mem : u ∈ neighbors (P (m+1)) (slant (m+1) i) := by rw [hu];simp
  have law (z : Point) : z ∈ neighbors (P (m+1)) (slant (m+1) i) ↔
      ∃ b : ℤ, z = slant m b ∧ (neighbors (P m) (slant m b)).card = 1 ∧
        (if m%2=0 then (i:ℤ)=b ∨ (i:ℤ)=b+1 else (i:ℤ)=b) :=
    slant_neighbors hm i z
  obtain ⟨b,rfl,liveB,hb⟩ := (law _).mp mem
  rw [hu,singleton_inj,arriving]
  by_cases even : m%2=0
  · rw [if_pos even] at hb
    rw [if_neg (show (m+1)%2≠0 by omega)]
    by_cases fromE : east (row (m+1)) i
    · rw [if_pos fromE]
      have prev := (shiftEast hm even).mpr fromE
      have hit := (law (slant m ((i:ℤ)-1))).mpr
        ⟨_,rfl,prev,by rw [if_pos even]; exact .inr (by omega)⟩
      rw [hu,mem_singleton] at hit
      rw [← hit]
      apply Prod.ext <;> dsimp [slant] <;> omega
    · rw [if_neg fromE]
      have no : b ≠ (i:ℤ)-1 := by
        intro hb'
        apply fromE
        rw [← shiftEast hm even,← hb']
        exact liveB
      apply Prod.ext <;> dsimp [slant] <;> omega
  · rw [if_neg even] at hb
    rw [if_pos (show (m+1)%2=0 by omega)]
    apply Prod.ext <;> dsimp [slant] <;> omega

lemma sameTips {t i : ℕ} (ht : 2 ≤ t) (hi : i ≤ row t) (u : Point) :
    Hot (hist t) (structureAt t) (front t i) u ↔
      i ∈ live (row t) ∧ u = front t i - arriving t i := by
  have le : 1 ≤ t := by omega
  have v := (project t le).tips (onW hi) (pull u)
  rw [translated,sh_pull] at v
  rw [← v]
  have absent : slant t (i:ℤ) ∉ vertices (P (t-1)) := by
    intro h
    have q := ((project (t-1) (by omega)).seen (onW hi)).mp h
    rw [translated,hist,Nat.sub_add_cancel le] at q
    exact fresh le _ q
  have eq (liveI : i ∈ live (row t)) :
      neighbors (P t) (slant t i) = {slant t i - arriving t i} := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    exact single (by omega) _ liveI
  have ident : slant t i - arriving t i = pull u ↔ u = front t i - arriving t i := by
    simp only [pull,slant,front,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
    omega
  constructor
  · intro h
    have a := (leafNat le i).mp (by rw [h.2,card_singleton])
    have b := (eq a).symm.trans h.2
    exact ⟨a,ident.mp (singleton_inj.mp b)⟩
  · rintro ⟨a,b⟩
    refine ⟨absent,?_⟩
    rw [eq a,singleton_inj]
    exact ident.mpr b

def ActualTip (t : ℕ) (p u : Point) : Prop :=
  p.1+p.2=level t ∧ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1 ∧
    neighbors (hist t) p = {u}

lemma index {t : ℕ} {p : Point}
    (lev : p.1+p.2=level t) (a : p.1 ≤ 2*p.2) (b : p.2 ≤ 2*p.1) :
    ∃ i : ℕ, i ≤ row t ∧ p = front t i := by
  let i := (p.1-(t:ℤ)/2-1).toNat
  dsimp [level] at lev
  refine ⟨i,?_,?_⟩
  · dsimp [i,row]
    omega
  · apply Prod.ext <;> dsimp [i,front] <;> omega

lemma eligible {t i : ℕ} (hi : i ≤ row t) :
    front t i ≠ (0,0) ∧ (front t i).1 ≤ 2*(front t i).2 ∧ (front t i).2 ≤ 2*(front t i).1 := by
  have w := putW (onW hi)
  rwa [translated] at w

theorem actualTips {t : ℕ} (ht : 2 ≤ t) (p u : Point) :
    ActualTip t p u ↔ ∃ i ∈ live (row t),
      p = front t i ∧ u = front t i - arriving t i := by
  constructor
  · rintro ⟨lvl,_,a,b,near⟩
    obtain ⟨i,hi,rfl⟩ := index lvl a b
    obtain ⟨liveI,parent⟩ := (sameTips ht hi u).mp ⟨fresh (by omega) _,near⟩
    exact ⟨i,liveI,rfl,parent⟩
  · rintro ⟨i,hi,rfl,rfl⟩
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    obtain ⟨nz,a,b⟩ := eligible le
    exact ⟨onLevel _ _,nz,a,b,((sameTips ht le _).mpr ⟨hi,rfl⟩).2⟩

end NarrowFront

-- Every edge proposed from the top level survives both the old-edge filter
-- and the simultaneous-crossing filter. Other sources are handled separately.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 FrontSource.Slant
open NarrowBridge NarrowInvariant NarrowPascal

def branch (t i : ℕ) (d : Point) : Edge :=
  mkEdge (front t i) (front t i + d)
def modelAt (t : ℕ) : Finset Edge :=
  if t%2=0 then axes t (row t) else NarrowPascal.proposed t (row t)

lemma forward (t i : ℕ) (d : Point) (h : 0 < d.1 ∨ d = (0,1)) :
    branch t i d = (front t i, front t i + d) := by
  have le : ptLe (front t i) (front t i + d) = true := by
    rcases h with h|rfl
    · simp [ptLe,h]
    · simp [ptLe]
  exact if_pos le

lemma tangentEast (t i : ℕ) :
    branch t i (1,-1) = tangentEdge t i := by
  rw [forward _ _ _ (.inl (by decide))]
  unfold tangentEdge
  congr 1
  apply Prod.ext <;> dsimp [front] <;> omega

lemma tangentWest (t i : ℕ) :
    branch t i (-1,1) = tangentEdge t (upLeft i) := by
  have h : ptLe (front t i) (front t i + (-1,1)) ≠ true := by simp [ptLe]
  unfold branch mkEdge tangentEdge
  rw [if_neg h]
  simp only [upLeft,sub_add_cancel,Prod.mk.injEq,and_true]
  apply Prod.ext <;> dsimp [front] <;> omega

lemma pairOfModel {t : ℕ} {e : Edge} :
    e ∈ modelAt t ↔ ∃ i ∈ live (row t), ∃ d ∈ branchDirs (arriving t i), branch t i d = e := by
  unfold modelAt
  by_cases even : t%2=0
  · rw [if_pos even,axes,mem_union]
    constructor
    · rintro (hi|hi)
      · obtain ⟨i,h,rfl⟩ := mem_image.mp hi
        exact ⟨i,h,(1,0),by simp [arriving,even,branchDirs],forward _ _ _ (.inl (by decide))⟩
      · obtain ⟨i,h,rfl⟩ := mem_image.mp hi
        exact ⟨i,h,(0,1),by simp [arriving,even,branchDirs],forward _ _ _ (.inr rfl)⟩
    · rintro ⟨i,hi,d,hd,rfl⟩
      simp [arriving,even,branchDirs] at hd
      rcases hd with rfl|rfl
      · exact .inl (mem_image.mpr ⟨i,hi,(forward _ _ _ (.inl (by decide))).symm⟩)
      · exact .inr (mem_image.mpr ⟨i,hi,(forward _ _ _ (.inr rfl)).symm⟩)
  · rw [if_neg even,NarrowPascal.proposed,mem_union]
    constructor
    · rintro (ne|cross)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ne
        refine ⟨i,hi,(1,1),?_,forward _ _ _ (.inl (by decide))⟩
        by_cases a : east (row t) i <;> simp [arriving,even,a,branchDirs]
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp cross
        rcases mem_union.mp ha with hor|ver
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp hor
          obtain ⟨liveI,w⟩ := mem_filter.mp hi
          exact ⟨i,liveI,(1,-1),by simp [arriving,even,w,branchDirs],tangentEast t i⟩
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp ver
          obtain ⟨liveI,w⟩ := mem_filter.mp hi
          exact ⟨i,liveI,(-1,1),by simp [arriving,even,w,branchDirs],tangentWest t i⟩
    · rintro ⟨i,hi,d,hd,rfl⟩
      have ne : branch t i (1,1) ∈ (live (row t)).image (neEdge t) :=
        mem_image.mpr ⟨i,hi,(forward _ _ _ (.inl (by decide))).symm⟩
      by_cases a : east (row t) i
      · simp [arriving,even,a,branchDirs] at hd
        rcases hd with rfl|rfl
        · exact .inl ne
        · refine .inr (mem_image.mpr ⟨i,?_,(tangentEast t i).symm⟩)
          exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,a⟩,rfl⟩)
      · simp [arriving,even,a,branchDirs] at hd
        rcases hd with rfl|rfl
        · exact .inl ne
        · refine .inr (mem_image.mpr ⟨upLeft i,?_,(tangentWest t i).symm⟩)
          exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,a⟩,rfl⟩)

/-- Candidate proposed by an actual eligible point on the top slant. -/
def Sent (t : ℕ) (e : Edge) : Prop :=
  ∃ p u d : Point, ActualTip t p u ∧ d ∈ branchDirs (p-u) ∧ mkEdge p (p+d)=e

theorem emitted {t : ℕ} (ht : 2 ≤ t) (e : Edge) :
    Sent t e ↔ e ∈ modelAt t := by
  rw [pairOfModel]
  constructor
  · rintro ⟨p,u,d,tip,dir,rfl⟩
    obtain ⟨i,hi,rfl,rfl⟩ := (actualTips ht p u).mp tip
    rw [sub_sub_cancel] at dir
    exact ⟨i,hi,d,dir,rfl⟩
  · rintro ⟨i,hi,d,dir,rfl⟩
    refine ⟨_,_,d,(actualTips ht _ _).mpr ⟨i,hi,rfl,rfl⟩,?_,rfl⟩
    rwa [sub_sub_cancel]

lemma turnValid {t i : ℕ} {d : Point} (hd : d ∈ branchDirs (arriving t i)) :
    d ≠ - arriving t i ∧ (0 < d.1 ∨ 0 < d.2) := by
  unfold arriving at hd ⊢
  split_ifs at hd ⊢ <;> simp [branchDirs] at hd <;>
    rcases hd with rfl|rfl <;> decide

lemma openProposal {t : ℕ} (ht : 2 ≤ t) {e : Edge} (sent : Sent t e) :
    e ∈ freeCandidates (hist t) := by
  obtain ⟨p,u,d,tip,dir,rfl⟩ := sent
  obtain ⟨i,hi,rfl,rfl⟩ := (actualTips ht p u).mp tip
  rw [sub_sub_cancel] at dir
  obtain ⟨diff,out⟩ := turnValid dir
  obtain ⟨lvl,nz,r,l,neigh⟩ := tip
  let p := front t i
  let u := p - arriving t i
  have nu : u ∈ neighbors (hist t) p := by
    rw [show neighbors (hist t) p={u} from neigh]
    simp
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · apply mem_biUnion.mpr
    refine ⟨p,(vtx _ _).mpr ⟨u,nu⟩,?_⟩
    dsimp only
    rw [if_pos ⟨by rw [neigh];simp,nz,r,l⟩]
    refine mem_biUnion.mpr ⟨u,nu,mem_image.mpr ⟨d,List.mem_toFinset.mpr ?_,rfl⟩⟩
    change d ∈ branchDirs (p - (p - arriving t i))
    rwa [sub_sub_cancel]
  · intro h
    have now := orient h
    rw [neigh,mem_singleton] at now
    exact diff (add_left_cancel (now.trans (sub_eq_add_neg _ _)))
  · rintro ⟨_,h⟩
    rw [opp] at h
    have a := (invariant t).extent _ ((vtx _ _).mpr ⟨_,orient h⟩)
    rw [swap] at h
    have b := (invariant t).extent _ ((vtx _ _).mpr ⟨_,orient h⟩)
    dsimp [bound] at a b
    omega

def touches (t : ℕ) (e : Edge) : Prop :=
  e.1.1+e.1.2=level t ∨ e.2.1+e.2.2=level t
instance touchDec (t : ℕ) (e : Edge) : Decidable (touches t e) := by
  unfold touches
  infer_instance
def actual (t : ℕ) := (addedEdges (hist t)).filter (touches t)

theorem forwardIncluded {t : ℕ} (ht : 2 ≤ t) : modelAt t ⊆ actual t := by
  intro e he
  have src := (emitted ht _).mpr he
  apply mem_filter.mpr
  constructor
  · rw [hist,clearEveryStage]
    exact openProposal ht src
  · obtain ⟨p,u,d,tip,_,rfl⟩ := src
    unfold touches mkEdge
    split
    · exact .inl tip.1
    · exact .inr tip.1

end NarrowFront

-- The endpoint test also sees arrivals from lower levels. Such an arrival
-- must be a northeast diagonal sent from exactly two levels below.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 NarrowBridge NarrowInvariant NarrowPascal

def Behind (t : ℕ) (p u : Point) : Prop :=
  p.1+p.2+2=level t ∧ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1 ∧
    Hot (hist t) (structureAt t) p u ∧ (p-u = (1,0) ∨ p-u=(0,1))

def Extra (t : ℕ) (e : Edge) : Prop :=
  t%2=1 ∧ ∃ p u : Point, Behind t p u ∧ mkEdge p (p+(1,1))=e

lemma necessary {t : ℕ} (ht : 2 ≤ t) {e : Edge}
    (h : e ∈ actual t) : e ∈ modelAt t ∨ Extra t e := by
  obtain ⟨he,mark⟩ := mem_filter.mp h
  have offer : e ∈ freeCandidates (hist t) := by
    unfold hist at he ⊢
    rwa [clearEveryStage] at he
  obtain ⟨p,hp,fan⟩ := mem_biUnion.mp (mem_filter.mp offer).1
  dsimp only at fan
  split at fan
  case isFalse => simp at fan
  next allowed =>
    obtain ⟨u,hu,choice⟩ := mem_biUnion.mp fan
    obtain ⟨d,hd,rfl⟩ := mem_image.mp choice
    have dir := List.mem_toFinset.mp hd
    obtain ⟨one,nz,a,b⟩ := allowed
    have near : neighbors (hist t) p = {u} := by
      obtain ⟨v,hv⟩ := card_eq_one.mp one
      rw [hv,mem_singleton] at hu
      rwa [hu]
    by_cases lev : p.1+p.2=level t
    · exact .inl ((emitted ht _).mp ⟨p,u,d,⟨lev,nz,a,b,near⟩,dir,rfl⟩)
    have grow : hist t = structureAt t ∪ addedEdges (structureAt t) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      rfl
    have fresh := freshOfFree grow (clearEveryStage t) one nz a b hu dir offer
    have top : p.1+d.1 + (p.2+d.2) = level t := by
      unfold touches mkEdge at mark
      split at mark <;> dsimp only at mark <;> tauto
    have lim := (invariant t).extent p hp
    obtain ⟨direction,parity⟩ := (invariant t).lit p fresh nz u hu
    have step : t%2=1 ∧ p.1+p.2+2=level t ∧ d=(1,1) ∧
        (p-u = (1,0) ∨ p-u=(0,1)) := by
      simp only [branchDirs] at dir
      split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at dir <;>
        rcases dir with rfl|rfl <;> simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,true_and,and_true] <;>
        dsimp [bound,directed,color] at top direction parity lim <;> omega
    obtain ⟨odd,gap,rfl,axis⟩ := step
    exact .inr ⟨odd,p,u,⟨gap,nz,a,b,⟨fresh,near⟩,axis⟩,rfl⟩

theorem allEven (t : ℕ) (ht : 2 ≤ t) (even : t%2=0) : actual t = modelAt t := by
  refine Subset.antisymm ?_ (forwardIncluded ht)
  intro e he
  rcases necessary ht he with front|other
  · exact front
  · have := other.1
    omega

lemma timeEq (k j : ℕ) (hj : j ≤ 6) :
    let n := 2^(k+4)-j
    let t := n-2
    2 ≤ t ∧ t+1=n-1 ∧ (n+n/2-1:ℕ) = level t ∧ modelAt t = model k j ∧
      row t=2^(k+3)-1-j/2 ∧ t%2=j%2 := by
  have big : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  dsimp [model,modelAt,level,row]
  rw [pow_succ' (2:ℕ) (k+3)]
  have r : (2*2^(k+3)-j-2+1)/2 = 2^(k+3)-1-j/2 := by omega
  have o : (2*2^(k+3)-j-2)%2 = j%2 := by omega
  rw [r,o]
  exact ⟨by omega,by omega,by omega,rfl,rfl,rfl⟩

theorem evenOffsets (k j : ℕ) (hj : j ≤ 6) (even : j%2=0) :
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
        e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))) = model k j := by
  obtain ⟨ht,clock,lvl,m,_,o⟩ := timeEq k j hj
  have eq := allEven _ ht (o.trans even)
  unfold actual hist touches at eq
  simpa only [clock,← lvl,m] using eq

end NarrowFront

-- The second layer is exactly two units below the forward slant.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 NarrowBridge NarrowInvariant NarrowPascal

def Ready (t : ℕ) (v u : Point) : Prop :=
  v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1 ∧ Hot (hist t) (structureAt t) v u

def Launch (t : ℕ) (v w : Point) : Prop :=
  ∃ u, Ready t v u ∧ w-v ∈ branchDirs (v-u)

lemma launchProfile {t : ℕ} {v w : Point} (fire : Launch t v w) :
    bound t v ∧ color t v ∧ directed (t+1) w v := by
  obtain ⟨u,ready,turn⟩ := fire
  obtain ⟨nz,_,_,past,near⟩ := ready
  have m : u ∈ neighbors (hist t) v := by rw [near]; simp
  have b := (invariant t).extent v ((vtx _ _).mpr ⟨u,m⟩)
  have on := (invariant t).lit v past nz u m
  have d := (goodTurn (d:=w-v) b on turn).2.1
  change directed (t+1) (v+(w-v)) v at d
  rw [add_sub_cancel] at d
  exact ⟨b,on.2,d⟩

lemma linked {t : ℕ} (ht : 1 ≤ t) {v w : Point}
    (na : w ∉ vertices (hist t)) (h : v ∈ neighbors (hist (t+1)) w) :
    Launch t v w := by
  have e := (nNear _ _ _).mp h
  rw [swap,growN,mem_union] at e
  have free := e.resolve_left (fun f => na ((vtx _ _).mpr ⟨v,by
    rw [nNear,swap]; exact f⟩))
  obtain ⟨p,_,fan⟩ := mem_biUnion.mp (mem_filter.mp free).1
  dsimp only at fan
  split at fan
  case isFalse => simp at fan
  next act =>
    obtain ⟨u,hu,choice⟩ := mem_biUnion.mp fan
    obtain ⟨d,hd,eq⟩ := mem_image.mp choice
    have a : mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates (hist t) := by rwa [eq]
    have grow : hist t = structureAt t ∪ addedEdges (structureAt t) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      rfl
    have neg := freshOfFree grow (clearEveryStage _) act.1 act.2.1 act.2.2.1 act.2.2.2
      hu (List.mem_toFinset.mp hd) a
    have hp : p≠w := fun bad => na (bad ▸ (vtx _ _).mpr ⟨u,hu⟩)
    have px : p=v ∧ p+d=w := by
      change mkEdge p (p+d) = mkEdge v w at eq
      rcases order p (p+d) with l|l <;> rcases order v w with r|r <;>
        rw [l,r,Prod.mk.injEq] at eq <;> tauto
    have n : neighbors (hist t) p={u} := by
      obtain ⟨z,hz⟩ := card_eq_one.mp act.1
      rw [hz,mem_singleton] at hu
      rwa [hu]
    rw [← px.1,← px.2]
    refine ⟨u,⟨act.2.1,act.2.2.1,act.2.2.2,neg,n⟩,?_⟩
    rw [add_sub_cancel_left]
    exact List.mem_toFinset.mp hd

lemma deepBound {m : ℕ} {v w : Point} (he : mkEdge v w ∈ hist (m+1)) :
    v.1+v.2 ≤ level m ∨ w.1+w.2 ≤ level m := by
  rw [growN,mem_union] at he
  rcases he with h|h
  · exact .inl ((invariant m).extent _ ((vtx _ _).mpr ⟨w,orient h⟩)).2.2
  · obtain ⟨p,q,old,_,eq,_⟩ := NarrowInvariant.proposed (invariant m) h
    have lim := ((invariant m).extent _ old).2.2
    rcases order v w with l|l <;> rcases order p q with r|r <;>
      rw [l,r,Prod.mk.injEq] at eq <;> rw [eq.1,eq.2] <;> tauto

lemma crossedBefore {m : ℕ} (odd : (m+1)%2=1) {v w : Point}
    (he : mkEdge v w ∈ hist (m+1)) (diag : isDiag (mkEdge v w) = true) :
    mkEdge v w ∈ hist m := by
  rw [growN,mem_union] at he
  apply he.resolve_right
  intro h
  obtain ⟨p,q,_,_,eq,_,dir,_⟩ := NarrowInvariant.proposed (invariant m) h
  rw [eq,dg] at diag
  dsimp [directed] at dir
  omega

lemma highOpen {t : ℕ} (ht : 2 ≤ t) {v w : Point}
    (high : level t ≤ w.1+w.2) (na : w ∉ vertices (hist t))
    (fire : Launch t v w) : v ∈ neighbors (hist (t+1)) w := by
  rw [nNear,swap,growN,mem_union]
  right
  have profile := launchProfile fire
  obtain ⟨u,⟨nz,a,b,_,near⟩,dir⟩ := fire
  have nu : u ∈ neighbors (hist t) v := by rw [near];simp
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · apply mem_biUnion.mpr
    refine ⟨v,(vtx _ _).mpr ⟨u,nu⟩,?_⟩
    dsimp only
    rw [if_pos ⟨by rw [near];simp,nz,a,b⟩]
    exact mem_biUnion.mpr ⟨u,nu,mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,by simp⟩⟩
  · exact fun e => na ((vtx _ _).mpr ⟨v,by rw [nNear,swap];exact e⟩)
  · rintro ⟨diag,cross⟩
    rw [dg] at diag
    rw [opp] at cross
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm 2 m] at cross
    have odd : (m+1+1)%2=1 := by
      dsimp [directed] at profile
      omega
    have alt : isDiag (mkEdge (v.1,w.2) (w.1,v.2))=true :=
      (dg _ _).mpr ⟨diag.1,Ne.symm diag.2⟩
    have low := deepBound (crossedBefore odd cross alt)
    dsimp [directed,level] at profile high low
    omega

lemma highIff {t : ℕ} (ht : 2 ≤ t) {v w : Point} (high : level t ≤ w.1+w.2)
    (na : w ∉ vertices (hist t)) :
    v ∈ neighbors (hist (t+1)) w ↔ Launch t v w :=
  ⟨linked (by omega) na,highOpen ht high na⟩

def lit (r : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ Nat.choose r i.toNat % 2=1
def F (r : ℕ) (i : ℤ) : Point := ((r:ℤ)+i,2*(r:ℤ)-i)
def D (r : ℕ) (i : ℤ) : Point := ((r:ℤ)+i-1,2*(r:ℤ)-i-1)
def Contact (r : ℕ) (i : ℤ) : Prop := ∃ u, Behind (2*r-1) (D r i) u
def Vacant (r : ℕ) (i : ℤ) : Prop := ¬lit (r-1) (i-1) ∧ ¬lit (r-1) i

lemma litRange {r : ℕ} {i : ℤ} (b : lit r i) : 0 ≤ i ∧ i ≤ (r:ℤ) := by
  obtain ⟨lo,b⟩ := b
  refine ⟨lo,?_⟩
  by_contra bad
  rw [Nat.choose_eq_zero_of_lt (show r < i.toNat by omega)] at b
  omega

lemma xorLit {r : ℕ} (hr : 1 ≤ r) (i : ℤ) :
    lit r i ↔ Xor (lit (r-1) (i-1)) (lit (r-1) i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  unfold lit
  rw [← bitChoose,← bitChoose,← bitChoose]
  have eq := FrontSource.Slant.bit_succ_ne_zero r (2*i-((r+1:ℕ):ℤ))
  rw [show 2*i-((r+1:ℕ):ℤ)-1 = 2*(i-1)-(r:ℤ) by omega,
      show 2*i-((r+1:ℕ):ℤ)+1 = 2*i-(r:ℤ) by omega] at eq
  unfold Xor
  simp only [not_ne_iff]
  exact eq.trans (by tauto)

lemma rowF {r : ℕ} (hr : 1 ≤ r) : row (2*r-1)=r := by dsimp [row]; omega
lemma frontF {r : ℕ} (hr : 1 ≤ r) (i : ℤ) : front (2*r-1) i = F r i := by
  apply Prod.ext <;> dsimp [front,F] <;> omega
lemma levelF {r : ℕ} (hr : 1 ≤ r) : level (2*r-1)=3*(r:ℤ) := by dsimp [level]; omega
lemma uniqueF {r : ℕ} {i j : ℤ} : F r i = F r j ↔ i=j := by simp [F,Prod.ext_iff]
lemma windowF {r : ℕ} (hr : 1 ≤ r) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (r:ℤ)) :
    W (slant (2*r-1) i) := by dsimp [W,slant]; omega

open FrontSource.Slant in
lemma emptyF {r : ℕ} (hr : 2 ≤ r) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (r:ℤ)) :
    F r i ∉ vertices (hist (2*r-1)) ↔ Vacant r i := by
  let m := 2*r-2
  have eq : 2*r-1=m+1 := by dsimp [m]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  have ev : m%2=0 := by dsimp [m]; omega
  have prev : row m=r-1 := by dsimp [row,m]; omega
  have agr := (project (2*r-1) (by omega)).seen (windowF (by omega) lo hi)
  rw [translated,frontF (by omega)] at agr
  rw [← agr,eq,vtx]
  have law (v : Point) : v ∈ neighbors (P (m+1)) (slant (m+1) i) ↔
      ∃ b, v=slant m b ∧ lit (r-1) b ∧ (i=b ∨ i=b+1) := by
    have h : v ∈ neighbors (P (m+1)) (slant (m+1) i) ↔
        ∃ b, v=slant m b ∧ (neighbors (P m) (slant m b)).card = 1 ∧
          (if m%2=0 then i=b ∨ i=b+1 else i=b) := slant_neighbors hm i v
    simp only [if_pos ev] at h
    rw [h]
    apply exists_congr
    intro b
    apply and_congr_right
    intro _
    exact and_congr_left' ((leafKey hm b).trans (by rw [prev]; rfl))
  constructor
  · intro no
    constructor
    · exact fun h => no ⟨_,(law _).mpr ⟨_,rfl,h,.inr (by omega)⟩⟩
    · exact fun h => no ⟨_,(law _).mpr ⟨_,rfl,h,.inl rfl⟩⟩
  · rintro ⟨a,b⟩ ⟨v,hv⟩
    obtain ⟨u,_,act,hu⟩ := (law _).mp hv
    rcases hu with h|h
    · exact b (h.symm ▸ act)
    · have e : i-1 = u := by omega
      exact a (e.symm ▸ act)

lemma Dfresh {r : ℕ} (hr : 2 ≤ r) (i : ℤ) : D r i ∉ vertices (hist (2*r-2)) := by
  let t := 2*r-3
  have clock : 2*r-2=t+1 := by dsimp [t];omega
  rw [clock,growN]
  have low : D r i ∉ vertices (hist t) := by
    intro h
    have ext := ((invariant t).extent _ h).2.2
    dsimp [D,level,t] at ext
    omega
  intro h
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp h
  rcases mem_union.mp he with m|m
  · exact low (mem_biUnion.mpr ⟨_,m,hp⟩)
  obtain ⟨p,q,old,_,rfl,_,_,col⟩ := NarrowInvariant.proposed (invariant t) m
  have ne : D r i ≠ p := fun e => low (e.symm ▸ old)
  have same : D r i=q := by
    rcases order p q with h|h <;> rw [h] at hp <;>
      simp only [mem_insert,mem_singleton] at hp <;> tauto
  rw [← same] at col
  dsimp [color,D,level,t] at col
  omega

lemma litNat (r i : ℕ) : lit r i ↔ i ∈ live r := by
  simp only [lit,Int.toNat_natCast,live,mem_filter,mem_range]
  constructor
  · rintro ⟨_,b⟩
    refine ⟨?_,b⟩
    by_contra bad
    rw [Nat.choose_eq_zero_of_lt (show r < i by omega)] at b
    omega
  · exact fun h => ⟨by omega,h.2⟩

lemma eastLit (r i : ℕ) : east r i ↔ lit (r-1) ((i:ℤ)-1) := by
  unfold east lit
  rw [show ((i:ℤ)-1).toNat=i-1 by omega]
  omega

lemma Fhead {r : ℕ} (hr : 2 ≤ r) (i : ℤ) (u : Point) :
    Ready (2*r-1) (F r i) u ↔
      (lit (r-1) (i-1) ∧ ¬lit (r-1) i ∧ F r i - u=(1,0)) ∨
      (¬lit (r-1) (i-1) ∧ lit (r-1) i ∧ F r i - u=(0,1)) := by
  have pos : 1 ≤ r := by omega
  have odd : (2*r-1)%2≠0 := by omega
  have ht : 2 ≤ 2*r-1 := by omega
  have atLevel : (F r i).1+(F r i).2=level (2*r-1) := by
    rw [← frontF pos]
    exact onLevel _ _
  have tip : Ready (2*r-1) (F r i) u ↔ ActualTip (2*r-1) (F r i) u := by
    have absent := fresh (t:=2*r-1) (by omega) i
    rw [frontF pos] at absent
    unfold Ready ActualTip Hot
    tauto
  rw [tip,actualTips ht]
  simp only [arriving,if_neg odd,rowF pos,frontF pos,uniqueF]
  constructor
  · rintro ⟨j,hj,rfl,rfl⟩
    rw [sub_sub_cancel]
    have bin := (xorLit pos _).mp ((litNat _ _).mpr hj)
    by_cases a : east r j
    · rw [if_pos a]
      have yes := (eastLit _ _).mp a
      exact .inl ⟨yes,by unfold Xor at bin;tauto,rfl⟩
    · rw [if_neg a]
      have no := mt (eastLit _ _).mpr a
      exact .inr ⟨no,by unfold Xor at bin;tauto,rfl⟩
  · intro h
    have litI : lit r i := by rw [xorLit pos]; unfold Xor; tauto
    have le := litRange litI
    have eq : (i.toNat:ℤ) = i := by omega
    refine ⟨i.toNat,(litNat r _).mp (by rwa [eq]),eq.symm,?_⟩
    rw [eq]
    have litE := eastLit r i.toNat
    rw [eq] at litE
    rcases h with ⟨p,_,dir⟩|⟨p,_,dir⟩
    · rw [if_pos (litE.mpr p),← dir,sub_sub_cancel]
    · rw [if_neg (mt litE.mp p),← dir,sub_sub_cancel]

lemma Flaunch {r : ℕ} (hr : 2 ≤ r) (i j : ℤ) :
    Launch (2*r-1) (F r j) (F r i) ↔
      (j=i-1 ∧ lit (r-1) (i-2) ∧ ¬lit (r-1) (i-1)) ∨
      (j=i+1 ∧ ¬lit (r-1) i ∧ lit (r-1) (i+1)) := by
  constructor
  · rintro ⟨u,h,dir⟩
    rcases (Fhead hr _ _).mp h with ⟨a,b,m⟩|⟨a,b,m⟩
    · rw [m] at dir
      simp [F,branchDirs,Prod.ext_iff] at dir
      have e : j=i-1 := by omega
      subst j
      rw [show i-1-1=i-2 by omega] at a
      exact .inl ⟨rfl,a,b⟩
    · rw [m] at dir
      simp [F,branchDirs,Prod.ext_iff] at dir
      have e : j=i+1 := by omega
      subst j
      rw [show i+1-1=i by omega] at a
      exact .inr ⟨rfl,a,b⟩
  · rintro (⟨rfl,a,b⟩|⟨rfl,a,b⟩)
    · refine ⟨F r (i-1)-(1,0),(Fhead hr _ _).mpr (.inl ⟨?_,b,by simp⟩),?_⟩
      · rwa [show i-1-1=i-2 by omega]
      · rw [sub_sub_cancel]
        simp [F,branchDirs,Prod.ext_iff]
    · refine ⟨F r (i+1)-(0,1),(Fhead hr _ _).mpr (.inr ⟨?_,b,by simp⟩),?_⟩
      · rwa [show i+1-1=i by omega]
      · rw [sub_sub_cancel]
        simp [F,branchDirs,Prod.ext_iff]

lemma Dlaunch {r : ℕ} (hr : 2 ≤ r) (i : ℤ) :
    Launch (2*r-1) (D r i) (F r i) ↔ Contact r i := by
  have diag : F r i - D r i = (1,1) := by
    apply Prod.ext <;> dsimp [F,D] <;> omega
  constructor
  · rintro ⟨u,h,dir⟩
    obtain ⟨nz,a,b,old,near⟩ := h
    have step := ((invariant (2*r-1)).lit (D r i) old nz u (by rw [near];simp)).1
    refine ⟨u,?_,nz,a,b,⟨old,near⟩,?_⟩
    · rw [levelF (by omega)]
      dsimp [D]
      omega
    · rw [diag] at dir
      simp only [branchDirs,Prod.fst_sub,Prod.snd_sub] at dir
      split_ifs at dir <;> simp [Prod.ext_iff] at dir ⊢ <;> dsimp [directed] at step <;> omega
  · rintro ⟨u,_,nz,a,b,hot,axis⟩
    refine ⟨u,⟨nz,a,b,hot⟩,?_⟩
    rw [diag]
    rcases axis with axis|axis <;> rw [axis] <;> decide

lemma arrivalF {r : ℕ} (hr : 2 ≤ r) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (r:ℤ))
    (vac : Vacant r i) (p : Point) :
    p ∈ neighbors (hist (2*r)) (F r i) ↔
      (p=F r (i-1) ∧ lit (r-1) (i-2)) ∨
      (p=F r (i+1) ∧ lit (r-1) (i+1)) ∨
      (p=D r i ∧ Contact r i) := by
  have hclock : 2*r-1+1=2*r := by omega
  have old := (emptyF hr lo hi).mpr vac
  have htop : level (2*r-1) ≤ (F r i).1+(F r i).2 := by
    rw [levelF (by omega)]
    dsimp [F]; omega
  have arrival := highIff (v:=p) (by omega) htop old
  rw [hclock] at arrival
  rw [arrival]
  obtain ⟨a,b⟩ := vac
  constructor
  · intro fire
    obtain ⟨lim,_,dir⟩ := launchProfile fire
    have choices : p=F r (i-1) ∨ p=F r (i+1) ∨ p=D r i := by
      dsimp [directed,bound,F] at dir lim
      rw [levelF (by omega)] at lim
      simp only [F,D,Prod.ext_iff]
      omega
    rcases choices with rfl|rfl|rfl
    · have now := (Flaunch hr _ _).mp fire
      exact .inl ⟨rfl,now.resolve_right (fun h => by omega) |>.2.1⟩
    · have now := (Flaunch hr _ _).mp fire
      exact .inr (.inl ⟨rfl,now.resolve_left (fun h => by omega) |>.2.2⟩)
    · exact .inr (.inr ⟨rfl,(Dlaunch hr _).mp fire⟩)
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (Flaunch hr _ _).mpr (.inl ⟨rfl,h,a⟩)
    · exact (Flaunch hr _ _).mpr (.inr ⟨rfl,b,h⟩)
    · exact (Dlaunch hr _).mpr h

end NarrowFront

-- Transitions between the first and second layers.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 NarrowBridge NarrowInvariant NarrowPascal

def Reached (r : ℕ) (i : ℤ) (u : Point) : Prop :=
  (lit (r-1) (i-2) ∧ ¬lit (r-1) (i+1) ∧ ¬Contact r i ∧ u=F r (i-1)) ∨
  (¬lit (r-1) (i-2) ∧ lit (r-1) (i+1) ∧ ¬Contact r i ∧ u=F r (i+1)) ∨
  (¬lit (r-1) (i-2) ∧ ¬lit (r-1) (i+1) ∧ Contact r i ∧ u=D r i)

lemma oneOfThree {α : Type} [DecidableEq α] {S : Finset α} {a b c : α}
    {A B C : Prop} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (mem : ∀ z, z ∈ S ↔ (z=a ∧ A) ∨ (z=b ∧ B) ∨ (z=c ∧ C)) (u : α) :
    S={u} ↔ (A ∧ ¬B ∧ ¬C ∧ u=a) ∨ (¬A ∧ B ∧ ¬C ∧ u=b) ∨ (¬A ∧ ¬B ∧ C ∧ u=c) := by
  constructor
  · intro eq
    rw [eq] at mem
    simp only [mem_singleton] at mem
    have atU := (mem u).mp rfl
    have pa : A → a=u := fun h => (mem a).mpr (.inl ⟨rfl,h⟩)
    have pb : B → b=u := fun h => (mem b).mpr (.inr (.inl ⟨rfl,h⟩))
    have pc : C → c=u := fun h => (mem c).mpr (.inr (.inr ⟨rfl,h⟩))
    rcases atU with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
    · exact .inl ⟨g,mt pb (Ne.symm ab),mt pc (Ne.symm ac),rfl⟩
    · exact .inr (.inl ⟨mt pa ab,g,mt pc (Ne.symm bc),rfl⟩)
    · exact .inr (.inr ⟨mt pa ac,mt pb bc,g,rfl⟩)
  · intro h
    ext z
    rw [mem,mem_singleton]
    rcases h with ⟨a,b,c,rfl⟩|⟨a,b,c,rfl⟩|⟨a,b,c,rfl⟩ <;> simp [a,b,c]

lemma readyF {r : ℕ} (hr : 2 ≤ r) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (r:ℤ))
    (u : Point) :
    Ready (2*r) (F r i) u ↔ Vacant r i ∧ Reached r i u := by
  have act : F r i ≠ (0,0) ∧ (F r i).1 ≤ 2*(F r i).2 ∧ (F r i).2 ≤ 2*(F r i).1 := by
    simp [F,Prod.ext_iff]
    omega
  have old : hist (2*r-1) = structureAt (2*r) := by
    unfold hist
    rw [show 2*r-1+1=2*r by omega]
  unfold Ready Hot
  rw [← old,emptyF hr lo hi]
  rw [and_iff_right act.1,and_iff_right act.2.1,and_iff_right act.2.2]
  apply and_congr_right
  intro vac
  exact oneOfThree (by simp [F,Prod.ext_iff];omega) (by simp [F,D,Prod.ext_iff];omega)
    (by simp [F,D,Prod.ext_iff];omega) (arrivalF hr lo hi vac) u

def rightward (r : ℕ) (i : ℤ) : Prop :=
  Vacant r i ∧ ¬lit (r-1) (i+1) ∧ Xor (lit (r-1) (i-2)) (Contact r i)
def upward (r : ℕ) (i : ℤ) : Prop :=
  Vacant r i ∧ ¬lit (r-1) (i-2) ∧ Xor (lit (r-1) (i+1)) (Contact r i)

lemma turnsF {r : ℕ} (hr : 2 ≤ r) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (r:ℤ)) :
    (Launch (2*r) (F r i) (D (r+1) (i+1)) ↔ rightward r i) ∧
    (Launch (2*r) (F r i) (D (r+1) i) ↔ upward r i) := by
  have a : F r i - F r (i-1) = (1,-1) := by apply Prod.ext <;> dsimp [F] <;> omega
  have b : F r i - F r (i+1) = (-1,1) := by apply Prod.ext <;> dsimp [F] <;> omega
  have c : F r i - D r i = (1,1) := by apply Prod.ext <;> dsimp [F,D] <;> omega
  have e : D (r+1) (i+1) - F r i = (1,0) := by apply Prod.ext <;> dsimp [F,D] <;> omega
  have n : D (r+1) i - F r i = (0,1) := by apply Prod.ext <;> dsimp [F,D] <;> omega
  unfold Launch rightward upward Xor
  simp only [readyF hr lo hi,Reached,e,n]
  constructor
  · constructor
    · rintro ⟨u,⟨v,⟨p,q,s,rfl⟩|⟨p,q,s,rfl⟩|⟨p,q,s,rfl⟩⟩,d⟩
      · exact ⟨v,q,.inl ⟨p,s⟩⟩
      · simp [b,branchDirs] at d
      · exact ⟨v,q,.inr ⟨s,p⟩⟩
    · rintro ⟨v,q,⟨p,s⟩|⟨s,p⟩⟩
      · exact ⟨_,⟨v,.inl ⟨p,q,s,rfl⟩⟩,by rw [a];decide⟩
      · exact ⟨_,⟨v,.inr (.inr ⟨p,q,s,rfl⟩)⟩,by rw [c];decide⟩
  · constructor
    · rintro ⟨u,⟨v,⟨p,q,s,rfl⟩|⟨p,q,s,rfl⟩|⟨p,q,s,rfl⟩⟩,d⟩
      · simp [a,branchDirs] at d
      · exact ⟨v,p,.inl ⟨q,s⟩⟩
      · exact ⟨v,p,.inr ⟨s,q⟩⟩
    · rintro ⟨v,p,⟨q,s⟩|⟨s,q⟩⟩
      · exact ⟨_,⟨v,.inr (.inl ⟨p,q,s,rfl⟩)⟩,by rw [b];decide⟩
      · exact ⟨_,⟨v,.inr (.inr ⟨p,q,s,rfl⟩)⟩,by rw [c];decide⟩

lemma axisOpen {r : ℕ} {v w : Point}
    (na : w ∉ vertices (hist (2*r)))
    (fire : Launch (2*r) v w) : v ∈ neighbors (hist (2*r+1)) w := by
  rw [nNear,swap,growN,mem_union]
  right
  have profile := (launchProfile fire).2.2
  obtain ⟨u,⟨nz,a,b,_,near⟩,dir⟩ := fire
  have nu : u ∈ neighbors (hist (2*r)) v := by rw [near];simp
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · apply mem_biUnion.mpr
    refine ⟨v,(vtx _ _).mpr ⟨u,nu⟩,?_⟩
    dsimp only
    rw [if_pos ⟨by rw [near];simp,nz,a,b⟩]
    exact mem_biUnion.mpr ⟨u,nu,mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,by simp⟩⟩
  · exact fun e => na ((vtx _ _).mpr ⟨v,by rw [nNear,swap];exact e⟩)
  · rintro ⟨diag,_⟩
    rw [dg] at diag
    dsimp [directed] at profile
    omega

lemma evenCannotDrop {r : ℕ} (hr : 2 ≤ r) {p q : Point}
    (fire : Launch (2*r) p q) (height : q.1+q.2+1=level (2*r)) :
    q-p=(1,0) ∨ q-p=(0,1) := by
  have profile := launchProfile fire
  have notTop : p.1+p.2≠level (2*r) := by
    intro h
    obtain ⟨u,⟨nz,a,b,_,near⟩,dir⟩ := fire
    obtain ⟨i,_,hp,hu⟩ := (actualTips (t:=2*r) (by omega) p u).mp ⟨h,nz,a,b,near⟩
    rw [← hp,arriving,if_pos (by omega)] at hu
    rw [hu,sub_sub_cancel] at dir
    simp [branchDirs,Prod.ext_iff] at dir
    omega
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
  dsimp [directed,bound] at profile
  omega

lemma DnotOld {r : ℕ} (hr : 2 ≤ r) (i : ℤ) :
    D (r+1) i ∉ vertices (hist (2*r)) := by
  have h := Dfresh (r:=r+1) (by omega) i
  rwa [show 2*(r+1)-2=2*r by omega] at h

lemma arrivalD {r : ℕ} (hr : 2 ≤ r) {i : ℤ} (lo : 1 ≤ i) (hi : i ≤ (r:ℤ))
    (p : Point) :
    p ∈ neighbors (hist (2*r+1)) (D (r+1) i) ↔
      (p=F r (i-1) ∧ rightward r (i-1)) ∨ (p=F r i ∧ upward r i) := by
  have seen := DnotOld hr i
  have reach := (turnsF hr (i:=i-1) (by omega) (by omega)).1
  rw [show i-1+1=i by omega] at reach
  have rise := (turnsF hr (i:=i) (by omega) hi).2
  constructor
  · intro h
    have fire := linked (by omega) seen h
    have dir := evenCannotDrop hr fire (by dsimp [D,level];omega)
    have cases : p=F r (i-1) ∨ p=F r i := by
      simp only [D,F,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at dir ⊢
      omega
    rcases cases with rfl|rfl
    · exact .inl ⟨rfl,reach.mp fire⟩
    · exact .inr ⟨rfl,rise.mp fire⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact axisOpen seen (reach.mpr h)
    · exact axisOpen seen (rise.mpr h)

lemma innerD {r : ℕ} {i : ℤ} (h : Contact r i) : 1 ≤ i ∧ i < (r:ℤ) := by
  obtain ⟨_,_,_,a,b,_⟩ := h
  dsimp [D] at a b
  omega

theorem contactStep {r : ℕ} (hr : 2 ≤ r) (i : ℤ) :
    Contact (r+1) i ↔
      1 ≤ i ∧ i ≤ (r:ℤ) ∧ Xor (rightward r (i-1)) (upward r i) := by
  have neq : F r (i-1) ≠ F r i := by rw [Ne,uniqueF];omega
  have clock : 2*(r+1)-1=2*r+1 := by omega
  constructor
  · intro c
    obtain ⟨lo,hi⟩ := innerD c
    have bound : i≤(r:ℤ) := by omega
    refine ⟨lo,bound,?_⟩
    obtain ⟨u,_,_,_,_,⟨_,near⟩,_⟩ := c
    rw [clock] at near
    have law := arrivalD hr lo bound
    rw [near] at law
    have both := (law u).mp (mem_singleton_self u)
    rcases both with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl ⟨h,fun y => neq (mem_singleton.mp ((law _).mpr (.inr ⟨rfl,y⟩))).symm⟩
    · exact .inr ⟨h,fun y => neq (mem_singleton.mp ((law _).mpr (.inl ⟨rfl,y⟩)))⟩
  · rintro ⟨lo,hi,x⟩
    have u : ∃ p, neighbors (hist (2*r+1)) (D (r+1) i)={p} ∧
        (D (r+1) i-p=(1,0) ∨ D (r+1) i-p=(0,1)) := by
      rcases x with ⟨a,b⟩|⟨b,a⟩
      · refine ⟨F r (i-1),?_,.inl ?_⟩
        · ext p
          simp [arrivalD hr lo hi,a,b]
        · apply Prod.ext <;> dsimp [D,F] <;> omega
      · refine ⟨F r i,?_,.inr ?_⟩
        · ext p
          simp [arrivalD hr lo hi,a,b]
        · apply Prod.ext <;> dsimp [D,F] <;> omega
    obtain ⟨p,near,dir⟩ := u
    refine ⟨p,?_,?_,?_,?_,⟨?_,by rw [clock];exact near⟩,dir⟩
    · rw [levelF (by omega)]
      dsimp [D];omega
    · simp [D,Prod.ext_iff];omega
    · dsimp [D];omega
    · dsimp [D];omega
    · rw [clock]
      exact DnotOld hr i

end NarrowFront

-- An odd Pascal row duplicates the preceding even row entry by entry.
-- After two steps the unmatched tangential arrivals cancel in pairs.
namespace NarrowFront
open Finset OMA.S_oeis_a194443 NarrowBridge NarrowInvariant NarrowPascal

lemma litEven {n : ℕ} (even : n%2=0) {i : ℤ} (odd : i%2=1) : ¬lit n i := by
  rintro ⟨lo,ok⟩
  have step : Nat.choose n i.toNat % 2 =
      Nat.choose (n%2) (i.toNat%2) * Nat.choose (n/2) (i.toNat/2) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
  rw [step,even,show i.toNat%2=1 by omega] at ok
  simp at ok

lemma litPair {n : ℕ} (odd : n%2=1) (i : ℤ) :
    lit n i ↔ if i%2=0 then lit (n-1) i else lit (n-1) (i-1) := by
  rw [xorLit (by omega)]
  by_cases e : i%2=0
  · rw [if_pos e]
    have no : ¬lit (n-1) (i-1) := litEven (by omega) (by omega)
    simp [Xor,no]
  · rw [if_neg e]
    have no : ¬lit (n-1) i := litEven (by omega) (by omega)
    simp [Xor,no]

def Quiet (r : ℕ) : Prop := ∀ i, ¬Contact r i

lemma contactAtEven {r : ℕ} (hr : 2 ≤ r) (odd : r%2=1) (q : Quiet r)
    (i : ℤ) (lo : 1 ≤ i) (hi : i ≤ (r:ℤ)) :
    Contact (r+1) i ↔ i%2=1 ∧ ¬lit (r-1) (i-1) ∧
      Xor (lit (r-1) (i-3)) (lit (r-1) (i+1)) := by
  rw [contactStep hr]
  unfold rightward upward Vacant
  rw [show i-1-1=i-2 by omega,show i-1-2=i-3 by omega,show i-1+1=i by omega]
  by_cases e : i%2=1
  · have a : ¬lit (r-1) (i-2) := litEven (by omega) (by omega)
    have b : ¬lit (r-1) i := litEven (by omega) (by omega)
    simp only [a,b,q (i-1),q i,e,lo,hi,Xor]
    tauto
  · have a : ¬lit (r-1) (i-3) := litEven (by omega) (by omega)
    have b : ¬lit (r-1) (i+1) := litEven (by omega) (by omega)
    simp [a,b,q (i-1),q i,e,Xor]

lemma cannotFire {r : ℕ} (hr : 2 ≤ r) (odd : r%2=1) (q : Quiet r)
    (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ (r:ℤ)+1) :
    ¬rightward (r+1) i ∧ ¬upward (r+1) i := by
  unfold rightward upward Vacant
  simp only [Nat.add_sub_cancel]
  by_cases vac : ¬lit r (i-1) ∧ ¬lit r i
  case neg => tauto
  have b : i≠0 := by
    intro h
    apply vac.2
    rw [h]
    simp [lit]
  have c : i≠(r:ℤ)+1 := by
    intro h
    apply vac.1
    rw [h]
    simp [lit]
  rw [contactAtEven hr odd q i (by omega) (by omega)]
  rw [litPair odd (i-2),litPair odd (i+1),litPair odd (i-1),litPair odd i]
  rw [litPair odd (i-1),litPair odd i] at vac
  by_cases e : i%2=1
  · simp only [if_neg (show (i-2)%2≠0 by omega),if_pos (show (i+1)%2=0 by omega),
      if_pos (show (i-1)%2=0 by omega),
      show i-2-1=i-3 by omega,e,Xor] at vac ⊢
    tauto
  · simp only [if_pos (show (i-2)%2=0 by omega),if_neg (show (i+1)%2≠0 by omega),
      if_neg (show (i-1)%2≠0 by omega),if_pos (show i%2=0 by omega),
      show i-1-1=i-2 by omega,show i+1-1=i by omega,e,Xor] at vac ⊢
    tauto

lemma quietNext {r : ℕ} (hr : 2 ≤ r) (odd : r%2=1) (q : Quiet r) : Quiet (r+2) := by
  intro i h
  obtain ⟨lo,hi,b⟩ := (contactStep (r:=r+1) (by omega) i).mp h
  have e := (cannotFire hr odd q (i-1) (by omega) (by omega)).1
  have n := (cannotFire hr odd q i (by omega) (by omega)).2
  unfold Xor at b
  tauto

lemma quietThree : Quiet 3 := by
  intro i h
  have b := innerD h
  have opt : i=1 ∨ i=2 := by omega
  obtain ⟨u,_,_,_,_,⟨_,near⟩,_⟩ := h
  have one := congrArg Finset.card near
  rw [card_singleton] at one
  rcases opt with rfl|rfl
  · exact (by decide +kernel : (neighbors (hist (2*3-1)) (D 3 1)).card ≠ 1) one
  · exact (by decide +kernel : (neighbors (hist (2*3-1)) (D 3 2)).card ≠ 1) one

lemma quietOdd (r : ℕ) (hr : 3 ≤ r) (odd : r%2=1) : Quiet r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases a : r=3
    · rw [a]; exact quietThree
    have q := ih (r-2) (by omega) (by omega) (by omega)
    have z := quietNext (by omega) (by omega) q
    rwa [Nat.sub_add_cancel (show 2 ≤ r by omega)] at z

private lemma binary (n i : ℕ) :
    Nat.choose n i % 2 = 1 ↔ i%2 ≤ n%2 ∧ Nat.choose (n/2) (i/2) % 2 = 1 := by
  have h : Nat.choose n i % 2 =
      Nat.choose (n%2) (i%2) * Nat.choose (n/2) (i/2) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
  rw [h]
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a <;>
    rcases (show i%2=0 ∨ i%2=1 by omega) with b|b <;>
    rw [a,b] <;> norm_num

private lemma full (k i : ℕ) (hi : i < 2^k) : Nat.choose (2^k-1) i % 2 = 1 := by
  induction k generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    decide
  | succ k ih =>
    have hk : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ'] at hi ⊢
    rw [binary,show (2*2^k-1)/2=2^k-1 by omega]
    exact ⟨by omega,ih _ (by omega)⟩

lemma quartLit (k : ℕ) (i : ℤ) :
    lit (2^(k+3)-4) i ↔ 0 ≤ i ∧ i ≤ ((2^(k+3)-4:ℕ):ℤ) ∧ i%4=0 := by
  have h : (2:ℕ)^(k+3)=4*2^(k+1) := by
    rw [pow_succ',pow_succ' (2:ℕ) (k+1)]
    ring
  have hk : 0 < (2:ℕ)^(k+1) := by positivity
  constructor
  · intro l
    obtain ⟨a,b⟩ := litRange l
    have lo := (binary _ _).mp l.2
    have hi := ((binary _ _).mp lo.2).1
    exact ⟨a,b,by omega⟩
  · rintro ⟨a,b,c⟩
    refine ⟨a,?_⟩
    rw [binary,binary ((2^(k+3)-4)/2) (i.toNat/2),
        show (2^(k+3)-4)/2/2=2^(k+1)-1 by omega]
    exact ⟨by omega,by omega,full (k+1) _ (by omega)⟩

lemma almostQuiet (k : ℕ) : Quiet (2^(k+3)-2) := by
  have big : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  have h : (2:ℕ)^(k+3)=4*2^(k+1) := by
    rw [pow_succ',pow_succ' (2:ℕ) (k+1)]
    ring
  let r := (2:ℕ)^(k+3)-3
  have odd : r%2=1 := by dsimp [r];omega
  have hr : 3 ≤ r := by dsimp [r];omega
  rw [show 2^(k+3)-2 = r+1 by dsimp [r];omega]
  intro i c
  have lim := innerD c
  have z := (contactAtEven (by omega) odd (quietOdd r hr odd) i lim.1 (by omega)).mp c
  have pair := z.2.2
  rw [show r-1 = 2^(k+3)-4 by dsimp [r];omega,quartLit,quartLit] at pair
  unfold Xor at pair
  dsimp [r] at lim
  omega

theorem oddRows {t : ℕ} (ht : 2 ≤ t) (odd : t%2=1) (q : Quiet (row t)) :
    actual t = modelAt t := by
  refine Subset.antisymm ?_ (forwardIncluded ht)
  intro e he
  rcases necessary ht he with h|⟨_,p,u,h,_⟩
  · exact h
  exfalso
  let r := row t
  have hr : 1 ≤ r := by dsimp [r,row]; omega
  have eq : 2*r-1 = t := by dsimp [r,row]; omega
  have sum := h.1
  have e1 := levelF hr
  rw [eq] at e1
  let i := p.1-(r:ℤ)+1
  have p0 : D r i=p := by apply Prod.ext <;> dsimp [D,i] <;> omega
  apply q i
  change Contact r i
  unfold Contact
  rw [eq,p0]
  exact ⟨u,h⟩

lemma specialQuiet (k j : ℕ) (hj : j ≤ 6) (odd : j%2=1) :
    Quiet (2^(k+3)-1-j/2) := by
  have big : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  have h : (2:ℕ)^(k+3)=2*2^(k+2) := pow_succ' _ _
  by_cases a : j=3
  · rw [show 2^(k+3)-1-j/2=2^(k+3)-2 by omega]
    exact almostQuiet k
  · exact quietOdd _ (by omega) (by omega)

theorem allOffsets : AppliedNarrow.RealFront := by
  intro k j hj
  by_cases even : j%2=0
  · exact evenOffsets k j hj even
  obtain ⟨ht,clock,lvl,m,ri,o⟩ := timeEq k j hj
  have eq := oddRows ht (by omega) (by rw [ri];exact specialQuiet k j hj (by omega))
  unfold actual hist touches at eq
  simpa only [clock,← lvl,m] using eq

theorem frontNumbers : AppliedNarrow.H1 := AppliedNarrow.sufficient allOffsets

theorem axesZero : (∀ k : ℕ,
    let n : ℕ := 2^(k+4)
    let l := n+n/2-1
    let m : ℕ := 2^(k+3)
    let P (i : ℕ) : Point := ((m:ℤ)+i,(n:ℤ)-1-i)
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
        e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))) =
      (range m).image (fun i => (P i,P i+(1,0))) ∪
      (range m).image (fun i => (P i,P i+(0,1)))) := by
  intro k
  dsimp only
  let m := (2:ℕ)^(k+3)
  have pos : 0 < m := by dsimp [m];positivity
  have liveAll : live (m-1) = range m := by
    ext i
    rw [live,mem_filter,mem_range,mem_range]
    exact ⟨fun h => by omega,fun h => ⟨by omega,full (k+3) i h⟩⟩
  have loc (i : ℕ) :
      front (2*m-2) i = ((m:ℤ)+i,((2^(k+4):ℕ):ℤ)-1-i) := by
    rw [pow_succ' (2:ℕ) (k+3)]
    change front (2*m-2) i = ((m:ℤ)+i,((2*m:ℕ):ℤ)-1-i)
    apply Prod.ext <;> dsimp [front] <;> omega
  have eq := allOffsets k 0 (by decide)
  dsimp only [Nat.sub_zero] at eq
  rw [eq]
  change axes (2*m-2) (m-1) = _
  have chart (v : Pt) : axisEdge (2*m-2) v =
      fun i : ℕ => (((m:ℤ)+i,((2^(k+4):ℕ):ℤ)-1-i),
                    ((m:ℤ)+i,((2^(k+4):ℕ):ℤ)-1-i)+v) := by
    funext i
    rw [axisEdge,loc]
  rw [axes,liveAll,chart,chart]

end NarrowFront

theorem OMA.solution : OMA.R_oeis_a194443_R2.H1 := by
  exact ⟨NarrowFront.frontNumbers,NarrowFront.axesZero⟩
