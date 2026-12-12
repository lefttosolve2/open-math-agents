import OMAReductions.R_oeis_a194693_R3
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262196
-- The A194433 model of @julianibarz, the frontier of @sturdy4days
-- and the chamber geometry of @avivorly supply the plus process.
-- The corner is the union of a small wide wedge and a clipped axial
-- room. Their only common new edge is the odd-time boundary nozzle.
-- See desk notes 1449451 (@chikchikchak), 2404644, 2406772, PLAN 2452943.

namespace WideSource.Seed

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

end WideSource.Seed

namespace WideSource.Frontier

open WideSource.Seed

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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @WideSource.Frontier.turn_mk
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
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @WideSource.Frontier.turn_four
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @WideSource.Frontier.turn_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @WideSource.Frontier.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @WideSource.Frontier.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have rot_inj : Function.Injective rot := @WideSource.Frontier.rot_inj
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @WideSource.Frontier.turn_mk
  have rot_inj : Function.Injective rot := @WideSource.Frontier.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @WideSource.Frontier.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @WideSource.Frontier.dirs_turn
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @WideSource.Frontier.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @WideSource.Frontier.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @WideSource.Frontier.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @WideSource.Frontier.raw_canon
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @WideSource.Frontier.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @WideSource.Frontier.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @WideSource.Frontier.opp_turn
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
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @WideSource.Frontier.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @WideSource.Frontier.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @WideSource.Frontier.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @WideSource.Frontier.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @WideSource.Frontier.raw_unit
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @WideSource.Frontier.added_invariants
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @WideSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @WideSource.Frontier.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @WideSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @WideSource.Frontier.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @WideSource.Frontier.mem_mirrored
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @WideSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @WideSource.Frontier.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @WideSource.Frontier.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @WideSource.Frontier.dirs_mirror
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
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @WideSource.Frontier.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @WideSource.Frontier.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @WideSource.Frontier.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @WideSource.Frontier.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @WideSource.Frontier.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @WideSource.Frontier.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @WideSource.Frontier.opp_mirrored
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @WideSource.Frontier.added_mirror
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @WideSource.Frontier.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @WideSource.Frontier.bound_next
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @WideSource.Frontier.bounds_at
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @WideSource.Frontier.bounds_at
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
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @WideSource.Frontier.tip_neighbors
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @WideSource.Frontier.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @WideSource.Frontier.raw_from_tip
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @WideSource.Frontier.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @WideSource.Frontier.raw_from_tip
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
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @WideSource.Frontier.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @WideSource.Frontier.axial_tip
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
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @WideSource.Frontier.local_turn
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @WideSource.Frontier.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @WideSource.Frontier.free_origin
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
      (_h : e ∈ rawCandidates S), UnitEdge e := @WideSource.Frontier.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @WideSource.Frontier.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @WideSource.Frontier.opposite_changes_color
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @WideSource.Frontier.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @WideSource.Frontier.free_origin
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
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @WideSource.Frontier.raw_of_proposes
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @WideSource.Frontier.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @WideSource.Frontier.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @WideSource.Frontier.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @WideSource.Frontier.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @WideSource.Frontier.next_color_formula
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @WideSource.Frontier.stages_from_two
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @WideSource.Frontier.stages_from_two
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @WideSource.Frontier.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @WideSource.Frontier.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @WideSource.Frontier.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))
end WideSource.Frontier

namespace Chamber1

/-
Omar E. Pol proposed the A194433 conjecture for the D-toothpick rule described in A194432.
@julianibarz formalized the model in #53783.
The parent reduction by @sturdy4days in #124808 provides the dyadic boundary and age lemmas.
-/

section

namespace ToothpickGrowth
open WideSource.Seed WideSource.Frontier

end ToothpickGrowth
end

section

namespace ToothpickGrowth.Room
namespace FencesFacts
end FencesFacts
open FencesFacts
open WideSource.Seed WideSource.Frontier

private theorem FencesFacts.nextContains (t : ℕ) : structureAt t ⊆ structureAt (t+1) := by
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t => rw [structure_next (by omega : 1 ≤ t+1)]; exact Finset.subset_union_left

theorem histories {i j : ℕ} (time : i≤j) : structureAt i ⊆ structureAt j := by
  induction j, time using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact ih.trans (nextContains j)
def Adjacent (p w : Point) : Prop := -1≤p.1-w.1 ∧ p.1-w.1≤1 ∧ -1≤p.2-w.2 ∧ p.2-w.2≤1
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room.Primary
open WideSource.Seed WideSource.Frontier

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
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open WideSource.Seed WideSource.Frontier Primary

def beam (n : ℕ) : Point := (n,(n:ℤ)/2)

/-- The beam separates accepted edges for every clock. The unique candidate
between strict opposite sides is the other diagonal of an already determined wire link. -/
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

end ToothpickGrowth.Room.Frozen.Sector
end
end Chamber1

section
-- Interior tips of the plus process project to the wedge (desk note 2404644).
open WideSource.Seed WideSource.Frontier
open Chamber1.ToothpickGrowth.Room.Frozen.Sector

namespace WideTransfer

def D (p : Point) : Prop := 2*p.1 ≤ p.2 ∧ -(2*p.1) ≤ p.2
def Inside (p : Point) : Prop := p.1 < p.2/2 ∧ -p.1 < p.2/2

theorem rotate {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (-q.2,q.1) ∈ neighbors (structureAt t) (-p.2,p.1) := by
  have a := structure_invariants t
  have b := neighbors_turn a.1 a.2.1 p
  dsimp only at b
  rw [b]
  exact Finset.mem_image.mpr ⟨q,h,rfl⟩

theorem reflect {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (q.1,-q.2) ∈ neighbors (structureAt t) (p.1,-p.2) := by
  have b := neighbors_mirror (b := true) (stage_reflection true t) (structure_invariants t).2.1 p
  dsimp only at b
  rw [b]
  exact Finset.mem_image.mpr ⟨q,h,rfl⟩

theorem swapxy {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (q.2,q.1) ∈ neighbors (structureAt t) (p.2,p.1) := by
  simpa only [neg_neg] using rotate (reflect h)

private theorem keep {t : ℕ} {p q : Point}
    (h : q ∈ neighbors (structureAt t) p) (l : 2 ≤ p.1) (b : p.2 < p.1/2) :
    q.2 ≤ q.1/2 := by
  have a := structure_invariants t
  have n := unit_neighbor a.2.2 h
  have e := (neighbor_mk a.2.1 p q).mp h
  by_contra! hi
  exact (noCrossBeam (t := t) (p := p) (q := q) (by omega) b hi n) e

theorem interiorNeighbors {t : ℕ} {p q : Point} (i : Inside p)
    (h : q ∈ neighbors (structureAt t) p) : D q := by
  have u := swapxy h
  have v := reflect u
  unfold Inside at i
  have a : q.1 ≤ q.2/2 := keep u (by dsimp; omega) i.1
  have b : -q.1 ≤ q.2/2 := keep v (by dsimp; omega) i.2
  unfold D
  omega
end WideTransfer
end
-- The elementary edge identities and the parity strategy are from the A194433 reduction by @sturdy4days.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
namespace LiveWide
open OMA.S_oeis_a194693 Finset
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

theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm
theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)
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
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind
def goes (S : Finset Edge) (p u : Point) : Prop :=
  neighbors S p = {u} ∧ p ≠ (0,0) ∧ 2*|p.1| ≤ p.2
def Can (S : Finset Edge) : Prop := ∀ e ∈ S, mkEdge e.1 e.2 = e
def UnitD (d : Point) : Prop :=
  -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ d ≠ 0

theorem incident {S : Finset Edge} {p q : Point} (h : mkEdge p q ∈ S) :
    q ∈ neighbors S p := by
  refine (neighbor_iff _ _ _).mpr ⟨_, h, ?_⟩
  rcases mk_cases p q with e|e <;> simp [e]

theorem appears {S : Finset Edge} {p q : Point} (h : mkEdge p q ∈ S) :
    p ∈ vertices S := (vertex_iff _ _).mpr ⟨q,incident h⟩

theorem goes.inc {S : Finset Edge} {p q : Point} (h : goes S p q) :
    q ∈ neighbors S p := h.1.symm ▸ mem_singleton_self q

theorem goes.seen {S : Finset Edge} {p q : Point} (h : goes S p q) :
    p ∈ vertices S := (vertex_iff _ _).mpr ⟨q,h.inc⟩

theorem incmono {S T : Finset Edge} {p q : Point} (h : S ⊆ T) (g : q ∈ neighbors S p) :
    q ∈ neighbors T p := by
  obtain ⟨e,he,w⟩ := (neighbor_iff _ _ _).mp g
  exact (neighbor_iff _ _ _).mpr ⟨e,h he,w⟩

theorem vmono {S T : Finset Edge} (h : S ⊆ T) : vertices S ⊆ vertices T := by
  intro p hp
  obtain ⟨q,hq⟩ := (vertex_iff _ _).mp hp
  exact (vertex_iff _ _).mpr ⟨q,incmono h hq⟩

theorem raw_iff {S : Finset Edge} {e : Edge} :
    e ∈ rawCandidates S ↔ ∃ p u d, goes S p u ∧ d ∈ branchDirs (p-u) ∧ mkEdge p (p+d) = e := by
  simp only [rawCandidates,mem_biUnion]
  constructor
  · rintro ⟨p, _, h⟩
    split at h
    next cond =>
      obtain ⟨u, hu, hm⟩ := mem_biUnion.mp h
      obtain ⟨d, hd, eq⟩ := mem_image.mp hm
      obtain ⟨v,hv⟩ := card_eq_one.mp cond.1
      rw [hv,mem_singleton] at hu
      subst v
      exact ⟨p,u,d,⟨hv,cond.2⟩,List.mem_toFinset.mp hd,eq⟩
    next => simp at h
  · rintro ⟨p,u,d,h,hd,rfl⟩
    refine ⟨p,h.seen,?_⟩
    rw [if_pos ⟨by rw [h.1, card_singleton],h.2⟩]
    exact mem_biUnion.mpr ⟨u,h.inc,mem_image.mpr ⟨d,List.mem_toFinset.mpr hd,rfl⟩⟩

theorem add_raw {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) : e ∈ rawCandidates S :=
  (mem_filter.mp (mem_filter.mp h).1).1

theorem add_can (S : Finset Edge) : Can (addedEdges S) := by
  intro e he
  obtain ⟨p,u,d,_,_,rfl⟩ := raw_iff.mp (add_raw he)
  exact canon_mk _ _

theorem next {n : ℕ} (hn : 1 ≤ n) : structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem grows : Monotone structureAt := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n; exact empty_subset _
  rw [next (by omega : 1 ≤ n)]
  exact subset_union_left

theorem can (n : ℕ) : Can (structureAt n) := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      intro e he
      simp only [structureAt,seed,mem_singleton] at he
      subst e
      exact canon_mk _ _
    rw [next (by omega : 1 ≤ n)]
    intro e he
    exact (mem_union.mp he).elim (ih e) (add_can _ e)
end LiveWide

namespace LiveWide
open OMA.S_oeis_a194693 Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
-- Adaptation of the free-candidate parity argument to the wedge with its fixed origin.
theorem turn {p q d : Point} (h : UnitD (p-q)) (hd : d ∈ branchDirs (p-q)) :
    UnitD d ∧ p+d ≠ q ∧
    ((d.1 ≠ 0 ∧ d.2 ≠ 0) ↔ ¬(p.1 ≠ q.1 ∧ p.2 ≠ q.2)) := by
  simp only [UnitD, Prod.fst_sub, Prod.snd_sub, ne_eq, Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  simp only [branchDirs, Prod.fst_sub, Prod.snd_sub] at hd
  split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd <;>
    rcases hd with rfl|rfl <;>
    simp only [UnitD,Prod.ext_iff,ne_eq,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
      not_true_eq_false,and_false,false_and,and_true,true_and,false_iff,not_not] <;> omega

theorem unit_neg {p q : Point} (h : UnitD (p-q)) : UnitD (q-p) := by
  simp only [UnitD,Prod.fst_sub,Prod.snd_sub,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at *
  omega

theorem incidence {u v p q : Point} (e : mkEdge p q = mkEdge u v) :
    (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  rcases mk_cases p q with a|a <;> rcases mk_cases u v with b|b <;>
    rw [a,b,Prod.mk.injEq] at e <;> tauto

theorem union_inc {S T : Finset Edge} {p q : Point} :
    q ∈ neighbors (S ∪ T) p ↔ q ∈ neighbors S p ∨ q ∈ neighbors T p := by
  simp only [neighbor_iff,mem_union]
  grind

theorem unit {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) : UnitD (p-q) := by
  induction n generalizing p q with
  | zero => simp [structureAt,neighbors] at h
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [neighbor_mk (can _)] at h
      simp only [structureAt,seed,mem_singleton] at h
      rcases incidence h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold UnitD <;> decide
    rw [LiveWide.next (by omega : 1 ≤ n), union_inc] at h
    rcases h with t|t
    · exact ih t
    rw [neighbor_mk (add_can _)] at t
    obtain ⟨v,u,d,g,hd,eq⟩ := raw_iff.mp (add_raw t)
    have hh : UnitD (v+d-v) := by rw [add_sub_cancel_left]; exact (turn (ih g.inc) hd).1
    rcases incidence eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact unit_neg hh
    · exact hh

theorem new_parent {n : ℕ} (hn : 1 ≤ n) {p q : Point} (h : q ∈ neighbors (structureAt (n+1)) p)
    (new : p ∉ vertices (structureAt n)) :
    ∃ u d, goes (structureAt n) q u ∧ d ∈ branchDirs (q-u) ∧
      mkEdge q (q+d) ∈ freeCandidates (structureAt n) ∧ p = q+d := by
  rw [LiveWide.next hn,union_inc] at h
  rcases h with h|h
  · exact False.elim (new ((vertex_iff _ _).mpr ⟨q,h⟩))
  rw [neighbor_mk (add_can _)] at h
  have fr := (mem_filter.mp h).1
  obtain ⟨v,u,d,g,hd,eq⟩ := raw_iff.mp (add_raw h)
  rcases incidence eq.symm with ⟨rfl,rfl⟩|⟨hp,hq⟩
  · exact False.elim (new g.seen)
  subst q
  rw [← eq] at fr
  exact ⟨u,d,g,hd,fr,hp⟩

theorem bound {n : ℕ} {p : Point} (h : p ∈ vertices (structureAt n)) :
    |p.1| ≤ n ∧ |p.2| ≤ n := by
  induction n generalizing p with
  | zero => simp [structureAt,vertices] at h
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [structureAt,seed,vertices,singleton_biUnion] at h
      change p ∈ ({(0,0),(0,1)} : Finset Point) at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> decide
    by_cases old : p ∈ vertices (structureAt n)
    · have := ih old; omega
    obtain ⟨q,hq⟩ := (vertex_iff _ _).mp h
    obtain ⟨u,d,g,hd,_,hp⟩ := new_parent (by omega) hq old
    have a := ih g.seen
    have b := unit hq
    simp only [UnitD,Prod.fst_sub,Prod.snd_sub] at b
    simp only [abs_le] at a ⊢
    omega

theorem recent_step {n : ℕ} (hn : 1 ≤ n)
    (ok : addedEdges (structureAt n) = freeCandidates (structureAt n))
    {p u d : Point} (h : goes (structureAt (n+1)) p u) (hd : d ∈ branchDirs (p-u))
    (hf : mkEdge p (p+d) ∈ freeCandidates (structureAt (n+1))) :
    p ∉ vertices (structureAt n) := by
  intro old
  have sub := grows (Nat.le_succ n)
  have one : ∀ w, w ∈ neighbors (structureAt n) p → w = u := fun w hw =>
    mem_singleton.mp (h.1 ▸ incmono sub hw : w ∈ ({u} : Finset Point))
  obtain ⟨w, hw⟩ := (vertex_iff _ _).mp old
  have g : goes (structureAt n) p u := by
    refine ⟨?_,h.2⟩
    ext z
    rw [mem_singleton]
    exact ⟨one z,fun eq => (by rw [eq,←one w hw]; exact hw)⟩
  obtain ⟨_,miss,cross⟩ := mem_filter.mp hf
  have add : mkEdge p (p+d) ∈ addedEdges (structureAt n) := by
    rw [ok]
    exact mem_filter.mpr ⟨raw_iff.mpr ⟨p,u,d,g,hd,rfl⟩,fun a => miss (sub a),
      fun a => cross ⟨a.1,sub a.2⟩⟩
  exact miss (by rw [LiveWide.next hn]; exact mem_union_right _ add)

def hue (n : ℕ) : ℤ := (((n+1)/2:ℕ):ℤ)%2
def Paint (n : ℕ) : Prop := ∀ {p q : Point}, q ∈ neighbors (structureAt n) p →
  p ∉ vertices (structureAt (n-1)) → p ≠ (0,0) →
  (p.1+p.2)%2 = hue n ∧ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ↔ n%2 = 0)

def Young (n : ℕ) : Prop := ∀ {p u d : Point}, goes (structureAt n) p u →
  d ∈ branchDirs (p-u) → mkEdge p (p+d) ∈ freeCandidates (structureAt n) →
  p ∉ vertices (structureAt (n-1))

theorem paint_step {n : ℕ} (hn : 1 ≤ n) (old : Young n) (col : Paint n)
    {p q : Point} (h : q ∈ neighbors (structureAt (n+1)) p)
    (new : p ∉ vertices (structureAt n)) :
    (p.1+p.2)%2 = hue (n+1) ∧ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ↔ (n+1)%2 = 0) := by
  obtain ⟨u,d,g,hd,hf,rfl⟩ := new_parent hn h new
  obtain ⟨co,axis⟩ := col g.inc (old g hd hf) g.2.1
  obtain ⟨ud,_,tr⟩ := turn (unit g.inc) hd
  simp only [UnitD,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,hue,Prod.fst_add,Prod.snd_add] at ud co ⊢
  omega

theorem allfree {n : ℕ} (young : Young n) (col : Paint n) :
    addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  ext e
  rw [addedEdges,mem_filter]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨p,q,d,g,hd,rfl⟩ := raw_iff.mp (mem_filter.mp h).1
  rintro ⟨diag,opp⟩
  obtain ⟨v,u,b,g',hb,hb'⟩ := raw_iff.mp (mem_filter.mp opp).1
  have hv := col g'.inc (young g' hb (by rwa [hb'])) g'.2.1
  have hp := col g.inc (young g hd h) g.2.1
  have ud := (turn (unit g.inc) hd).1
  rw [diag_mk] at diag
  rw [opp_mk] at hb'
  simp only [Bool.and_eq_true,bne_iff_ne,Prod.fst_add,Prod.snd_add] at diag
  simp only [UnitD] at ud
  rcases incidence hb' with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at hv <;>
    simp only [Prod.fst_add,Prod.snd_add] at hv <;> omega

theorem colored {n : ℕ} (hn : 1 ≤ n) : Young n ∧ Paint n := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨fun _ _ _ => by simp [structureAt,vertices],?_⟩
    intro p q h _ pos
    rw [neighbor_mk (can _)] at h
    simp only [structureAt,seed,mem_singleton] at h
    rcases incidence h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (pos rfl)
    · unfold hue; decide
  | succ n hn ih =>
    exact ⟨fun g hd hf => recent_step hn (allfree ih.1 ih.2) g hd hf,
      fun h new _ => paint_step hn ih.1 ih.2 h new⟩

theorem free_eq (n : ℕ) : addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  by_cases hz : n = 0
  · subst n; decide +kernel
  exact allfree (colored (by omega : 1 ≤ n)).1 (colored (by omega : 1 ≤ n)).2

theorem recent {n : ℕ} (hn : 1 ≤ n) {p u d : Point} (h : goes (structureAt n) p u)
    (hd : d ∈ branchDirs (p-u)) (hf : mkEdge p (p+d) ∈ freeCandidates (structureAt n)) :
    p ∉ vertices (structureAt (n-1)) :=
  (colored hn).1 h hd hf

end LiveWide
/- The two boundary paths in the wide wedge are obtained by rotating the
   A194433 frontier of @sturdy4days (reduction R1). The interior barrier is
   WideTransfer.interiorNeighbors from the A194696 projection argument. -/
namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

abbrev X : ℕ → Finset Edge := WideSource.Seed.structureAt
abbrev Xadded : Finset Edge → Finset Edge := WideSource.Seed.addedEdges
abbrev Xfree : Finset Edge → Finset Edge := WideSource.Seed.freeCandidates
abbrev Cap (p : Point) : Prop := 2*|p.1| ≤ p.2
abbrev Deep := WideTransfer.Inside

def b (n : ℕ) : Point := ((n:ℤ)/2,n)
def rim (s : Bool) (n : ℕ) : Point := (if s then -((n:ℤ)/2) else (n:ℤ)/2,n)

theorem cap_iff {p : Point} : Cap p ↔ WideTransfer.D p := by
  simp only [Cap,WideTransfer.D,abs_eq_max_neg]
  omega

theorem rim_cap (s : Bool) (n : ℕ) : Cap (rim s n) := by
  cases s <;> simp [rim,Cap,abs_eq_max_neg] <;> omega

theorem rim_split {p : Point} (hc : Cap p) (hne : p ≠ (0,0)) :
    Deep p ∨ ∃ (s : Bool) (y : ℕ), 1 ≤ y ∧ p = rim s y := by
  by_cases h : Deep p
  · exact Or.inl h
  simp only [Deep,WideTransfer.Inside] at h
  simp only [Cap,abs_eq_max_neg] at hc
  simp only [ne_eq, Prod.ext_iff] at hne
  right
  by_cases hh : 0 ≤ p.1
  · refine ⟨false, p.2.toNat, by omega, ?_⟩
    simp only [rim,Bool.false_eq_true,if_false,Prod.ext_iff]; omega
  · refine ⟨true, p.2.toNat, by omega, ?_⟩
    simp only [rim,if_true,Prod.ext_iff]; omega

theorem xcan (n : ℕ) : Can (X n) :=
  (WideSource.Frontier.structure_invariants n).2.1

theorem xnext {n : ℕ} (hn : 1 ≤ n) : X (n+1) = X n ∪ Xadded (X n) :=
  WideSource.Frontier.structure_next hn

theorem xfree_eq (n : ℕ) : Xadded (X n) = Xfree (X n) :=
  WideSource.Frontier.no_same_stage_cross n

theorem xgrows : Monotone X := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n=0
  · subst n; exact empty_subset _
  rw [xnext (by omega : 1 ≤ n)]
  exact subset_union_left

theorem xSwap {t : ℕ} {p q : Point} (h : q ∈ neighbors (X t) p) :
    (q.2,q.1) ∈ neighbors (X t) (p.2,p.1) :=
  WideTransfer.swapxy h

theorem xFlip {t : ℕ} {p q : Point} (h : q ∈ neighbors (X t) p) :
    (-q.1,q.2) ∈ neighbors (X t) (-p.1,p.2) :=
  WideTransfer.swapxy (WideTransfer.reflect (WideTransfer.swapxy h))

theorem xSeenY {t : ℕ} {p : Point} (h : p ∈ vertices (X t)) : p.2 ≤ t := by
  obtain ⟨q,hq⟩ := (vertex_iff _ _).mp h
  have a : (p.2,p.1) ∈ vertices (X t) := (vertex_iff _ _).mpr ⟨_, xSwap hq⟩
  exact (WideSource.Frontier.vertex_bound a).1

theorem xTipRight {n : ℕ} (hn : 1 ≤ n) (q : Point) :
    q ∈ neighbors (X n) (b n) ↔ q = b (n-1) := by
  have a : neighbors (X n) (n, (n:ℤ)/2) = {((n:ℤ)-1, ((n:ℤ)-1)/2)} :=
    WideSource.Frontier.tip_neighbors (WideSource.Frontier.peak_link n hn)
  have id : q ∈ neighbors (X n) (b n) ↔ (q.2,q.1) ∈ neighbors (X n) (n,(n:ℤ)/2) :=
    ⟨fun h => xSwap (p:=b n) (q:=q) h,fun h => xSwap (p:=(n,(n:ℤ)/2)) (q:=(q.2,q.1)) h⟩
  rw [id,a,mem_singleton]
  simp only [b, Prod.ext_iff]
  omega

theorem xTip {s : Bool} {n : ℕ} (hn : 1 ≤ n) :
    neighbors (X n) (rim s n) = {rim s (n-1)} := by
  ext q
  rw [mem_singleton]
  cases s with
  | false => exact xTipRight hn q
  | true =>
    have id : q ∈ neighbors (X n) (rim true n) ↔ (-q.1,q.2) ∈ neighbors (X n) (b n) := by
      constructor <;> intro h <;> simpa only [rim,b,if_true,neg_neg] using xFlip h
    rw [id,xTipRight hn]
    simp only [rim,b,if_true,Prod.ext_iff]
    omega

theorem xEdge (s : Bool) {y n : ℕ} (hy : 1 ≤ y) (ht : y ≤ n) :
    mkEdge (rim s y) (rim s (y-1)) ∈ X n := by
  apply xgrows ht
  rw [← neighbor_mk (xcan y), xTip hy]
  exact mem_singleton_self _

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

/-- The wedge and the cross agree on all edges with two ends inside.
    Every edge of the wedge, including an exterior stub, belongs to the cross. -/
def Agree (n : ℕ) : Prop :=
  structureAt n ⊆ X n ∧ ∀ {p q : Point}, Cap p → Cap q →
    mkEdge p q ∈ X n → mkEdge p q ∈ structureAt n

theorem xNotOrigin {n : ℕ} {p u : Point} (h : neighbors (X n) p = {u}) :
    p ≠ (0,0) := by
  intro e
  subst p
  by_cases hn : n = 0
  · subst n
    exact (show neighbors (X 0) (0,0) = ∅ by decide).symm.trans h |>.symm
      |> singleton_ne_empty _
  have a : ((1,0) : Point) ∈ neighbors (X n) (0,0) :=
    incmono (xgrows (show 1 ≤ n by omega)) (by decide)
  have b' : ((0,1) : Point) ∈ neighbors (X n) (0,0) :=
    incmono (xgrows (show 1 ≤ n by omega)) (by decide)
  rw [h,mem_singleton] at a b'
  exact (show ((1,0) : Point) ≠ (0,1) by decide) (a.trans b'.symm)

theorem Agree.beam {n : ℕ} (h : Agree n) (s : Bool) {y : ℕ} (hy : 1 ≤ y) (ht : y ≤ n) :
    mkEdge (rim s y) (rim s (y-1)) ∈ structureAt n :=
  h.2 (rim_cap _ _) (rim_cap _ _) (xEdge s hy ht)

theorem Agree.deep {n : ℕ} (h : Agree n) {p : Point} (hc : Cap p) (hi : Deep p) :
    neighbors (structureAt n) p = neighbors (X n) p := by
  ext q
  refine ⟨incmono h.1,fun hq => ?_⟩
  have cq : Cap q := cap_iff.mpr (WideTransfer.interiorNeighbors hi hq)
  exact incident (h.2 hc cq ((neighbor_mk (xcan n) _ _).mp hq))

theorem Agree.fromX {n : ℕ} (h : Agree n) {p u : Point}
    (hc : Cap p) (hu : neighbors (X n) p = {u}) : goes (structureAt n) p u := by
  have hu' : goes (X n) p u := ⟨hu,xNotOrigin hu,hc⟩
  refine ⟨?_,hu'.2⟩
  rcases rim_split hc hu'.2.1 with hi | ⟨s,y,hy,rfl⟩
  · exact (h.deep hc hi).trans hu
  have ht : y ≤ n := by
    have a := xSeenY hu'.seen
    simp only [rim] at a
    omega
  have a := incident (h.beam s hy ht)
  have b' := incmono h.1 a
  rw [hu,mem_singleton] at b'
  subst u
  apply Subset.antisymm
  · rw [← hu]
    exact fun _ g => incmono h.1 g
  · exact singleton_subset_iff.mpr a

theorem Agree.locate {n : ℕ} (h : Agree n) {p u : Point}
    (hu : goes (structureAt n) p u) :
    neighbors (X n) p = {u} ∧ (Deep p ∨ ∃ s, 1 ≤ n ∧ p = rim s n ∧ u = rim s (n-1)) := by
  rcases rim_split hu.2.2 hu.2.1 with hi | ⟨s,y,hy,rfl⟩
  · exact ⟨(h.deep hu.2.2 hi).symm.trans hu.1,Or.inl hi⟩
  have ht : y ≤ n := by
    have a := xSeenY (vmono h.1 hu.seen)
    simp only [rim] at a
    omega
  have a := incident (h.beam s hy ht)
  rw [hu.1,mem_singleton] at a
  subst u
  by_cases e : y=n
  · subst y; exact ⟨xTip hy, Or.inr ⟨s,hy,rfl,rfl⟩⟩
  have c := h.beam s (show 1 ≤ y+1 by omega) (show y+1 ≤ n by omega)
  rw [Nat.add_sub_cancel,mk_swap] at c
  have d := incident c
  rw [hu.1,mem_singleton] at d
  have bad := congrArg Prod.snd d
  simp only [rim] at bad
  omega

theorem rim_delta {n : ℕ} (hn : 1 ≤ n) (s : Bool) :
    rim s n - rim s (n-1) = (if n%2=0 then (if s then -1 else 1) else 0, 1) := by
  cases s <;> simp only [rim, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega

theorem rim_dir {n : ℕ} (hn : 1 ≤ n) {s : Bool} {d : Point}
    (hd : d ∈ branchDirs (rim s n - rim s (n-1))) :
    (n%2 ≠ 0 ∧ (d = (1,1) ∨ d = (-1,1))) ∨
    (n%2 = 0 ∧ (d = (if s then -1 else 1,0) ∨ d = (0,1))) := by
  rw [rim_delta hn] at hd
  by_cases h : n%2=0
  · right
    refine ⟨h,?_⟩
    cases s <;> simpa [h,branchDirs] using hd
  · exact Or.inl ⟨h,by simpa [h,branchDirs] using hd⟩

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

theorem bothCorners {p d : Point} (hi : Deep p) (hd : UnitD d) :
    Cap (p.1,(p+d).2) ∧ Cap ((p+d).1,p.2) := by
  simp only [Deep,WideTransfer.Inside] at hi
  simp only [UnitD] at hd
  simp only [cap_iff,WideTransfer.D,Prod.fst_add,Prod.snd_add]
  omega

theorem rim_clear {s : Bool} {n : ℕ} (hn : 1 ≤ n) {d : Point}
    (hd : d ∈ branchDirs (rim s n - rim s (n-1))) :
    ¬(isDiag (mkEdge (rim s n) (rim s n + d)) = true ∧
      oppDiag (mkEdge (rim s n) (rim s n + d)) ∈ X n) := by
  rintro ⟨hdg,hx⟩
  rw [opp_mk] at hx
  have h := xSeenY (appears hx)
  rw [diag_mk] at hdg
  rcases rim_dir hn hd with ⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩ <;>
    simp [rim] at h hdg

theorem Agree.proposal {n : ℕ} (h : Agree n) {p u d : Point}
    (hu : goes (structureAt n) p u) (hd : d ∈ branchDirs (p-u))
    (hf : mkEdge p (p+d) ∈ freeCandidates (structureAt n)) :
    mkEdge p (p+d) ∈ Xfree (X n) := by
  obtain ⟨hx,hwhere⟩ := h.locate hu
  have ht := turn (unit hu.inc) hd
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · refine (WideSource.Frontier.raw_witness _ _).mpr ⟨p,vmono h.1 hu.seen,?_,u,
      incmono h.1 hu.inc,d,hd,rfl⟩
    change (neighbors (X n) p).card = 1
    rw [hx,card_singleton]
  · intro he
    have ha : p+d ∈ neighbors (X n) p := incident he
    rw [hx,mem_singleton] at ha
    exact ht.2.1 ha
  · change ¬(isDiag (mkEdge p (p+d)) = true ∧ oppDiag (mkEdge p (p+d)) ∈ X n)
    rcases hwhere with hi|⟨s,hn,rfl,rfl⟩
    · rintro ⟨hg,ho⟩
      refine (mem_filter.mp hf).2.2 ⟨hg,?_⟩
      rw [opp_mk] at ho ⊢
      have cc := bothCorners hi ht.1
      exact h.2 cc.1 cc.2 ho
    · exact rim_clear hn hd

theorem Agree.incl {n : ℕ} (h : Agree n) :
    addedEdges (structureAt n) ⊆ Xadded (X n) := by
  rw [xfree_eq,free_eq]
  intro e he
  obtain ⟨p,u,d,hg,hd,rfl⟩ := raw_iff.mp (mem_filter.mp he).1
  exact h.proposal hg hd he

theorem Agree.back {n : ℕ} (h : Agree n) {p q : Point} (cp : Cap p) (cq : Cap q)
    (hx : mkEdge p q ∈ Xadded (X n)) : mkEdge p q ∈ addedEdges (structureAt n) := by
  rw [xfree_eq] at hx
  rw [free_eq]
  obtain ⟨hr,hn,ho⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,fun he => hn (h.1 he),fun a => ho ⟨a.1,h.1 a.2⟩⟩
  obtain ⟨v,_,hc,u,hu,d,hd,hE⟩ := (WideSource.Frontier.raw_witness _ _).mp hr
  have eq : mkEdge v (v+d) = mkEdge p q := hE
  have cv : Cap v := by
    rcases incidence eq with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  change (neighbors (X n) v).card = 1 at hc
  change u ∈ neighbors (X n) v at hu
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  rw [hw,mem_singleton] at hu
  subst w
  exact raw_iff.mpr ⟨v,u,d,h.fromX cv hw,hd,eq⟩

theorem agree_one : Agree 1 := by
  constructor
  · intro e he
    change e ∈ seed at he
    simp only [seed,mem_singleton] at he
    subst e
    decide
  · intro p q cp cq h
    change mkEdge p q ∈ ({mkEdge 0 (1,0),mkEdge 0 (-1,0),
      mkEdge 0 (0,1),mkEdge 0 (0,-1)} : Finset Edge) at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h|h|h <;> rcases incidence h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | decide | (simp [Cap] at cp cq)

theorem agreement (n : ℕ) : Agree n := by
  induction n with
  | zero =>
    constructor
    · exact empty_subset _
    · intro p q _ _ h; exact h
  | succ n ih =>
    by_cases hn : n=0
    · subst n; exact agree_one
    have hn' : 1 ≤ n := by omega
    unfold Agree
    rw [LiveWide.next hn', xnext hn']
    constructor
    · exact union_subset_union ih.1 ih.incl
    · intro p q cp cq h
      exact mem_union.mpr ((mem_union.mp h).imp (ih.2 cp cq) (ih.back cp cq))

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

theorem edge {y n : ℕ} (hy : 1 ≤ y) (ht : y ≤ n) :
    mkEdge (b (y-1)) (b y) ∈ structureAt n := by
  rw [mk_swap]
  exact (agreement n).beam false hy ht

theorem tip {n : ℕ} (hn : 1 ≤ n) :
    goes (structureAt n) (b n) (b (n-1)) :=
  (agreement n).fromX (rim_cap false n) (xTip (s := false) hn)

theorem emit {n : ℕ} {p u d : Point} (hu : goes (structureAt n) p u)
    (hd : d ∈ branchDirs (p-u))
    (clear : ¬(isDiag (mkEdge p (p+d)) = true ∧ oppDiag (mkEdge p (p+d)) ∈ structureAt n)) :
    mkEdge p (p+d) ∈ addedEdges (structureAt n) := by
  rw [free_eq]
  refine mem_filter.mpr ⟨raw_iff.mpr ⟨p,u,d,hu,hd,rfl⟩,?_,clear⟩
  intro he
  have h := incident he
  rw [hu.1,mem_singleton] at h
  exact (turn (unit hu.inc) hd).2.1 h

theorem stub {j : ℕ} (hj : 1 ≤ j) :
    mkEdge (b (2*j)) ((j:ℤ)+1,2*(j:ℤ)) ∈ addedEdges (structureAt (2*j)) := by
  have hn : 1 ≤ 2*j := by omega
  have hd : ((1,0) : Point) ∈ branchDirs (b (2*j) - b (2*j-1)) := by
    change ((1,0) : Point) ∈ branchDirs (rim false (2*j) - rim false (2*j-1))
    rw [rim_delta hn]
    simp [branchDirs]
  have eq : ((j:ℤ)+1,2*(j:ℤ)) = b (2*j) + ((1,0) : Point) := by
    simp only [b,Prod.ext_iff,Prod.fst_add,Prod.snd_add]; omega
  rw [eq]
  apply emit (tip hn) hd
  rw [diag_mk]
  simp

theorem exits {n : ℕ} {p u d : Point} (h : goes (structureAt n) p u)
    (hd : d ∈ branchDirs (p-u)) (hf : mkEdge p (p+d) ∈ freeCandidates (structureAt n))
    (he : 2*(p+d).1 > (p+d).2) :
    ∃ j : ℕ, 1 ≤ j ∧ n = 2*j ∧ p = b n ∧ d = (1,0) := by
  rcases ((agreement n).locate h).2 with hi | ⟨s,hn,rfl,rfl⟩
  · have hn : 1 ≤ n := by
      have hh := bound h.seen
      unfold Deep WideTransfer.Inside at hi
      simp only [abs_eq_max_neg] at hh
      omega
    have hq : mkEdge p (p+d) ∈ X (n+1) := by
      rw [xnext hn,xfree_eq]
      exact mem_union_right _ ((agreement n).proposal h hd hf)
    exact (not_lt_of_ge (WideTransfer.interiorNeighbors hi (incident hq)).1 he).elim
  · rcases rim_dir hn hd with ⟨ho, h'⟩ | ⟨ho,h'⟩
    · rcases h' with rfl|rfl <;> cases s <;>
        simp only [rim,Bool.false_eq_true,if_false,if_true,Prod.fst_add,Prod.snd_add] at he <;> omega
    · rcases h' with rfl|rfl
      · cases s with
        | false => exact ⟨n/2, by omega, by omega, rfl, rfl⟩
        | true => simp only [rim,if_true,Prod.fst_add,Prod.snd_add] at he; omega
      · cases s <;> simp only [rim,Bool.false_eq_true,if_false,if_true,Prod.fst_add,Prod.snd_add] at he <;>
          omega

theorem outside {p q : Point} {n : ℕ} (h : q ∈ neighbors (structureAt n) p)
    (hx : 2*p.1 > p.2) :
    ∃ j : ℕ, 1 ≤ j ∧ 2*j+1 ≤ n ∧ p = ((j:ℤ)+1,2*(j:ℤ)) ∧ q = b (2*j) := by
  rw [neighbor_mk (can _)] at h
  induction n with
  | zero => simp [structureAt] at h
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [structureAt,seed,mem_singleton] at h
      rcases incidence h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hx
    rw [LiveWide.next (show 1 ≤ n by omega)] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,t,e,f⟩ := ih h
      exact ⟨j,hj,by omega,e,f⟩
    obtain ⟨v,u,d,hv,hd,he⟩ := raw_iff.mp (add_raw h)
    have hf : mkEdge v (v+d) ∈ freeCandidates (structureAt n) :=
      he.symm ▸ (mem_filter.mp h).1
    rcases incidence he with ⟨e,_⟩|⟨e,f⟩
    · rw [← e] at hx
      exact (not_lt_of_ge (cap_iff.mp hv.2.2).1 hx).elim
    rw [← f] at hx
    obtain ⟨j,hj,rfl,hb,rfl⟩ := exits hv hd hf hx
    refine ⟨j,hj,le_rfl,?_,e.symm.trans hb⟩
    rw [← f,hb]
    simp only [b,Prod.ext_iff,Prod.fst_add,Prod.snd_add]; omega

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def z (d i : ℕ) : Point := ((i:ℤ)-d,2*(d:ℤ)-(i:ℤ)%2)
def tooth (d i : ℕ) : Edge := mkEdge (z d i) (z d (i+1))
def zig (d : ℕ) : Finset Edge := (range (2*d)).image (tooth d)
end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def Fresh (n : ℕ) (p u : Point) : Prop :=
  goes (structureAt n) p u ∧ p ∉ vertices (structureAt (n-1))

theorem above {n : ℕ} {p : Point} (h : p.2 > n) : p ∉ vertices (structureAt n) :=
  fun g => (not_lt_of_ge (xSeenY (vmono (agreement n).1 g))) h

theorem Fresh.added {n : ℕ} (hn : 2 ≤ n) {p u : Point} (h : Fresh n p u) :
    mkEdge p u ∈ addedEdges (structureAt (n-1)) := by
  have ha := (neighbor_mk (can _) _ _).mp h.1.inc
  have eq : structureAt n = structureAt (n-1) ∪ addedEdges (structureAt (n-1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (LiveWide.next (show 1 ≤ n-1 by omega))
  rw [eq] at ha
  exact (mem_union.mp ha).resolve_left (fun he => h.2 (appears he))

theorem Fresh.unique {n : ℕ} {p u q : Point} (h : Fresh n p u)
    (hq : mkEdge p q ∈ structureAt n) : q = u := by
  have a := incident hq
  rw [h.1.1,mem_singleton] at a
  exact a

def TwoRims (n : ℕ) : Prop :=
  ∀ p u, Fresh n p u → ∃ s, p=rim s n ∧ u=rim s (n-1)

theorem zigAt {d : ℕ} (hd : 2 ≤ d) (hs : addedEdges (structureAt (2*d-1)) = zig d)
    {i : ℕ} (hi : i < 2*d) : mkEdge (z d i) (z d (i+1)) ∈ structureAt (2*d) := by
  have a : structureAt (2*d) = structureAt (2*d-1) ∪ addedEdges (structureAt (2*d-1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*d by omega)] using
      (LiveWide.next (show 1 ≤ 2*d-1 by omega))
  rw [a,hs]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

/-- Every interior vertex of the zigzag is incident to consecutive teeth.
    A newly exposed end is therefore one of its two extreme points. -/
theorem zigRims {d : ℕ} (hd : 2 ≤ d) (hs : addedEdges (structureAt (2*d-1)) = zig d) :
    TwoRims (2*d) := by
  intro p u h
  have a := h.added (by omega)
  rw [hs] at a
  obtain ⟨i,hi,e⟩ := mem_image.mp a
  have hi' := mem_range.mp hi
  rcases incidence e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h0 : i=0 := by
      by_contra ne
      have b' := zigAt hd hs (show i-1 < 2*d by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ i by omega),mk_swap] at b'
      have eq := congrArg Prod.fst (h.unique b')
      simp only [z] at eq
      omega
    subst i
    refine ⟨true,?_,?_⟩ <;> ext <;> simp only [z,rim,if_true] <;> omega
  · have h1 : i+1=2*d := by
      by_contra ne
      have b' := zigAt hd hs (show i+1 < 2*d by omega)
      have eq := congrArg Prod.fst (h.unique b')
      simp only [z] at eq
      omega
    refine ⟨false,?_,?_⟩ <;> ext <;> simp only [z,rim,Bool.false_eq_true,if_false] <;> omega
end WideBeam

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

abbrev Frame := Option ℕ
abbrev Board := Point → Point → Prop
def put (k : Frame) (p : Point) : Point :=
  match k with
  | none => (p.2,p.1-1)
  | some d => ((d:ℤ)-p.2,2*(d:ℤ)-1+p.1)
def look (k : Frame) (p : Point) : Point :=
  match k with
  | none => (p.2+1,p.1)
  | some d => (p.2-2*(d:ℤ)+1,(d:ℤ)-p.1)
def start (k : Frame) : ℕ :=
  match k with
  | none => 0
  | some d => 2*d
def mapEdge (m : Point → Point) (e : Edge) := mkEdge (m e.1) (m e.2)
def chart (k : Frame) (S : Finset Edge) : Board :=
  fun p q => mkEdge (put k p) (put k q) ∈ S
def G (k : Frame) (t : ℕ) := chart k (structureAt (start k + t))
def New (k : Frame) (t : ℕ) := chart k (addedEdges (structureAt (start k + t)))
def Seen (s : Board) (p : Point) := ∃ q, s p q
def Lone (s : Board) (p u : Point) := ∀ q, s p q ↔ q = u
def right (p q : Point) : Point := (q.1,p.2)
def crosses (p q : Point) := p.1 ≠ q.1 ∧ p.2 ≠ q.2
def Clear (s : Board) (p q : Point) :=
  ¬ s p q ∧ (crosses p q → ¬ s (right p q) (right q p))
def Turns (p u q : Point) := q-p ∈ branchDirs (p-u)
def eligible (k : Frame) (p : Point) :=
  put k p ≠ (0,0) ∧ 2*|(put k p).1| ≤ (put k p).2
def Fire (k : Frame) (t : ℕ) (p q : Point) :=
  ∃ u, Lone (G k t) p u ∧ eligible k p ∧ Turns p u q ∧ Clear (G k t) p q

@[simp] theorem put_look (k : Frame) (p : Point) : put k (look k p) = p := by
  cases k <;> apply Prod.ext <;> simp [put,look]
@[simp] theorem look_put (k : Frame) (p : Point) : look k (put k p) = p := by
  cases k <;> apply Prod.ext <;> simp [put,look]; omega
theorem put_inj (k : Frame) : Function.Injective (put k) := Function.LeftInverse.injective (look_put k)
@[simp] theorem mapped (m : Point → Point) (p q : Point) :
    mapEdge m (mkEdge p q) = mkEdge (m p) (m q) := by
  rcases mk_cases p q with h|h <;> rw [h]
  · rfl
  · exact mk_swap (m p) (m q)
theorem chart_flip {k : Frame} {S : Finset Edge} {p q : Point} (h : chart k S p q) :
    chart k S q p := by unfold chart at *; rwa [mk_swap]
theorem Gflip {k : Frame} {n : ℕ} {p q : Point} (h : G k n p q) : G k n q p := chart_flip h
theorem Lone.rel {s : Board} {p u : Point} (h : Lone s p u) : s p u := (h u).mpr rfl
theorem Lone.seen {s : Board} {p u : Point} (h : Lone s p u) : Seen s p := ⟨_,h.rel⟩
theorem seen_iff {k : Frame} {n : ℕ} {p : Point} :
    Seen (G k n) p ↔ put k p ∈ vertices (structureAt (start k+n)) := by
  rw [vertex_iff]
  constructor
  · rintro ⟨q,hq⟩; exact ⟨_,incident hq⟩
  · rintro ⟨q,hq⟩; refine ⟨look k q,?_⟩
    unfold G chart; rw [put_look, ←neighbor_mk (can _)]
    exact hq
theorem lone_iff {k : Frame} {n : ℕ} {p u : Point} :
    Lone (G k n) p u ↔ neighbors (structureAt (start k+n)) (put k p) = {put k u} := by
  constructor
  · intro h
    ext r
    rw [mem_singleton,neighbor_mk (can _)]
    have a := h (look k r)
    unfold G chart at a
    rw [put_look, ← (put_inj k).eq_iff,put_look] at a
    exact a
  · intro h q
    unfold G chart
    rw [←neighbor_mk (can _),h,mem_singleton,(put_inj k).eq_iff]
theorem goes_iff {k : Frame} {n : ℕ} {p u : Point} :
    goes (structureAt (start k+n)) (put k p) (put k u) ↔ Lone (G k n) p u ∧ eligible k p := by
  rw [lone_iff]; rfl
theorem mask (p : Point) :
    eligible none p ↔ 2*p.2 ≤ p.1-1 ∧ -2*p.2 ≤ p.1-1 ∧ 2 ≤ p.1 := by
  simp only [eligible,put,ne_eq,Prod.mk.injEq,abs_eq_max_neg]
  omega
theorem maskB {p : Point} {d : ℕ} (h : p.2 < d) :
    eligible (some d) p ↔ 1 ≤ p.1+2*p.2 := by
  simp only [eligible,put,ne_eq,Prod.mk.injEq,abs_eq_max_neg]
  omega
theorem turns_iff (k : Frame) (p u q : Point) (ne : p ≠ u) :
    Turns p u q ↔ put k q - put k p ∈ branchDirs (put k p - put k u) := by
  simp only [ne_eq, Prod.ext_iff] at ne
  have h1 : (p.1-1 = u.1-1) ↔ p.1 = u.1 := by omega
  have h2 (d : ℕ) : ((d:ℤ)-p.2 = (d:ℤ)-u.2) ↔ p.2 = u.2 := by omega
  have h3 (d : ℕ) : (2*(d:ℤ)-1+p.1 = 2*(d:ℤ)-1+u.1) ↔ p.1 = u.1 := by omega
  by_cases a : p.1 = u.1 <;> by_cases b : p.2 = u.2 <;> cases k <;>
    simp only [Turns,branchDirs,put,Prod.fst_sub,Prod.snd_sub,sub_eq_zero,h1,h2,h3,a,b,
      sub_self,if_true,if_false,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff] <;> try omega
theorem cross_iff (k : Frame) (p q : Point) :
    isDiag (mkEdge (put k p) (put k q)) = true ↔ crosses p q := by
  rw [diag_mk]
  cases k <;> simp only [put,Bool.and_eq_true,bne_iff_ne,crosses] <;> omega
theorem opposite (k : Frame) (p q : Point) :
    oppDiag (mkEdge (put k p) (put k q)) = mkEdge (put k (right p q)) (put k (right q p)) := by
  rw [opp_mk]; cases k <;> rfl
theorem chart_unit (k : Frame) (p q : Point) :
    UnitD (put k p - put k q) ↔ UnitD (p-q) := by
  cases k <;> simp only [UnitD,put,Prod.fst_sub,Prod.snd_sub,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] <;> omega
theorem unitG {k : Frame} {n : ℕ} {p q : Point} (h : G k n p q) : UnitD (p-q) :=
  (chart_unit k _ _).mp (unit (incident h))
theorem Lone.ne {k : Frame} {n : ℕ} {p q : Point} (h : Lone (G k n) p q) : p ≠ q :=
  sub_ne_zero.mp (unitG h.rel).2.2.2.2
theorem add_iff {k : Frame} {n : ℕ} {p q : Point} :
    New k n p q ↔ Fire k n p q ∨ Fire k n q p := by
  unfold New chart
  rw [free_eq]
  constructor
  · intro h
    obtain ⟨raw,miss,hx⟩ := mem_filter.mp h
    obtain ⟨v,w,d,hv,hd,eq⟩ := raw_iff.mp raw
    have transfer (a b : Point) (ev : v = put k a) (eb : v+d = put k b) :
        Fire k n a b := by
      have t : goes (structureAt (start k+n)) (put k a) (put k (look k w)) := by rwa [put_look,←ev]
      have r : mkEdge v (v+d) ∈ freeCandidates (structureAt (start k+n)) := by rwa [eq]
      rw [eb,ev] at r
      have m := (mem_filter.mp r).2
      rw [cross_iff,opposite] at m
      refine ⟨look k w,(goes_iff.mp t).1,(goes_iff.mp t).2,(turns_iff k _ _ _ (goes_iff.mp t).1.ne).mpr ?_,m.1,fun c z => m.2 ⟨c,z⟩⟩
      rwa [put_look,←eb,←ev,add_sub_cancel_left]
    rcases incidence eq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl (transfer _ _ a b)
    · exact Or.inr (transfer _ _ a b)
  · have go (a b : Point) (h : Fire k n a b) :
        mkEdge (put k a) (put k b) ∈ freeCandidates (structureAt (start k+n)) := by
      obtain ⟨u,hu,el,dir,miss,clear⟩ := h
      rw [freeCandidates,mem_filter,cross_iff,opposite]
      exact ⟨raw_iff.mpr ⟨_,_,_,goes_iff.mpr ⟨hu,el⟩,(turns_iff k _ _ _ hu.ne).mp dir,
        by rw [add_sub_cancel]⟩,miss,fun w => clear w.1 w.2⟩
    rintro (a|a)
    · exact go p q a
    · rw [mk_swap]; exact go q p a
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

theorem Gstep {k : Frame} {t : ℕ} (h : 1 ≤ start k+t) {p q : Point} :
    G k (t+1) p q ↔ G k t p q ∨ New k t p q := by
  unfold G New chart
  rw [←Nat.add_assoc,LiveWide.next h,mem_union]

theorem Gmono {k : Frame} {t s : ℕ} {p q : Point} (h : G k t p q) (ts : t ≤ s) :
    G k s p q := grows (Nat.add_le_add_left ts _) h
theorem seen_more {k : Frame} {t s : ℕ} {p : Point} (h : Seen (G k t) p) (ts : t ≤ s) :
    Seen (G k s) p := by obtain ⟨q,e⟩ := h; exact ⟨q,Gmono e ts⟩
theorem Fire.el {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) : eligible k p := by
  obtain ⟨_,_,e,_⟩ := h; exact e
theorem Fire.clear {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) : Clear (G k n) p q := by
  obtain ⟨_,_,_,_,e⟩ := h; exact e
theorem Fire.seen {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) : Seen (G k n) p := by
  obtain ⟨_,e,_⟩ := h; exact e.seen
theorem Fire.add {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) : New k n p q :=
  add_iff.mpr (.inl h)
theorem Fire.later {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q)
    (ht : 1 ≤ start k+n) : G k (n+1) p q := (Gstep ht).mpr (.inr h.add)
theorem Fire.units {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) : UnitD (q-p) := by
  obtain ⟨u,h,_,d,_⟩ := h
  exact (turn (unitG h.rel) d).1
theorem Fire.phys {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q) :
    ∃ u, goes (structureAt (start k+n)) (put k p) (put k u) ∧
    put k q - put k p ∈ branchDirs (put k p - put k u) ∧
    mkEdge (put k p) (put k p + (put k q - put k p)) ∈ freeCandidates (structureAt (start k+n)) := by
  have e := h.add
  obtain ⟨u,l,g,d,_⟩ := h
  refine ⟨u,goes_iff.mpr ⟨l,g⟩,(turns_iff k _ _ _ l.ne).mp d,?_⟩
  rw [add_sub_cancel,←free_eq]
  exact e
theorem Fire.young {k : Frame} {n : ℕ} {p q : Point} (h : Fire k n p q)
    (ht : 1 ≤ start k+n) : put k p ∉ vertices (structureAt (start k+n-1)) := by
  obtain ⟨_,g,a,b⟩ := h.phys
  exact recent ht g a b
theorem Fire.fresh {k : Frame} {n : ℕ} {p q : Point} (h : Fire k (n+1) p q) :
    ¬ Seen (G k n) p := by
  rw [seen_iff]
  simpa only [←Nat.add_assoc,Nat.add_sub_cancel] using h.young (by omega)
theorem parent {k : Frame} {n : ℕ} {p q : Point} (ht : 1 ≤ start k+n) (h : G k (n+1) p q)
    (new : ¬Seen (G k n) p) : Fire k n q p := by
  rw [Gstep ht,add_iff] at h
  exact h.elim (fun a => False.elim (new ⟨_,a⟩)) (fun b => b.resolve_left (fun a => new a.seen))

theorem seen_limits {k : Frame} {n : ℕ} {p : Point} (h : Seen (G k n) p) :
    |(put k p).1| ≤ (start k+n:ℕ) ∧ |(put k p).2| ≤ (start k+n:ℕ) := bound (seen_iff.mp h)
theorem seenW {n : ℕ} {p : Point} (h : Seen (G none n) p) :
    |p.2| ≤ n ∧ p.1 ≤ (n:ℤ)+1 := by
  have lim := seen_limits h
  simp only [put,start,zero_add,abs_le] at lim
  rw [abs_le]; omega

def lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
def rim (p : Point) : Prop := p.1 ≥ 1 ∧ p.2 = (p.1-1)/2
def lower (p : Point) : Prop := 2*p.2 ≤ p.1-1
def above (p : Point) : Prop := p.1 ≤ 2*p.2
def exitPoint (j : ℕ) : Point := (2*(j:ℤ)+1,(j:ℤ)+1)
theorem put_lip (i : ℕ) : put none (lip i) = WideBeam.b i := by
  simp [lip,WideBeam.b,put]
theorem put_exit (i : ℕ) : put none (exitPoint i) = ((i:ℤ)+1,2*(i:ℤ)) := by
  simp [exitPoint,put]
theorem link {i t : ℕ} (hi : 1 ≤ i) (ht : i ≤ t) : G none t (lip (i-1)) (lip i) := by
  unfold G chart
  rw [put_lip,put_lip,start,zero_add]
  exact WideBeam.edge hi ht
theorem old_lip {i t : ℕ} (ht : i ≤ t) (ht' : 1 ≤ t) : Seen (G none t) (lip i) := by
  by_cases hi : i = 0
  · subst i; exact ⟨lip 1,link (i:=1) le_rfl ht'⟩
  · exact ⟨_,Gflip (link (by omega : 1 ≤ i) ht)⟩
theorem old_rim {t : ℕ} {p : Point} (hr : rim p) (ht : p.1 ≤ (t:ℤ)+1) (ht' : 1 ≤ t) :
    Seen (G none t) p := by
  have a : p = lip (p.1-1).toNat := by
    simp only [lip,Prod.ext_iff]; unfold rim at hr; omega
  rw [a]; exact old_lip (by omega) ht'
theorem nozzle {j : ℕ} (hj : 1 ≤ j) : New none (2*j) (lip (2*j)) (exitPoint j) := by
  unfold New chart
  rw [put_lip,put_exit,start,zero_add]
  exact WideBeam.stub hj
theorem out_old {n : ℕ} {p q : Point} (h : G none n p q) (a : above p) :
    ∃ j : ℕ, 1 ≤ j ∧ 2*j+1 ≤ n ∧ p = exitPoint j ∧ q = lip (2*j) := by
  obtain ⟨j,hj,ht,hp,hq⟩ := WideBeam.outside (incident h) (by
    simp only [put]; unfold above at a; omega)
  rw [start,zero_add] at ht
  exact ⟨j,hj,ht,(put_inj none) (hp.trans (put_exit _).symm),(put_inj none) (hq.trans (put_lip _).symm)⟩
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

def Zig (d : ℕ) : Prop := 4 ≤ d ∧ d%2=0 ∧
  (let z (i : ℕ) : Point := ((i:ℤ)-d,2*(d:ℤ)-(i:ℤ)%2)
   addedEdges (structureAt (2*d-1)) = (range (2*d)).image fun i => mkEdge (z i) (z (i+1)))

theorem Zig.row {d : ℕ} (z : Zig d) : addedEdges (structureAt (2*d-1)) = WideBeam.zig d :=
  z.2.2

theorem Zig.two {d : ℕ} (z : Zig d) : 2 ≤ d := le_trans (by decide : 2 ≤ 4) z.1

theorem Fire.initial {d : ℕ} (z : Zig d) {p q : Point} (h : Fire (some d) 0 p q) :
    (p = (1,0) ∧ (q=(2,0) ∨ q=(1,-1))) ∨ p = (1,2*(d:ℤ)) := by
  have hd := z.two
  obtain ⟨u,g,a,f⟩ := h.phys
  have t : 1 ≤ start (some d)+0 := by simp only [start]; omega
  have fresh : WideBeam.Fresh (2*d) (put (some d) p) (put (some d) u) := ⟨g,h.young t⟩
  obtain ⟨s,b,c⟩ := WideBeam.zigRims hd z.row _ _ fresh
  cases s with
  | true =>
    right
    simp only [put,WideBeam.rim,if_true,Prod.mk.injEq] at b
    ext <;> omega
  | false =>
    left
    simp only [put,WideBeam.rim,Bool.false_eq_true,if_false,Prod.mk.injEq] at b c
    have ep : p = (1,0) := by ext <;> omega
    have eu : u = (0,1) := by ext <;> omega
    have dir := (turns_iff _ _ _ _ (goes_iff.mp g).1.ne).mpr a
    refine ⟨ep,?_⟩
    rw [ep,eu] at dir
    simp [Turns,branchDirs,Prod.ext_iff] at dir
    simp only [Prod.ext_iff]; omega

theorem right_start {d : ℕ} (z : Zig d) {q : Point} (hq : q=(2,0) ∨ q=(1,-1)) :
    Fire (some d) 0 (1,0) q := by
  have hd := z.two
  have eb : put (some d) (1,0) = WideBeam.b (2*d) := by
    ext <;> simp only [put,WideBeam.b] <;> omega
  have eu : put (some d) (0,1) = WideBeam.b (2*d-1) := by
    ext <;> simp only [put,WideBeam.b] <;> omega
  have g : goes (structureAt (start (some d)+0)) (put (some d) (1,0)) (put (some d) (0,1)) := by
    rw [eb,eu]
    exact WideBeam.tip (n := 2*d) (by omega)
  have h := goes_iff.mp g
  refine ⟨(0,1),h.1,h.2,?_,?_,?_⟩
  · rcases hq with rfl|rfl <;> unfold Turns <;> decide
  · intro seen
    have eq := (h.1 q).mp seen
    rcases hq with rfl|rfl <;> simp at eq
  · intro c
    rcases hq with rfl|rfl <;> simp [crosses] at c

theorem first_big {d : ℕ} (z : Zig d) {p q : Point} (hp : p.2 < d) :
    New (some d) 0 p q ↔
      (p=(1,0) ∧ (q=(2,0) ∨ q=(1,-1))) ∨ (q=(1,0) ∧ (p=(2,0) ∨ p=(1,-1))) := by
  have hd := z.two
  rw [add_iff]
  constructor
  · rintro (a|a)
    · rcases a.initial z with e|rfl
      · exact Or.inl e
      · simp only at hp; omega
    · have lim := a.units
      rcases a.initial z with e|rfl
      · exact Or.inr e
      · simp only [UnitD,Prod.snd_sub] at lim; omega
  · rintro (⟨rfl,e⟩|⟨rfl,e⟩)
    · exact Or.inl (right_start z e)
    · exact Or.inr (right_start z e)

/-- Until the two corners meet, a firing point can be followed back to just
    one of the two seeds by reversing one unit step per clock tick. -/
theorem Fire.origin_range {d t : ℕ} (z : Zig d) {p q : Point} (h : Fire (some d) t p q) :
    |p.1-1| ≤ (t:ℤ) ∧ (|p.2| ≤ (t:ℤ) ∨ |p.2-2*(d:ℤ)| ≤ (t:ℤ)) := by
  have hd := z.two
  induction t generalizing p q with
  | zero =>
    rcases h.initial z with ⟨rfl,_⟩|rfl <;> simp
  | succ t ih =>
    obtain ⟨u,hu⟩ := h.seen
    have f := parent (show 1 ≤ start (some d)+t by simp only [start]; omega) hu h.fresh
    have lim := f.units
    have a := ih f
    simp only [UnitD,Prod.fst_sub,Prod.snd_sub] at lim
    simp only [abs_le] at a ⊢
    omega

theorem locality {d t : ℕ} (z : Zig d) {p q : Point} (hp : p.2 < d)
    (ht : t+1 < d) (h : New (some d) t p q) :
    |p.2| ≤ (t:ℤ)+1 ∧ |q.2| ≤ (t:ℤ)+1 := by
  rw [add_iff] at h
  rcases h with h|h <;> have a := h.origin_range z <;> have b := h.units <;>
    simp only [UnitD,Prod.snd_sub] at b <;> simp only [abs_le] at a ⊢ <;> omega

theorem back_link {d : ℕ} (z : Zig d) {i : ℕ} (hi : i < d) :
    G (some d) 0 (1-(i:ℤ)%2,i) (1-((i:ℤ)+1)%2,(i:ℤ)+1) := by
  let k := 2*d-i-1
  have a := WideBeam.zigAt z.two z.row (show k<2*d by unfold k; omega)
  have e : put (some d) (1-(i:ℤ)%2,i) = WideBeam.z d (k+1) := by
    ext <;> simp only [put,WideBeam.z,k] <;> omega
  have f : put (some d) (1-((i:ℤ)+1)%2,(i:ℤ)+1) = WideBeam.z d k := by
    ext <;> simp only [put,WideBeam.z,k] <;> omega
  unfold G chart
  rw [e,f,mk_swap]
  exact a

theorem back_bound {d : ℕ} (z : Zig d) {p q : Point} (h : G (some d) 0 p q) :
    p.1 ≤ 1 ∧ q.1 ≤ 1 ∧ (p.1=1 → q.1=0 ∧ p.2%2=0 ∧ |p.2-q.2|=1) := by
  have hd := z.two
  have a := seen_limits (show Seen (G (some d) 0) p from ⟨q,h⟩)
  have b := seen_limits (show Seen (G (some d) 0) q from ⟨p,Gflip h⟩)
  simp only [start,put,abs_le] at a b
  refine ⟨by omega,by omega,?_⟩
  intro hp
  have e : structureAt (2*d) = structureAt (2*d-1) ∪ addedEdges (structureAt (2*d-1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*d by omega)] using
      (LiveWide.next (show 1 ≤ 2*d-1 by omega))
  change mkEdge (put (some d) p) (put (some d) q) ∈ structureAt (2*d) at h
  rw [e,z.row] at h
  rcases mem_union.mp h with old|ne
  · exact (WideBeam.above (show (put (some d) p).2 > ((2*d-1:ℕ):ℤ) by
      simp only [put]; omega) (appears old)).elim
  · obtain ⟨i,_,eq⟩ := mem_image.mp ne
    rcases incidence eq.symm with ⟨c,e'⟩|⟨c,e'⟩ <;>
      simp only [put,WideBeam.z,Prod.mk.injEq] at c e' <;>
      simp only [abs_eq_max_neg] <;> omega

end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

abbrev Ed := Finset Edge
def rear (h : ℕ) :=
  (range h).biUnion fun i =>
    let y : ℤ := 2*(i:ℤ)+1
    {mkEdge (0,y) (1,y-1), mkEdge (0,y) (1,y+1)}
def roof (h : ℕ) := (range (2*h)).image fun i => mkEdge (lip i) (lip (i+1))
def walls (h : ℕ) := rear h ∪ roof h
def jet (h s : ℕ) : Ed :=
  if 4 ≤ s ∧ s ≤ 2*h ∧ s%2 = 0 ∧ (s:ℤ)-1+((s:ℤ)/2-1)<3*(h:ℤ) then
    {mkEdge ((s:ℤ)-1,(s:ℤ)/2-1) ((s:ℤ)-1,(s:ℤ)/2)}
  else ∅
def ok (g : Ed) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
instance dec_ok (g : Ed) (e : Edge) : Decidable (ok g e) := by unfold ok; infer_instance
def offers (h s : ℕ) (z : Ed × Ed) :=
  z.2.biUnion (fun e =>
    (branchDirs (e.1-e.2)).toFinset.image fun d => mkEdge e.1 (e.1+d)) ∪ jet h s
def unblocked (h s : ℕ) (z : Ed × Ed) :=
  (offers h s z).filter fun e => e∉z.1 ∧ ok z.1 e
def actual (h s : ℕ) (z : Ed × Ed) :=
  (unblocked h s z).filter (ok (unblocked h s z))
def awaken (h : ℕ) (old fresh : Ed) :=
  let v := (vertices fresh \ vertices old).filter fun p =>
    p.1+p.2<3*(h:ℤ) ∧ (neighbors fresh p).card=1
  v.biUnion fun p => (neighbors fresh p).image fun u => (p,u)
def advance (h r : ℕ) (z : Ed × Ed) :=
  (z.1 ∪ actual h (r+1) z, awaken h z.1 (actual h (r+1) z))
def run (h : ℕ) := Nat.rec (motive := fun _ => Ed × Ed) (walls h, ∅) (advance h)
def state (h t : ℕ) := run h (t+1)
def free (h t : ℕ) := unblocked h (t+2) (state h t)
def fresh (h t : ℕ) := actual h (t+2) (state h t)
def room (h t : ℕ) : Board := fun p q => mkEdge p q ∈ (state h t).1
def Jet (h t : ℕ) : Board := fun p q => mkEdge p q ∈ jet h (t+2)
def Side (h t : ℕ) : Board := fun p q => mkEdge p q ∈ fresh h t
def Free (h t : ℕ) : Board := fun p q => mkEdge p q ∈ free h t
def Live (h t : ℕ) (p u : Point) := (p,u) ∈ (state h t).2
def Fan (h t : ℕ) (p q : Point) :=
  ∃ u, Live h t p u ∧ Turns p u q ∧ Clear (room h t) p q

theorem state_zero (h : ℕ) : state h 0 = (walls h,∅) := by
  change advance h 0 (walls h,∅) = _
  simp [advance,actual,unblocked,offers,jet,awaken,vertices]

theorem state_succ (h t : ℕ) :
    state h (t+1) = ((state h t).1 ∪ fresh h t, awaken h (state h t).1 (fresh h t)) := rfl

theorem jet_tag {h t : ℕ} {e : Edge} (a : e ∈ jet h (t+2)) :
    ∃ j : ℕ, 1 ≤ j ∧ t = 2*j ∧ j < h ∧ e = mkEdge (lip (2*j)) (exitPoint j) := by
  unfold jet at a
  split at a
  next c =>
    rw [mem_singleton] at a
    refine ⟨t/2,by omega,by omega,by omega,?_⟩
    rw [a]; congr 1 <;> simp only [lip,exitPoint,Prod.ext_iff] <;> omega
  next => simp at a
theorem jet_link {h j : ℕ} (hj : 1 ≤ j) (lt : j < h) :
    Jet h (2*j) (lip (2*j)) (exitPoint j) := by
  unfold Jet jet
  rw [if_pos (by omega),mem_singleton]
  congr 1 <;> simp only [lip,exitPoint,Prod.ext_iff] <;> omega

theorem can_wall (h : ℕ) : Can (walls h) := by
  intro e g
  rcases mem_union.mp g with a|a
  · obtain ⟨i,_,b⟩ := mem_biUnion.mp a
    simp only [mem_insert,mem_singleton] at b
    rcases b with rfl|rfl <;> exact canon_mk _ _
  · obtain ⟨_,_,rfl⟩ := mem_image.mp a
    exact canon_mk _ _
theorem can_free (h t : ℕ) : Can (free h t) := by
  intro e g
  rcases mem_union.mp (mem_filter.mp g).1 with a|a
  · obtain ⟨_,_,b⟩ := mem_biUnion.mp a
    obtain ⟨_,_,rfl⟩ := mem_image.mp b
    exact canon_mk _ _
  · obtain ⟨_,_,_,_,rfl⟩ := jet_tag a
    exact canon_mk _ _
theorem can_fresh (h t : ℕ) : Can (fresh h t) := fun e he => can_free _ _ e (mem_filter.mp he).1
theorem can_room (h t : ℕ) : Can (state h t).1 := by
  induction t with
  | zero => rw [state_zero]; exact can_wall h
  | succ t ih =>
    rw [state_succ]; intro e g
    exact (mem_union.mp g).elim (ih e) (can_fresh _ _ e)
theorem side_flip {h t : ℕ} {p q : Point} (a : Side h t p q) : Side h t q p := by
  unfold Side at *; rwa [mk_swap]
theorem free_flip {h t : ℕ} {p q : Point} (a : Free h t p q) : Free h t q p := by
  unfold Free at *; rwa [mk_swap]
theorem room_succ {h t : ℕ} {p q : Point} :
    room h (t+1) p q ↔ room h t p q ∨ Side h t p q :=
  mem_union
theorem room_mono {h t s : ℕ} {p q : Point} (a : room h t p q) (l : t ≤ s) :
    room h s p q := by
  induction s,l using Nat.le_induction with
  | base => exact a
  | succ s l ih => exact room_succ.mpr (.inl ih)
theorem room_walls {h t : ℕ} {p q : Point} (a : mkEdge p q ∈ walls h) :
    room h t p q := room_mono (t:=0) (by unfold room; rw [state_zero]; exact a) (Nat.zero_le t)
theorem clear_iff {s : Ed} {p q : Point} :
    (mkEdge p q ∉ s ∧ ok s (mkEdge p q)) ↔
      Clear (fun x y => mkEdge x y ∈ s) p q := by
  unfold Clear ok
  rw [show isDiag (mkEdge p q) = false ↔ ¬crosses p q by
    rw [Bool.eq_false_iff, ne_eq, diag_mk, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]; rfl,opp_mk]
  unfold right
  rw [mk_swap (q.1,p.2) (p.1,q.2)]
  tauto
theorem free_clear {h t : ℕ} {p q : Point} (a : Free h t p q) : Clear (room h t) p q :=
  clear_iff.mp (mem_filter.mp a).2

theorem fan_free {h t : ℕ} {p q : Point} (a : Fan h t p q) : Free h t p q := by
  obtain ⟨u,g,d,c⟩ := a
  exact mem_filter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨(p,u),g,mem_image.mpr
    ⟨q-p,List.mem_toFinset.mpr d,by change mkEdge p (p+(q-p)) = _; rw [add_sub_cancel]⟩⟩),clear_iff.mpr c⟩
theorem free_origin {h t : ℕ} {p q : Point} (a : Free h t p q) :
    Jet h t p q ∨ Fan h t p q ∨ Fan h t q p := by
  rcases mem_union.mp (mem_filter.mp a).1 with b|b
  · obtain ⟨⟨v,u⟩,g,w⟩ := mem_biUnion.mp b
    obtain ⟨d,hd,eq⟩ := mem_image.mp w
    change mkEdge v (v+d) = _ at eq
    have dir : Turns v u (v+d) := by
      unfold Turns; rw [add_sub_cancel_left]; exact List.mem_toFinset.mp hd
    right
    rcases incidence eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨u,g,dir,free_clear a⟩
    · exact Or.inr ⟨u,g,dir,free_clear (free_flip a)⟩
  · exact Or.inl b

theorem side_free {h t : ℕ} {p q : Point} (a : Side h t p q) : Free h t p q :=
  (mem_filter.mp a).1
theorem side_diff (h t : ℕ) : (state h (t+1)).1 \ (state h t).1 = fresh h t := by
  rw [state_succ]
  ext e
  simp only [mem_sdiff,mem_union]
  exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨Or.inr a,(mem_filter.mp (mem_filter.mp a).1).2.1⟩⟩
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

theorem room_appears {h t : ℕ} {p : Point} :
    Seen (room h t) p ↔ p ∈ vertices (state h t).1 := by
  simp only [Seen,room,vertex_iff,neighbor_mk (can_room h t)]
theorem room_one {h t : ℕ} {p u : Point} :
    Lone (room h t) p u ↔ neighbors (state h t).1 p = {u} := by
  simp only [Lone,room,Finset.ext_iff,neighbor_mk (can_room h t),mem_singleton]
theorem live_iff {h t : ℕ} {p u : Point} :
    Live h (t+1) p u ↔ ¬Seen (room h t) p ∧ p.1+p.2 < 3*(h:ℤ) ∧ Lone (room h (t+1)) p u := by
  rw [room_appears,room_one]
  unfold Live
  rw [state_succ]
  change (p,u) ∈ awaken h (state h t).1 (fresh h t) ↔
    _ ∧ _ ∧ neighbors ((state h t).1 ∪ fresh h t) p = {u}
  simp only [awaken,mem_biUnion,mem_filter,mem_sdiff,mem_image,Prod.mk.injEq]
  have eq (hv : p ∉ vertices (state h t).1) :
      neighbors ((state h t).1 ∪ fresh h t) p = neighbors (fresh h t) p := by
    ext v
    rw [union_inc,or_iff_right (fun a => hv ((vertex_iff _ _).mpr ⟨_,a⟩))]
  constructor
  · rintro ⟨v,⟨⟨_,old⟩,cap,deg⟩,w,inc,rfl,rfl⟩
    obtain ⟨q,hq⟩ := card_eq_one.mp deg
    rw [hq,mem_singleton] at inc
    exact ⟨old,cap,by rw [eq old,hq,inc]⟩
  · rintro ⟨old,cap,one⟩
    rw [eq old] at one
    have inc : u ∈ neighbors (fresh h t) p := by rw [one]; exact mem_singleton_self _
    exact ⟨p,⟨⟨(vertex_iff _ _).mpr ⟨_,inc⟩,old⟩,cap,by rw [one,card_singleton]⟩,u,inc,rfl,rfl⟩

theorem live_zero {h : ℕ} {p u : Point} (a : Live h 0 p u) : False := by
  simp [Live,state_zero] at a
theorem Live.lone {h t : ℕ} {p u : Point} (a : Live h t p u) : Lone (room h t) p u := by
  cases t with
  | zero => exact (live_zero a).elim
  | succ t => exact (live_iff.mp a).2.2
theorem Live.off {h t : ℕ} {p u : Point} (a : Live h t p u) :
    ∀ q, mkEdge p q ∉ walls h := by
  cases t with
  | zero => exact (live_zero a).elim
  | succ t => exact fun _ he => (live_iff.mp a).1 ⟨_,room_walls he⟩

theorem roof_link {h : ℕ} {i : ℕ} (hi : i < 2*h) :
    mkEdge (lip i) (lip (i+1)) ∈ walls h :=
  mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
theorem back_links {h i : ℕ} (hi : i < h) :
    mkEdge (0,2*(i:ℤ)+1) (1,2*(i:ℤ)) ∈ walls h ∧
    mkEdge (0,2*(i:ℤ)+1) (1,2*(i:ℤ)+2) ∈ walls h := by
  constructor
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,by simp⟩)
  · refine mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,?_⟩)
    simp [show 2*(i:ℤ)+1+1=2*i+2 by omega]

def rearPt (p : Point) : Prop := (p.1=0 ∧ p.2%2=1) ∨ (p.1=1 ∧ p.2%2=0)
def Strict (p : Point) : Prop := 1 ≤ p.1 ∧ above p ∧ (p.1=1 → p.2%2=1)
def Flex (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 2*p.2+2 ∧ (p.1=0 → p.2%2=1)
def Box (t : ℕ) (p : Point) : Prop := p.1 ≤ t ∧ p.2 ≤ (t:ℤ)-1

theorem roof_site {h : ℕ} {p : Point} (a : rim p) (b : p.1 ≤ 2*(h:ℤ)) :
    ∃ q, mkEdge p q ∈ walls h := by
  let i := (p.1-1).toNat
  unfold rim at a
  have eq : p = lip i := by simp only [lip,i,Prod.ext_iff]; omega
  rw [eq]
  exact ⟨_,roof_link (show i < 2*h by dsimp [i]; omega)⟩
theorem back_site {h : ℕ} {p : Point} (a : rearPt p) (b : 0 ≤ p.2) (c : p.2 < 2*(h:ℤ)) :
    ∃ q, mkEdge p q ∈ walls h := by
  let i := (p.2/2).toNat
  have m := back_links (show i < h by dsimp [i]; omega)
  rcases a with a|a
  · have eq : p = (0,2*(i:ℤ)+1) := by apply Prod.ext <;> dsimp [i] <;> omega
    rw [eq]; exact ⟨_,m.1⟩
  · have eq : p = (1,2*(i:ℤ)) := by apply Prod.ext <;> dsimp [i] <;> omega
    rw [eq]; exact ⟨(0,2*(i:ℤ)+1),by rw [mk_swap]; exact m.1⟩
theorem strict_flex {p : Point} (a : Strict p) : Flex p := by
  unfold Strict above at a; unfold Flex; omega
theorem live_inside {h t : ℕ} {p u : Point} (a : Live h t p u)
    (lo : Flex p) (up : Box t p) (lt : t ≤ 2*h) : Strict p := by
  have nr : ¬ rim p := by
    intro r
    obtain ⟨q,e⟩ := roof_site (h:=h) r (by unfold Box at up; omega)
    exact a.off q e
  have nb : ¬ rearPt p := by
    intro r
    obtain ⟨q,e⟩ := back_site (h:=h) r lo.2.1 (by unfold Box at up; omega)
    exact a.off q e
  unfold Strict above; unfold Flex at lo; unfold rim at nr; unfold rearPt at nb
  omega

theorem roof_escape {h : ℕ} {p q : Point} (a : above p) (left : 1 ≤ p.1)
    (le : p.1 < 2*(h:ℤ)+1) (u : UnitD (q-p)) (bad : 2*q.2+2 < q.1) :
    crosses p q ∧ mkEdge (right p q) (right q p) ∈ walls h := by
  simp only [UnitD,Prod.fst_sub,Prod.snd_sub] at u
  unfold above at a
  have c : crosses p q := by unfold crosses; omega
  have e : right p q = lip ((p.1-1).toNat+1) := by
    simp only [right,lip,Prod.mk.injEq]; omega
  have f : right q p = lip (p.1-1).toNat := by
    simp only [right,lip,Prod.mk.injEq]; omega
  refine ⟨c,?_⟩
  rw [e,f,mk_swap]
  exact roof_link (by omega)
theorem rear_escape {h : ℕ} {p q : Point} (a : Strict p) (le : p.2 < 2*(h:ℤ))
    (u : UnitD (q-p)) (x : q.1=0) (bad : q.2%2 ≠ 1) :
    crosses p q ∧ mkEdge (right p q) (right q p) ∈ walls h := by
  simp only [UnitD,Prod.fst_sub,Prod.snd_sub] at u
  unfold Strict above at a
  let i := (p.2/2).toNat
  have m := back_links (show i < h by dsimp [i]; omega)
  have e : right p q = (0,2*(i:ℤ)+1) := by simp only [right,i,Prod.mk.injEq]; omega
  refine ⟨by unfold crosses; omega,?_⟩
  rw [e]
  have f : right q p = (1,2*(i:ℤ)) ∨ right q p = (1,2*(i:ℤ)+2) := by
    simp only [right,i,Prod.mk.injEq]; omega
  rcases f with f|f <;> rw [f]
  · exact m.1
  · exact m.2
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

def Within (t : ℕ) (p : Point) : Prop := Flex p ∧ Box t p
def Lit (h t : ℕ) : Prop :=
  ∀ {p u}, Live h t p u → Strict p ∧ Box t p ∧ UnitD (p-u)

theorem fan_box {h t : ℕ} (time : t < 2*h) (l : Lit h t) {p q : Point} (a : Fan h t p q) :
    Within (t+1) p ∧ Within (t+1) q ∧ UnitD (p-q) := by
  obtain ⟨u,g,hd,clr⟩ := a
  obtain ⟨s,b,e⟩ := l g
  have d : UnitD (q-p) := (turn e hd).1
  have no : ¬(crosses p q ∧ mkEdge (right p q) (right q p) ∈ walls h) :=
    fun bad => clr.2 bad.1 (room_walls bad.2)
  have r : q.1 ≤ 2*q.2+2 := by
    by_contra! bad
    exact no (roof_escape s.2.1 s.1 (by unfold Box at b; omega) d bad)
  have back : q.1=0 → q.2%2=1 := by
    intro eq
    by_contra bad
    exact no (rear_escape s (by unfold Box at b; omega) d eq bad)
  refine ⟨⟨strict_flex s,?_⟩,⟨?_,?_⟩,unit_neg d⟩ <;>
    simp only [Strict,above,UnitD,Box,Flex,Prod.fst_sub,Prod.snd_sub] at s d b ⊢ <;> omega

theorem jet_box {h t : ℕ} {p q : Point} (a : Jet h t p q) :
    Within (t+1) p ∧ Within (t+1) q ∧ UnitD (p-q) := by
  obtain ⟨j,hj,rfl,_,eq⟩ := jet_tag a
  rcases incidence eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Within,Flex,Box,lip,exitPoint,UnitD,Prod.fst_sub,Prod.snd_sub,
      ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] <;> omega

theorem free_box_of_lit {h t : ℕ} (time : t < 2*h) (l : Lit h t) {p q : Point} (a : Free h t p q) :
    Within (t+1) p ∧ Within (t+1) q ∧ UnitD (p-q) := by
  rcases free_origin a with j|g|g
  · exact jet_box j
  · exact fan_box time l g
  · obtain ⟨a,b,c⟩ := fan_box time l g
    exact ⟨b,a,unit_neg c⟩

theorem lit {h t : ℕ} (time : t ≤ 2*h) : Lit h t := by
  induction t with
  | zero => exact fun a => (live_zero a).elim
  | succ t ih =>
    intro p u a
    obtain ⟨old,_,one⟩ := live_iff.mp a
    have ins : Side h t p u := (room_succ.mp one.rel).resolve_left (fun w => old ⟨_,w⟩)
    obtain ⟨w,_,u⟩ := free_box_of_lit time (ih (by omega)) (side_free ins)
    exact ⟨live_inside a w.1 w.2 time,w.2,u⟩
theorem free_box {h t : ℕ} (time : t < 2*h) {p q : Point} (a : Free h t p q) :
    Within (t+1) p ∧ Within (t+1) q ∧ UnitD (p-q) :=
  free_box_of_lit time (lit (by omega)) a

def Fixed (h : ℕ) : Board := fun p q => mkEdge p q ∈ walls h
def Flow (h t : ℕ) : Board := fun p q => ∃ s < t, Side h s p q
theorem flow_box {h t : ℕ} (ht : t ≤ 2*h) {p q : Point} (a : Flow h t p q) :
    Within t p ∧ Within t q ∧ UnitD (p-q) := by
  obtain ⟨s,hs,g⟩ := a
  obtain ⟨⟨f,b⟩,⟨f',b'⟩,u⟩ := free_box (by omega) (side_free g)
  exact ⟨⟨f,by unfold Box at *; omega⟩,⟨f',by unfold Box at *; omega⟩,u⟩
theorem room_decomp {h t : ℕ} {p q : Point} :
    room h t p q ↔ Fixed h p q ∨ Flow h t p q := by
  induction t with
  | zero => simp [room,state_zero,Fixed,Flow]
  | succ t ih =>
    rw [room_succ,ih]
    unfold Flow
    constructor
    · rintro ((f|⟨s,hs,e⟩)|g)
      · exact .inl f
      · exact .inr ⟨s,by omega,e⟩
      · exact .inr ⟨t,by omega,g⟩
    · rintro (f|⟨s,hs,e⟩)
      · exact .inl (.inl f)
      · by_cases b : s = t
        · exact .inr (b ▸ e)
        · exact .inl (.inr ⟨s,by omega,e⟩)

theorem nozzle_free {h t : ℕ} {p q : Point} (ht : t < 2*h) (a : Jet h t p q) :
    Free h t p q := by
  refine mem_filter.mpr ⟨mem_union_right _ a,?_⟩
  obtain ⟨j,hj,rfl,_,eq⟩ := jet_tag a
  rw [eq]
  refine ⟨?_,Or.inl (by rw [diag_mk]; simp [lip,exitPoint])⟩
  intro present
  rcases room_decomp.mp (show room h (2*j) (lip (2*j)) (exitPoint j) from present) with fix|flow
  · rcases mem_union.mp fix with r|r
    · obtain ⟨i,_,e⟩ := mem_biUnion.mp r
      simp only [mem_insert,mem_singleton] at e
      rcases e with e|e <;> rcases incidence e with e|e <;>
        simp only [lip,exitPoint,Prod.mk.injEq] at e <;> omega
    · obtain ⟨i,_,e⟩ := mem_image.mp r
      rcases incidence e with e|e <;> simp only [lip,exitPoint,Prod.mk.injEq] at e <;> omega
  · have w := (flow_box (by omega) flow).1.2.1
    simp only [lip] at w; omega
theorem jet_small {h t : ℕ} {p q : Point} (a : Jet h t p q) : New none t p q := by
  obtain ⟨j,hj,rfl,_,eq⟩ := jet_tag a
  rcases incidence eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact nozzle hj
  · exact chart_flip (nozzle hj)
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

def Extra (p q : Point) : Prop := mkEdge p q = mkEdge (1,0) (1,-1)

theorem jet_side {h t : ℕ} {p q : Point} (ht : t < 2*h) (a : Jet h t p q) :
    Side h t p q := by
  refine mem_filter.mpr ⟨nozzle_free ht a,Or.inl ?_⟩
  obtain ⟨j,_,_,_,e⟩ := jet_tag a
  rw [e,diag_mk]
  simp [lip,exitPoint]

/-- A live emitter in the chamber cannot send a segment back along the
    nozzle that was installed on the first visit to its exit. -/
theorem fan_away {h t s : ℕ} {p q : Point} (ht : t < 2*h)
    (f : Fan h t p q) (w : G none s p q) : False := by
  obtain ⟨u,live,_,clear⟩ := f
  obtain ⟨hp,b,_⟩ := lit (by omega : t ≤ 2*h) live
  obtain ⟨j,hj,_,rfl,rfl⟩ := out_old w hp.2.1
  have lim : 2*j < t := by
    simp only [Box,exitPoint] at b
    omega
  have a := jet_side (by omega : 2*j < 2*h) (jet_link hj (by omega))
  exact clear.1 (room_decomp.mpr (Or.inr ⟨2*j,lim,side_flip a⟩))

theorem disjoint_sides {h t s : ℕ} {p q : Point} (ht : t < 2*h) (f : Free h t p q)
    (w : G none s p q) : Jet h t p q := by
  rcases free_origin f with a|a|a
  · exact a
  · exact (fan_away ht a w).elim
  · exact (fan_away ht a (Gflip w)).elim

theorem diag_lower {s : ℕ} {p q : Point} (diff : p.1 ≠ q.1) (w : G none s p q) :
    lower p := by
  by_contra bad
  have ha : above p := by unfold lower at bad; unfold above; omega
  obtain ⟨j,_,_,rfl,rfl⟩ := out_old w ha
  exact diff (by simp [lip,exitPoint])

theorem disjoint_diag {h t s : ℕ} {p q : Point} (ht : t < 2*h) (f : Free h t p q)
    (c : crosses p q) (w : G none s (right p q) (right q p)) : False := by
  have a := diag_lower (p:=right p q) (q:=right q p) c.1.symm w
  have b := diag_lower (p:=right q p) (q:=right p q) c.1 (Gflip w)
  obtain ⟨⟨cp,_⟩,⟨cq,_⟩,_⟩ := free_box ht f
  simp only [lower,right,Flex,crosses] at a b cp cq c
  omega

theorem fan_off_base {h t d : ℕ} {p q : Point} (z : Zig d) (ht : t < 2*h)
    (f : Fan h t p q) (g : G (some d) 0 p q) : False := by
  obtain ⟨u,live,_⟩ := f
  have a := (lit (by omega : t ≤ 2*h) live).1
  have b := back_bound z g
  unfold Strict at a
  omega

theorem away_base {h t d : ℕ} {p q : Point} (z : Zig d) (ht : t < 2*h)
    (f : Free h t p q) : Clear (G (some d) 0) p q := by
  constructor
  · intro g
    rcases free_origin f with a|a|a
    · obtain ⟨j,hj,_,_,e⟩ := jet_tag a
      have lim := (back_bound z g).1
      rcases incidence e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [lip,exitPoint] at lim <;> omega
    · exact fan_off_base z ht a g
    · exact fan_off_base z ht a (Gflip g)
  · intro c g
    have a := back_bound z g
    have b := back_bound z (Gflip g)
    obtain ⟨⟨cp,_⟩,⟨cq,_⟩,_⟩ := free_box ht f
    simp only [crosses,Flex,right] at a b c cp cq
    omega

theorem extra_neg {p q : Point} (a : 0 ≤ p.2) (b : 0 ≤ q.2) : ¬Extra p q := by
  intro h
  rcases incidence h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at a b

theorem away_extra {h t : ℕ} {p q : Point} (ht : t < 2*h) (f : Free h t p q) :
    Clear Extra p q := by
  obtain ⟨⟨cp,_⟩,⟨cq,_⟩,_⟩ := free_box ht f
  exact ⟨extra_neg cp.2.1 cq.2.1,fun _ => extra_neg cp.2.1 cq.2.1⟩

end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

structure Window (h d t : ℕ) : Prop where
  z : Zig d
  hi : 4 ≤ h
  low : 1 ≤ t
  max : t ≤ h+2
  span : t+2 < d

theorem Window.short {h d t : ℕ} (w : Window h d t) : t < 2*h := by
  obtain ⟨_,_,_,_,_⟩ := w; omega

structure Pack (h d t : ℕ) : Prop where
  small : ∀ {s : ℕ}, s ≤ t → ∀ {p q}, G none s p q → G (some d) s p q
  side : ∀ {s : ℕ}, s ≤ t → ∀ {p q}, Flow h s p q → G (some d) s p q
  split : ∀ {p q : Point}, p.2 < d → G (some d) t p q →
    G (some d) 0 p q ∨ Extra p q ∨ G none t p q ∨ Flow h t p q

theorem no_side_zero {h : ℕ} {p q : Point} (a : Side h 0 p q) : False := by
  have e := side_free a
  rcases free_origin e with j|⟨u,g,_⟩|⟨u,g,_⟩
  · obtain ⟨k,hk,b,_⟩ := jet_tag j
    omega
  · exact live_zero g
  · exact live_zero g

theorem first_small {p q : Point} :
    G none 1 p q ↔ (p=(1,0) ∧ q=(2,0)) ∨ (p=(2,0) ∧ q=(1,0)) := by
  change mkEdge (put none p) (put none q) ∈ seed ↔ _
  rw [seed,mem_singleton]
  have eq : mkEdge (0,0) (0,1) = mkEdge (put none (1,0)) (put none (2,0)) := by decide
  rw [eq]
  constructor
  · intro e
    rcases incidence e with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨put_inj _ a,put_inj _ b⟩
    · exact .inr ⟨put_inj _ a,put_inj _ b⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact mk_swap _ _

theorem base_pack {h d : ℕ} (z : Zig d) : Pack h d 1 := by
  have pos : 1 ≤ start (some d)+0 := by change 1 ≤ 2*d+0; have := z.1; omega
  constructor
  · intro s hs p q a
    interval_cases s
    · exact False.elim (notMem_empty _ a)
    · apply (Gstep pos).mpr; right
      rcases first_small.mp a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (first_big z (by have := z.1; dsimp; omega)).mpr (.inl ⟨rfl,.inl rfl⟩)
      · exact (first_big z (by have := z.1; dsimp; omega)).mpr (.inr ⟨rfl,.inl rfl⟩)
  · rintro s hs p q ⟨r,hr,a⟩
    have : r = 0 := by omega
    subst r; exact (no_side_zero a).elim
  · intro p q hp e
    rcases (Gstep pos).mp e with old|fresh
    · exact .inl old
    right
    rw [first_big z hp] at fresh
    rcases fresh with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact .inr (.inl (first_small.mpr (.inl ⟨rfl,rfl⟩)))
    · exact .inl rfl
    · exact .inr (.inl (first_small.mpr (.inr ⟨rfl,rfl⟩)))
    · exact .inl (mk_swap _ _)

theorem origin_old {d : ℕ} (z : Zig d) : Seen (G (some d) 0) (1,0) := by
  exact ⟨_,back_link z (i:=0) (by have := z.1; omega)⟩

theorem previous_lip {t : ℕ} {p : Point} (r : rim p) (b : p.1 ≤ t) (pos : 2 ≤ p.1) :
    Seen (G none (t-1)) p := old_rim r (by omega) (by omega)
theorem Fire.fresh_before {k : Frame} {t : ℕ} {p q : Point} (g : Fire k t p q)
    (lo : 1 ≤ t) : ¬ Seen (G k (t-1)) p := by
  cases t with
  | zero => omega
  | succ t => exact g.fresh
theorem no_flow_low {h t : ℕ} {p q : Point} (ht : t ≤ 2*h) (a : Flow h t p q)
    (lo : lower p) (pos : 2 ≤ p.1) : Seen (G none (t-1)) p := by
  have f := (flow_box ht a).1
  apply previous_lip _ f.2.1 pos
  unfold lower at lo; unfold Within Flex at f; unfold rim
  omega

theorem above_covered {h t : ℕ} {p q : Point} (ht : t ≤ 2*h)
    (a : G none t p q) (hi : above p) : Flow h t p q := by
  obtain ⟨j,hj,m,rfl,rfl⟩ := out_old a hi
  refine ⟨2*j,by omega,side_flip (jet_side (by omega) (jet_link hj (by omega)))⟩

theorem free_not_small {h t : ℕ} {p q : Point} (ht : t < 2*h) (a : Free h t p q) :
    Clear (G none t) p q := by
  refine ⟨?_,fun c w => disjoint_diag ht a c w⟩
  intro w
  have jet := disjoint_sides ht a w
  have j := jet_small jet
  exact (mem_filter.mp (mem_filter.mp j).1).2.1 w

theorem free_clear_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (e : Free h t p q) : Clear (G (some d) t) p q := by
  have ht := w.short
  have b := away_base w.z ht e
  have s := free_not_small ht e
  have x := away_extra ht e
  have r := free_clear e
  have hp : p.2 < d := by
    have := (free_box ht e).1.2.2; have := w.span; omega
  constructor
  · intro blocked
    rcases A.split hp blocked with g|g|g|g
    · exact b.1 g
    · exact x.1 g
    · exact s.1 g
    · exact r.1 (room_decomp.mpr (.inr g))
  · intro c blocked
    rcases A.split (show (right p q).2 < d from hp) blocked with g|g|g|g
    · exact b.2 c g
    · exact x.2 c g
    · exact s.2 c g
    · exact r.2 c (room_decomp.mpr (.inr g))

theorem small_clear_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (e : Fire none t p q) : Clear (G (some d) t) p q := by
  have b := (mask p).mp e.el
  have hp : p.2 < d := by
    have := abs_le.mp (seenW e.seen).1; have := w.span; omega
  have s := e.later (by unfold start; have := w.low; omega)
  have ht := w.short
  constructor
  · intro blocked
    rcases A.split hp blocked with g|g|g|⟨l,hl,g⟩
    · have := (back_bound w.z g).1; omega
    · rcases incidence g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp at b <;> omega
    · exact e.clear.1 g
    · have j := disjoint_sides (by omega) (side_free g) s
      obtain ⟨i,hi,rfl,_,eq⟩ := jet_tag j
      exact e.clear.1 (Gmono ((Gstep (k:=none) (t:=2*i) (by unfold start; omega)).mpr
        (.inr (jet_small j))) (by omega))
  · intro c blocked
    rcases A.split (show (right p q).2 < d from hp) blocked with g|g|g|⟨l,hl,g⟩
    · have a := (back_bound w.z g).2.1
      unfold right at a; omega
    · have a : (right q p).1 = 1 := by
        rcases incidence g with ⟨_,a⟩|⟨_,a⟩ <;> rw [a]
      unfold right at a; omega
    · exact e.clear.2 c g
    · have cr : crosses (right p q) (right q p) := ⟨c.1.symm,c.2⟩
      exact disjoint_diag (by omega) (side_free g) cr s
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

theorem small_to_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (a : Fire none t p q) : Fire (some d) t p q := by
  have c := small_clear_big w A a
  have m := (mask p).mp a.el
  have hp : p.2 < d := by have := abs_le.mp (seenW a.seen).1; have := w.span; omega
  have fresh := a.fresh_before w.low
  obtain ⟨u,l,el,dire,_⟩ := a
  refine ⟨u,?_,(maskB hp).mpr (by omega),dire,c⟩
  intro v
  constructor
  · intro g
    rcases A.split hp g with g|g|g|g
    · have := (back_bound w.z g).1; omega
    · rcases incidence g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp at m <;> omega
    · exact (l v).mp g
    · exact False.elim (fresh (no_flow_low w.short.le g m.1 m.2.2))
  · rintro rfl; exact A.small le_rfl l.rel

theorem new_small_to_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (a : New none t p q) : New (some d) t p q := by
  rw [add_iff] at a ⊢
  exact a.imp (small_to_big w A) (small_to_big w A)

theorem new_ne_base {h d t : ℕ} (w : Window h d t) {p q : Point}
    (g : Fire (some d) t p q) : ¬ Seen (G (some d) 0) p :=
  fun old => g.fresh_before w.low (seen_more old (Nat.zero_le _))
theorem new_ne_extra {h d t : ℕ} (w : Window h d t) {p q : Point}
    (g : Fire (some d) t p q) (hp : p.2 < d) {u : Point} : ¬ Extra p u := by
  intro a
  have m := (maskB hp).mp g.el
  rcases incidence a with ⟨e,_⟩|⟨e,_⟩
  · exact new_ne_base w g (e.symm ▸ origin_old w.z)
  · rw [e] at m; dsimp at m; omega

theorem big_low {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (a : Fire (some d) t p q) (hp : p.2 < d) (lo : lower p) :
    Fire none t p q := by
  have m := (maskB hp).mp a.el
  have pos : 2 ≤ p.1 := by
    by_contra! small
    have eq : p = (1,0) := by unfold lower at lo; apply Prod.ext <;> dsimp <;> omega
    exact new_ne_base w a (eq.symm ▸ origin_old w.z)
  have x := new_ne_base w a
  have y : ∀ {u}, ¬ Extra p u := fun {_} => new_ne_extra w a hp
  have f := a.fresh_before w.low
  obtain ⟨u,l,_,dir,bad,ok⟩ := a
  have g : G none t p u := by
    rcases A.split hp l.rel with g|g|g|g
    · exact False.elim (x ⟨_,g⟩)
    · exact False.elim (y g)
    · exact g
    · obtain ⟨v,r⟩ := no_flow_low w.short.le g lo pos
      exact False.elim (f ⟨v,A.small (Nat.sub_le _ _) r⟩)
  refine ⟨u,?_,(mask _).mpr ⟨lo,by omega,pos⟩,dir,fun a => bad (A.small le_rfl a),
    fun c a => ok c (A.small le_rfl a)⟩
  intro v
  exact ⟨fun r => (l v).mp (A.small le_rfl r),fun eq => eq.symm ▸ g⟩

theorem fan_to_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (a : Fan h t p q) : Fire (some d) t p q := by
  have clr := free_clear_big w A (fan_free a)
  obtain ⟨u,z,dir,_⟩ := a
  have ht := w.short
  obtain ⟨s,b,_⟩ := lit ht.le z
  have hp : p.2 < d := by have := w.span; unfold Box at b; omega
  have positive : 1 ≤ p.1 + 2*p.2 := by unfold Strict above at s; omega
  have source : Flow h t p u := (room_decomp.mp z.lone.rel).resolve_left (z.off _)
  refine ⟨u,?_,(maskB hp).mpr positive,dir,clr⟩
  intro v
  constructor
  · intro g
    apply (z.lone v).mp
    apply room_decomp.mpr; right
    rcases A.split hp g with g|g|g|g
    · have a := back_bound w.z g
      have x := s.2.2
      have y := s.1
      omega
    · rcases incidence g with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at s <;> simp only [Strict,above] at s <;> omega
    · exact above_covered ht.le g s.2.1
    · exact g
  · rintro rfl
    exact A.side le_rfl source

theorem free_to_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q : Point}
    (a : Free h t p q) : New (some d) t p q := by
  rcases free_origin a with j|s|s
  · exact new_small_to_big w A (jet_small j)
  · exact (fan_to_big w A s).add
  · exact chart_flip (fan_to_big w A s).add

theorem side_all {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q : Point}
    (a : Free h t p q) : Side h t p q := by
  refine mem_filter.mpr ⟨a,?_⟩
  unfold ok
  by_cases c : crosses p q
  · have b := free_to_big w A a
    have blk := (mem_filter.mp b).2
    have no := fun e => blk ⟨(cross_iff _ _ _).mpr c,e⟩
    right
    rw [opp_mk, mk_swap (q.1,p.2) (p.1,q.2)]
    intro e
    apply no
    rw [opposite,←free_eq]
    exact free_to_big w A (show Free h t (right p q) (right q p) from e)
  · left
    rw [Bool.eq_false_iff,ne_eq,diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]
    exact c
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

theorem rear_base {h d : ℕ} (z : Zig d) {p q : Point}
    (hp : p.2 < d) (hq : q.2 < d) (a : mkEdge p q ∈ rear h) :
    G (some d) 0 p q := by
  obtain ⟨i,_,b⟩ := mem_biUnion.mp a
  simp only [mem_insert,mem_singleton] at b
  have left (l : 2*i < d) : G (some d) 0 (0,2*(i:ℤ)+1) (1,2*(i:ℤ)+1-1) := by
    have e := Gflip (back_link z l)
    convert e using 1 <;> simp only [Prod.mk.injEq] <;> omega
  have next (l : 2*i+1 < d) : G (some d) 0 (0,2*(i:ℤ)+1) (1,2*(i:ℤ)+1+1) := by
    have e := back_link z l
    convert e using 1 <;> simp only [Prod.mk.injEq] <;> omega
  rcases b with b|b <;> rcases incidence b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp at hp hq
  · exact left (by omega)
  · exact Gflip (left (by omega))
  · exact next (by omega)
  · exact Gflip (next (by omega))

theorem rear_old {h d : ℕ} (z : Zig d) {p q : Point} (hp : p.2 < d)
    (a : mkEdge p q ∈ rear h) : Seen (G (some d) 0) p := by
  have good : 0 ≤ p.2 ∧ p.1 = 1-p.2%2 := by
    obtain ⟨i,_,b⟩ := mem_biUnion.mp a
    simp only [mem_insert,mem_singleton] at b
    rcases b with b|b <;> rcases incidence b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  have eq : p = (1-((p.2.toNat:ℕ):ℤ)%2,(p.2.toNat:ℤ)) := by
    apply Prod.ext <;> dsimp <;> omega
  have a := back_link z (show p.2.toNat<d by omega)
  rw [←eq] at a
  exact ⟨_,a⟩

theorem roof_old {h t : ℕ} {p q : Point} (a : mkEdge p q ∈ roof h)
    (bp : p.1 ≤ (t:ℤ)+1) (bq : q.1 ≤ (t:ℤ)+1) : G none t p q := by
  obtain ⟨i,_,b⟩ := mem_image.mp a
  rcases incidence b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [lip] at bp bq
  · exact link (i:=i+1) (by omega) (by omega)
  · exact Gflip (link (i:=i+1) (by omega) (by omega))
theorem roof_rim {h : ℕ} {p q : Point} (a : mkEdge p q ∈ roof h) : rim p := by
  obtain ⟨i,_,b⟩ := mem_image.mp a
  rcases incidence b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [lip,rim] <;> omega

theorem room_to_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q : Point}
    (bp : p.1 ≤ (t:ℤ)+1) (bq : q.1 ≤ (t:ℤ)+1) (hp : p.2 < d) (hq : q.2 < d)
    (a : room h t p q) : G (some d) t p q := by
  rcases room_decomp.mp a with f|r
  · rcases mem_union.mp f with a|a
    · exact Gmono (rear_base w.z hp hq a) (Nat.zero_le _)
    · exact A.small le_rfl (roof_old a bp bq)
  · exact A.side le_rfl r

theorem big_to_flow {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q u : Point}
    (g : Fire (some d) t p q) (hp : p.2 < d) (a : above p) (e : G (some d) t p u) :
    Flow h t p u := by
  rcases A.split hp e with b|x|s|r
  · exact (new_ne_base w g ⟨_,b⟩).elim
  · exact (new_ne_extra w g hp x).elim
  · exact above_covered w.short.le s a
  · exact r

theorem big_to_live {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q u : Point}
    (g : Fire (some d) t p q) (hp : p.2 < d) (a : above p)
    (one : Lone (G (some d) t) p u) : Live h t p u := by
  have f := big_to_flow w A g hp a one.rel
  obtain ⟨⟨fp,bp⟩,_,_⟩ := flow_box w.short.le f
  have rm : room h t p u := room_decomp.mpr (.inr f)
  have old : ¬ Seen (room h (t-1)) p := by
    rintro ⟨v,b⟩
    apply g.fresh_before w.low
    rcases room_decomp.mp b with r|r
    · rcases mem_union.mp r with e|e
      · exact seen_more (rear_old w.z hp e) (Nat.zero_le _)
      · have c := roof_rim e
        unfold rim at c
        unfold above at a
        omega
    · exact ⟨v,A.side (Nat.sub_le _ _) r⟩
  have l : Lone (room h t) p u := by
    intro v
    constructor
    · intro e
      apply (one v).mp
      rcases room_decomp.mp e with r|r
      · exact False.elim (old ⟨v,room_walls r⟩)
      · exact A.side le_rfl r
    · rintro rfl; exact rm
  have cap : p.1+p.2 < 3*(h:ℤ) := by
    have := w.hi; have := w.max; unfold Box at bp; omega
  cases t with
  | zero => have := w.low; omega
  | succ t => exact live_iff.mpr ⟨old,cap,l⟩

theorem big_high {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (g : Fire (some d) t p q) (hp : p.2 < d) (a : above p) :
    Side h t p q := by
  apply side_all w A
  apply fan_free
  obtain ⟨u,l,_,dir,c⟩ := id g
  have b := big_to_live w A g hp a l
  obtain ⟨_,bx,_⟩ := lit w.short.le b
  refine ⟨u,b,dir,?_⟩
  have un := g.units
  simp only [UnitD,Prod.fst_sub,Prod.snd_sub] at un
  unfold Box at bx
  have := w.span
  exact ⟨fun e => c.1 (room_to_big w A (by omega) (by omega) hp (by omega) e),
    fun cr e => c.2 cr (room_to_big w A (by unfold right; omega) (by unfold right; omega)
      (by unfold right; omega) (by unfold right; omega) e)⟩

theorem from_big {h d t : ℕ} (w : Window h d t) (A : Pack h d t) {p q : Point}
    (hp : p.2 < d) (g : Fire (some d) t p q) : New none t p q ∨ Side h t p q := by
  by_cases b : lower p
  · exact .inl (big_low w A g hp b).add
  · exact .inr (big_high w A g hp (by unfold lower at b; unfold above; omega))
end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

/-- Only the positive-x corner of the large triangle is used. -/
def cornerPart (d t : ℕ) : Ed :=
  ((addedEdges (structureAt (start (some d)+t))).filter fun e => 0<e.1.1).image (mapEdge (look (some d)))
def widePart (t : ℕ) : Ed :=
  (addedEdges (structureAt t)).image (mapEdge (look none))

theorem image_can (S : Ed) (f : Point → Point) : Can (S.image (mapEdge f)) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact canon_mk _ _

theorem canon_ext {S T : Ed} (a : Can S) (b : Can T)
    (same : ∀ p q, mkEdge p q ∈ S ↔ mkEdge p q ∈ T) : S=T := by
  ext e
  constructor
  · intro h
    simpa only [a e h] using (same e.1 e.2).mp (by rw [a e h]; exact h)
  · intro h
    simpa only [b e h] using (same e.1 e.2).mpr (by rw [b e h]; exact h)

theorem map_mem {S : Ed} (a : Can S) (k : Frame) (p q : Point) :
    mkEdge p q ∈ S.image (mapEdge (look k)) ↔ mkEdge (put k p) (put k q) ∈ S := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    have id := congrArg (mapEdge (put k)) eq
    change mapEdge (put k) (mkEdge (look k e.1) (look k e.2)) = _ at id
    rw [mapped,mapped,put_look,put_look,a e he] at id
    exact id ▸ he
  · intro h
    exact mem_image.mpr ⟨_,h,by rw [mapped,look_put,look_put]⟩

theorem min_pos (p q : Point) : 0 < (mkEdge p q).1.1 ↔ 0 < p.1 ∧ 0 < q.1 := by
  simp only [mkEdge,ptLe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]
  split <;> dsimp only <;> omega

theorem corner_mem {d t : ℕ} {p q : Point} :
    mkEdge p q ∈ cornerPart d t ↔ New (some d) t p q ∧ p.2<d ∧ q.2<d := by
  unfold cornerPart
  rw [map_mem (fun e he => add_can _ e (mem_filter.mp he).1),mem_filter,min_pos]
  unfold New chart
  simp only [put]
  exact and_congr_right (fun _ => by omega)

theorem wide_mem {t : ℕ} {p q : Point} :
    mkEdge p q ∈ widePart t ↔ New none t p q := by
  unfold widePart
  rw [map_mem (add_can _)]
  simp only [New,chart,start,zero_add]

theorem new_small {t : ℕ} {p q : Point} (ht : 1 ≤ t) (a : New none t p q) :
    G none (t+1) p q :=
  (Gstep (by simpa [start] using ht)).mpr (Or.inr a)

theorem shared {h t : ℕ} (ht : 1 ≤ t) (time : t < 2*h) (p q : Point) :
    New none t p q ∧ Side h t p q ↔ Jet h t p q :=
  ⟨fun e => disjoint_sides time (side_free e.2) (new_small ht e.1),
   fun e => ⟨jet_small e,jet_side time e⟩⟩

def Partition : Prop := ∀ h d t : ℕ, Zig d → 4 ≤ h → h ≤ t+1 → t+1 ≤ h+3 → t+2 < d →
  ∀ p q : Point, p.2<d → q.2<d →
    (New (some d) t p q ↔ New none t p q ∨ Side h t p q)

theorem join_union (split : CornerGlue.Partition) {d h t : ℕ} (z : Zig d) (hh : 4 ≤ h)
    (low : h ≤ t+1) (high : t+1 ≤ h+3) (dist : t+2 < d) :
    cornerPart d t = widePart t ∪ fresh h t := by
  have time : t < 2*h := by omega
  have canT : Can (widePart t ∪ fresh h t) := by
    intro e he
    exact (mem_union.mp he).elim (image_can _ _ e) (can_fresh h t e)
  apply canon_ext (S := cornerPart d t) (image_can _ _) canT
  intro p q
  rw [corner_mem,mem_union,wide_mem]
  change (New (some d) t p q ∧ p.2<d ∧ q.2<d) ↔ New none t p q ∨ Side h t p q
  constructor
  · rintro ⟨a,b,c⟩; exact (split h d t z hh low high dist p q b c).mp a
  · intro a
    have near : p.2 < d ∧ q.2 < d := by
      rcases a with w|s
      · have g := new_small (by omega) w
        have up := (seenW (show Seen (G none (t+1)) p from ⟨q,g⟩)).1
        have uq := (seenW (show Seen (G none (t+1)) q from ⟨p,Gflip g⟩)).1
        simp only [abs_le] at up uq
        omega
      · obtain ⟨⟨_,b⟩,⟨_,c⟩,_⟩ := free_box time (side_free s)
        unfold Box at b c
        omega
    exact ⟨(split h d t z hh low high dist p q near.1 near.2).mpr a,near⟩

theorem join_inter {h t : ℕ} (ht : 1 ≤ t) (time : t < 2*h) :
    widePart t ∩ fresh h t = jet h (t+2) := by
  have source : Can (widePart t ∩ fresh h t) := by
    intro e he
    exact can_fresh h t e (mem_inter.mp he).2
  have target : Can (jet h (t+2)) := by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := jet_tag he
    exact canon_mk _ _
  apply canon_ext source target
  intro p q
  rw [mem_inter,wide_mem]
  exact shared ht time p q

end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

def positiveCorner (n : ℕ) : Ed :=
  let p (v : Point) : Point := (v.2-2^(n+2)+1,2^(n+1)-v.1)
  let active := (addedEdges (structureAt (2^(n+2)+n-1))).filter fun e => 0<e.1.1
  active.image fun e => mkEdge (p e.1) (p e.2)

theorem positiveCorner_eq (t : ℕ) :
    positiveCorner (t+1) = cornerPart (2^(t+2)) t := by
  have shift : 2^(t+1+2)+(t+1)-1 = 2*2^(t+2)+t := by
    rw [show t+1+2=t+2+1 by omega,pow_succ]; omega
  have coords : (fun v : Point => (v.2-2^(t+1+2)+1,2^(t+1+1)-v.1)) = look (some (2^(t+2))) := by
    funext v
    simp only [look,show t+1+2=t+2+1 by omega,show t+1+1=t+2 by omega,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ (2:ℤ) (t+2),mul_comm]
  unfold positiveCorner
  rw [shift,coords]
  rfl

def seam (n : ℕ) : Ed :=
  if n%2=1 then {mkEdge (n,(n:ℤ)/2) (n,(n:ℤ)/2+1)} else ∅

theorem seam_eq {h t : ℕ} (hh : 4 ≤ h) (low : h ≤ t+1) (high : t+1 ≤ h+3) :
    jet h (t+2) = seam (t+1) := by
  unfold jet seam
  by_cases par : (t+1)%2=1
  · rw [if_pos (by omega),if_pos par]
    congr 2 <;> ext <;> omega
  · rw [if_neg (by omega),if_neg par]

theorem four_power {k : ℕ} (hk : 2 ≤ k) : 4 ≤ (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem self_power (n : ℕ) : n < (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

set_option maxRecDepth 4096 in
theorem joinResult (part : CornerGlue.Partition) : OMA.R_oeis_a194693_R3.H1 := by
  intro rows wing k hk n low high
  have hh := four_power hk
  cases n with
  | zero => omega
  | succ t =>
    have z : Zig (2^(t+2)) := by
      refine ⟨four_power (by omega),?_,?_⟩
      · rw [pow_succ]; omega
      · have a := rows (t+3) (by omega)
        exact a
    have dist := self_power (t+2)
    change positiveCorner (t+1) = widePart t ∪
        ((state (2^k) (t+1)).1 \ (state (2^k) t).1) ∧
      widePart t ∩ ((state (2^k) (t+1)).1 \ (state (2^k) t).1) = seam (t+1)
    rw [positiveCorner_eq,side_diff]
    exact ⟨join_union part z hh low high dist,
      (join_inter (by omega) (by omega)).trans (seam_eq hh low high)⟩

end CornerGlue

namespace CornerGlue
open OMA.S_oeis_a194693 Finset LiveWide

theorem split_stage {h d t : ℕ} (w : Window h d t) (A : Pack h d t)
    {p q : Point} (hp : p.2 < d) :
    New (some d) t p q ↔ New none t p q ∨ Side h t p q := by
  constructor
  · intro e
    have hq : q.2 < d := by
      have b := w.span
      have a := abs_le.mp (locality w.z hp (by omega) e).2
      omega
    rcases add_iff.mp e with g|g
    · exact from_big w A hp g
    · exact (from_big w A hq g).imp chart_flip side_flip
  · rintro (a|a)
    · exact new_small_to_big w A a
    · exact free_to_big w A (side_free a)

theorem pack_next {h d t : ℕ} (w : Window h d t) (A : Pack h d t) :
    Pack h d (t+1) := by
  have low := w.low
  have bg : 1 ≤ start (some d)+t := by omega
  have sm : 1 ≤ start none+t := by omega
  constructor
  · intro s le p q g
    by_cases eq : s=t+1
    · subst s; rw [Gstep sm] at g; rw [Gstep bg]
      exact g.imp (A.small le_rfl) (new_small_to_big w A)
    · exact A.small (by omega) g
  · intro s le p q g
    by_cases eq : s=t+1
    · subst s
      obtain ⟨r,lt,e⟩ := g
      rw [Gstep bg]
      by_cases b : r=t
      · subst r; exact .inr (free_to_big w A (side_free e))
      · exact .inl (A.side le_rfl ⟨r,by omega,e⟩)
    · exact A.side (by omega) g
  · intro p q hp g
    rw [Gstep bg,split_stage w A hp] at g
    rcases g with old|s|r
    · rcases A.split hp old with b|x|s|⟨j,lt,e⟩
      · exact .inl b
      · exact .inr (.inl x)
      · exact .inr (.inr (.inl (Gmono s (Nat.le_succ t))))
      · exact .inr (.inr (.inr ⟨j,by omega,e⟩))
    · exact .inr (.inr (.inl ((Gstep sm).mpr (.inr s))))
    · exact .inr (.inr (.inr ⟨t,by omega,r⟩))

theorem pack_all {h d t : ℕ} (w : Window h d t) : Pack h d t := by
  have lo := w.low
  induction t,lo using Nat.le_induction with
  | base => exact base_pack w.z
  | succ t lo ih =>
    have prev : Window h d t :=
      ⟨w.z,w.hi,lo,by have := w.max; omega,by have := w.span; omega⟩
    exact pack_next prev (ih prev)

theorem resolved : Partition := by
  intro h d t z low lo hi l p q hp _
  have w : Window h d t := ⟨z,low,by omega,by omega,l⟩
  exact split_stage w (pack_all w) hp
end CornerGlue

theorem OMA.solution : OMA.R_oeis_a194693_R3.H1 :=
  CornerGlue.joinResult CornerGlue.resolved
