import OMAReductions.R_oeis_a194693_R3
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262196
-- The A194433 model of @julianibarz, the frontier of @sturdy4days
-- and the chamber geometry of @avivorly supply the plus process.
-- A194693 uses its square shell to project into the wide wedge.
-- Four explicit edge sets give the counts and the initial zigzag.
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @WideSource.Frontier.bounds_at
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @WideSource.Frontier.vertex_bound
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @WideSource.Frontier.vertex_bound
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @WideSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @WideSource.Frontier.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @WideSource.Frontier.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @WideSource.Frontier.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @WideSource.Frontier.outgoing_column_added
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
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @WideSource.Frontier.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @WideSource.Frontier.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @WideSource.Frontier.columnLeaf_one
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

namespace ToothpickGrowth.Room
open WideSource.Seed WideSource.Frontier

def pascal : ℕ → ℤ → ZMod 2 :=
  Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))

def supported (H y : ℤ) : Prop := -H < y ∧ y < H ∧ (y+H-1)%2=0

instance (H y : ℤ) : Decidable (supported H y) := by unfold supported; infer_instance

/-- Before each dyadic Pascal time the entire alternating interval is active. -/
theorem fullPascal (k : ℕ) (y : ℤ) :
    pascal (2^k-1) y = if supported ((2:ℤ)^k) y then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0) = if supported 1 y then 1 else 0
    have eq : supported 1 y ↔ y=0 := by unfold supported; omega
    simp only [eq]
  | succ k ih =>
    let m : ℕ := 2^k
    let H : ℤ := 2^k
    have hm : 0 < m := by dsimp [m]; positivity
    have hp : 0 < H := by dsimp [H]; positivity
    have succ : 2^(k+1)-1=m-1+2^k := by rw [pow_succ]; change m*2-1=m-1+m; omega
    have step : ∀ t y, pascal (t+1) y=pascal t (y-1)+pascal t (y+1) := fun _ _ => rfl
    rw [succ,power_step pascal step k (m-1) y,ih,ih,pow_succ]
    change (if supported H (y-H) then (1:ZMod 2) else 0)+(if supported H (y+H) then 1 else 0) =
      if supported (H*2) y then 1 else 0
    have pp : (y+H+H-1)%2=(y-1)%2 := by
      rw [show y+H+H-1=y-1+H*2 by ring,Int.add_mul_emod_self_right]
    have pp' : (y+H*2-1)%2=(y-1)%2 := by simpa only [show H*2=H+H by ring,Int.add_assoc] using pp
    have pp'' : (y-H+H-1)%2=(y-1)%2 := by rw [sub_add_cancel]
    split_ifs <;> first | decide | (simp only [supported,pp,pp',pp''] at *; omega)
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

theorem color_of_recent {n : ℕ} (hn : 2 ≤ n) {p q : Point} (h : q ∈ neighbors (structureAt n) p)
    (new : p ∉ vertices (structureAt (n-1))) :
    (p.1+p.2)%2 = (((n+1)/2:ℕ):ℤ)%2 ∧ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ↔ n%2 = 0) := by
  cases n with
  | zero => omega
  | succ n =>
    have one : 1 ≤ n := by omega
    exact paint_step one (colored one).1 (colored one).2 h new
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

end WideBeam
namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

/-- Applied below only at times 2*d−1. -/
def SquareTop (t : ℕ) : Prop :=
  ∀ p, p ∉ vertices (X (t-1)) → (neighbors (X t) p).card = 1 →
    |p.1| = t ∨ |p.2| = t

def TopX (d : ℕ) (x : ℤ) : Prop := -(d:ℤ) < x ∧ x < d ∧ (x + d - 1)%2 = 0
def hiPt (d : ℕ) (x : ℤ) : Point := (x,2*(d:ℤ)-1)
def loPt (d : ℕ) (x : ℤ) : Point := (x,2*(d:ℤ)-2)

theorem topFront {n : ℕ} (ho : n%2 ≠ 0) {p u : Point} (h : u ∈ neighbors (X n) p)
    (y : p.2 = n) : p.1%2 = ((n:ℤ)/2)%2 ∧ u.1 = p.1 ∧ u.2 = (n:ℤ)-1 := by
  have a := (WideSource.Frontier.bounds_at n _ _ (xSwap h)).2 y
  exact ⟨a.2.1,by simpa only [if_pos ho] using a.2.2.2.1,a.2.2.1⟩

theorem xFresh {n : ℕ} (hn : 2 ≤ n) {p u d : Point} (h : goes (structureAt n) p u)
    (hd : d ∈ branchDirs (p-u)) (hf : mkEdge p (p+d) ∈ freeCandidates (structureAt n)) :
    p ∉ vertices (X (n-1)) := by
  have hg : (neighbors (X n) p).card = 1 := by
    rw [((agreement n).locate h).1,card_singleton]
  exact WideSource.Frontier.stage_age n hn p _
    ⟨hg,u,incmono (agreement n).1 h.inc,d,hd,rfl⟩ ((agreement n).proposal h hd hf)

theorem topOnly {d : ℕ} (hd : 2 ≤ d) (sh : SquareTop (2*d-1)) {p u v : Point}
    (h : goes (structureAt (2*d-1)) p u) (hv : v ∈ branchDirs (p-u))
    (hf : mkEdge p (p+v) ∈ freeCandidates (structureAt (2*d-1))) :
    ∃ x, TopX d x ∧ p = hiPt d x ∧ u = loPt d x := by
  have hs := sh p (xFresh (by omega) h hv hf) (by rw [((agreement _).locate h).1,card_singleton])
  have hc := cap_iff.mp h.2.2
  unfold WideTransfer.D at hc
  simp only [abs_eq_max_neg] at hs
  have upper := xSeenY (vmono (agreement _).1 h.seen)
  have y : p.2 = ((2*d-1 : ℕ) : ℤ) := by omega
  have a := topFront (show (2*d-1)%2 ≠ 0 by omega) (incmono (agreement _).1 h.inc) y
  have et : ((2*d-1 : ℕ) : ℤ) / 2 = (d:ℤ)-1 := by omega
  rw [et] at a
  have par : (p.1 + (d:ℤ) - 1)%2 = 0 := by
    rw [add_sub_assoc, Int.add_emod, a.1]
    omega
  refine ⟨p.1,⟨by omega,by omega,par⟩,?_,?_⟩ <;> ext <;> simp only [hiPt,loPt] <;> omega

theorem swap_singleton {n : ℕ} {p u : Point} (h : neighbors (X n) p = {u}) :
    neighbors (X n) (p.2,p.1) = {(u.2,u.1)} := by
  ext q
  rw [mem_singleton]
  constructor
  · intro hq
    have a : (q.2,q.1) ∈ neighbors (X n) p := xSwap hq
    rw [h,mem_singleton] at a
    rw [← a]
  · rintro rfl
    exact xSwap (show u ∈ neighbors (X n) p by rw [h]; exact mem_singleton_self _)

open Chamber1.ToothpickGrowth.Room in
theorem topLeaf {k d : ℕ} (hd : 2 ≤ d) (hpow : d = 2^k) {x : ℤ} (hx : TopX d x) :
    goes (structureAt (2*d-1)) (hiPt d x) (loPt d x) := by
  have ht : 1 ≤ 2*d-1 := by omega
  have col : (neighbors (X (2*d-1)) (((2*d-1:ℕ):ℤ),x)).card = 1 := by
    apply (WideSource.Frontier.columnLeaf_iff_bit
      (fun _ hn => WideSource.Frontier.column_neighbors hn) ht x).mpr
    change pascal ((2*d-1)/2) x ≠ 0
    have a : supported ((2:ℤ)^k) x := by
      have e : (2:ℤ)^k = (d:ℤ) := by rw [hpow]; norm_cast
      rw [e]; exact hx
    rw [show (2*d-1)/2 = 2^k-1 by omega,fullPascal k x,if_pos a]
    exact one_ne_zero
  obtain ⟨q,hq⟩ := card_eq_one.mp col
  have hq' := swap_singleton hq
  change neighbors (X (2*d-1)) (x,((2*d-1:ℕ):ℤ)) = {(q.2,q.1)} at hq'
  have em : (x,((2*d-1:ℕ):ℤ)) = hiPt d x := by
    exact Prod.ext rfl (show ((2*d-1:ℕ):ℤ) = 2*(d:ℤ)-1 by omega)
  rw [em] at hq'
  have a := topFront (show (2*d-1)%2 ≠ 0 by omega)
    (show (q.2,q.1) ∈ neighbors (X (2*d-1)) (hiPt d x) by rw [hq']; exact mem_singleton_self _)
    (by simp only [hiPt]; omega)
  have eq : (q.2,q.1) = loPt d x := by
    simp only [hiPt,loPt,Prod.mk.injEq] at a ⊢
    omega
  rw [eq] at hq'
  apply (agreement _).fromX _ hq'
  simp only [cap_iff,WideTransfer.D,hiPt]
  unfold TopX at hx
  omega

theorem emit_rise {n : ℕ} {p u v : Point} (h : goes (structureAt n) p u)
    (hv : v ∈ branchDirs (p-u)) (high : (p+v).2 > n) :
    mkEdge p (p+v) ∈ addedEdges (structureAt n) := by
  apply emit h hv
  rintro ⟨_,ho⟩
  rw [opp_mk] at ho
  exact (not_lt_of_ge (xSeenY (vmono (agreement n).1 (appears ho))) high)

theorem top_dirs (d : ℕ) (x : ℤ) {v : Point} :
    v ∈ branchDirs (hiPt d x - loPt d x) ↔ v = (1,1) ∨ v = (-1,1) := by
  have a : hiPt d x - loPt d x = ((0,1) : Point) := by
    simp only [hiPt,loPt,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]; omega
  rw [a]
  simp [branchDirs]

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def z (d i : ℕ) : Point := ((i:ℤ)-d,2*(d:ℤ)-(i:ℤ)%2)
def tooth (d i : ℕ) : Edge := mkEdge (z d i) (z d (i+1))
def zig (d : ℕ) : Finset Edge := (range (2*d)).image (tooth d)

theorem tooth_eq (d i : ℕ) : tooth d i = (z d i, z d (i+1)) := by
  have less : (z d i).1 < (z d (i+1)).1 := by simp [z]
  simp [tooth,mkEdge,ptLe,less]

theorem zig_card (d : ℕ) : (zig d).card = 2*d := by
  have inj : Function.Injective (tooth d) := by
    intro i j h
    rw [tooth_eq,tooth_eq] at h
    have a := congrArg (fun e => e.1.1) h
    simp only [z] at a; omega
  rw [zig,card_image_of_injective _ inj,card_range]

theorem toZig {d : ℕ} {x : ℤ} (hx : TopX d x) {v : Point}
    (hv : v ∈ branchDirs (hiPt d x - loPt d x)) :
    mkEdge (hiPt d x) (hiPt d x + v) ∈ zig d := by
  unfold TopX at hx
  rcases (top_dirs _ _).mp hv with rfl|rfl
  · let i := (x+d).toNat
    have hi : i ∈ range (2*d) := by rw [mem_range]; dsimp [i]; omega
    have ha : z d i = hiPt d x := by
      ext <;> simp only [z,i,hiPt] <;> omega
    have hb : z d (i+1) = hiPt d x + ((1,1) : Point) := by
      ext <;> simp only [z,i,hiPt,Prod.fst_add,Prod.snd_add] <;> omega
    exact mem_image.mpr ⟨i,hi,by rw [tooth,ha,hb]⟩
  · let i := (x+d-1).toNat
    have hi : i ∈ range (2*d) := by rw [mem_range]; dsimp [i]; omega
    have ha : z d (i+1) = hiPt d x := by
      ext <;> simp only [z,i,hiPt] <;> omega
    have hb : z d i = hiPt d x + ((-1,1) : Point) := by
      ext <;> simp only [z,i,hiPt,Prod.fst_add,Prod.snd_add] <;> omega
    exact mem_image.mpr ⟨i,hi,by rw [tooth,ha,hb,mk_swap]⟩

theorem emitTop {k d : ℕ} (hd : 2 ≤ d) (hpow : d = 2^k) {x : ℤ}
    (hx : TopX d x) {v : Point} (hv : v = (1,1) ∨ v = (-1,1)) :
    mkEdge (hiPt d x) (hiPt d x + v) ∈ addedEdges (structureAt (2*d-1)) := by
  apply emit_rise (topLeaf hd hpow hx) ((top_dirs _ _).mpr hv)
  rcases hv with rfl|rfl <;> simp only [hiPt,Prod.snd_add] <;> omega

theorem ofZig {k d i : ℕ} (hd : 2 ≤ d) (hpow : d = 2^k) (hi : i < 2*d) :
    tooth d i ∈ addedEdges (structureAt (2*d-1)) := by
  unfold tooth
  by_cases ho : (i:ℤ)%2=1
  · let x := (i:ℤ)-d
    have hx : TopX d x := by unfold TopX x; omega
    have ha : z d i = hiPt d x := by
      exact Prod.ext rfl (show 2*(d:ℤ)-(i:ℤ)%2 = 2*(d:ℤ)-1 by omega)
    have hb : z d (i+1) = hiPt d x + ((1,1) : Point) := by
      ext <;> simp only [z,x,hiPt,Prod.fst_add,Prod.snd_add] <;> omega
    rw [ha,hb]
    exact emitTop hd hpow hx (Or.inl rfl)
  · let x := (i:ℤ)+1-d
    have hx : TopX d x := by unfold TopX x; omega
    have ha : z d (i+1) = hiPt d x := by
      ext <;> simp only [z,x,hiPt] <;> omega
    have hb : z d i = hiPt d x + ((-1,1) : Point) := by
      ext <;> simp only [z,x,hiPt,Prod.fst_add,Prod.snd_add] <;> omega
    rw [ha,hb,mk_swap]
    exact emitTop hd hpow hx (Or.inr rfl)

/-- The dyadic row consists of a single zigzag with no gaps or extra edges. -/
theorem allZig {k d : ℕ} (hd : 2 ≤ d) (hpow : d = 2^k) (hs : SquareTop (2*d-1)) :
    addedEdges (structureAt (2*d-1)) = zig d := by
  ext e
  constructor
  · intro he
    obtain ⟨p,u,v,h,hv,rfl⟩ := raw_iff.mp (add_raw he)
    obtain ⟨x,hx,rfl,rfl⟩ := topOnly hd hs h hv (mem_filter.mp he).1
    exact toZig hx hv
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ofZig hd hpow (mem_range.mp hi)

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def Fresh (n : ℕ) (p u : Point) : Prop :=
  goes (structureAt n) p u ∧ p ∉ vertices (structureAt (n-1))

theorem Fresh.parent {n : ℕ} (hn : 1 ≤ n) {p u : Point} (h : Fresh (n+1) p u) :
    ∃ q v, Fresh n u q ∧ v ∈ branchDirs (u-q) ∧ p=u+v := by
  have a := h.2
  rw [Nat.add_sub_cancel] at a
  obtain ⟨q,v,hg,hd,hf,e⟩ := new_parent hn h.1.inc a
  exact ⟨q,v,⟨hg,recent hn hg hd hf⟩,hd,e⟩

theorem above {n : ℕ} {p : Point} (h : p.2 > n) : p ∉ vertices (structureAt n) :=
  fun g => (not_lt_of_ge (xSeenY (vmono (agreement n).1 g))) h

theorem rim_fresh {n : ℕ} (hn : 1 ≤ n) (s : Bool) :
    Fresh n (rim s n) (rim s (n-1)) := by
  refine ⟨(agreement n).fromX (rim_cap _ _) (xTip hn),above ?_⟩
  simp only [rim]; omega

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

theorem oneStepRims {d : ℕ} (hd : 2 ≤ d) (h : TwoRims (2*d)) : TwoRims (2*d+1) := by
  intro p u hf
  obtain ⟨q,v,hu,hv,rfl⟩ := hf.parent (by omega)
  obtain ⟨s,rfl,rfl⟩ := h _ _ hu
  have hc := cap_iff.mp hf.1.2.2
  rcases rim_dir (by omega) hv with ⟨ho,_⟩ | ⟨_,hv⟩
  · omega
  rcases hv with rfl|rfl
  · cases s <;> simp only [WideTransfer.D,rim,if_true,Bool.false_eq_true,if_false,
      Prod.fst_add,Prod.snd_add] at hc <;> omega
  · refine ⟨s,?_,by rw [Nat.add_sub_cancel]⟩
    cases s <;> ext <;> simp only [rim,if_true,Bool.false_eq_true,if_false,
      Prod.fst_add,Prod.snd_add] <;> omega

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def fan (w : Edge) : Finset Edge :=
  (branchDirs (w.1-w.2)).toFinset.image (fun v => mkEdge w.1 (w.1+v))

theorem fan_card (w : Edge) : (fan w).card = 2 := by
  have inj : Function.Injective (fun v : Point => mkEdge w.1 (w.1+v)) := by
    intro a b' h
    rcases incidence h with ⟨_,e⟩|⟨f,g⟩
    · exact add_left_cancel e
    · exact add_left_cancel (g.trans f)
  rw [fan,card_image_of_injective _ inj]
  simp only [branchDirs]
  by_cases hx : (w.1-w.2).1 = 0
  · simp [hx]
  rw [if_neg hx]
  split
  · simp
  · simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact card_pair (fun eq => hx (congrArg Prod.fst eq))

theorem Fresh.emitFront {n : ℕ} {p u v : Point} (h : Fresh n p u)
    (hy : p.2 = n) (hv : v ∈ branchDirs (p-u)) :
    mkEdge p (p+v) ∈ addedEdges (structureAt n) := by
  have hx := xSwap (incmono (agreement _).1 h.1.inc)
  have a : u.2 = (n:ℤ)-1 := ((WideSource.Frontier.bounds_at n _ _ hx).2 hy).2.2.1
  have vy : v.2 = 0 ∨ v.2 = 1 := by
    have dy : p.2-u.2 = 1 := by omega
    simp only [branchDirs,Prod.fst_sub,Prod.snd_sub,dy,one_ne_zero,if_false] at hv
    split_ifs at hv <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hv <;>
      rcases hv with rfl|rfl <;> simp
  rcases vy with hz|hr
  · apply emit h.1 hv
    rw [diag_mk]
    simp [hz]
  · apply emit_rise h.1 hv
    simp only [Prod.snd_add,hr]; omega

theorem Fresh.separate {n : ℕ} (hn : 2 ≤ n) {p q u w : Point}
    (h : Fresh n p u) (g : Fresh n q w) (hy : p.2=q.2)
    (hne : (p,u) ≠ (q,w)) : Disjoint (fan (p,u)) (fan (q,w)) := by
  rw [disjoint_left]
  intro e a c
  obtain ⟨v,hv,rfl⟩ := mem_image.mp a
  obtain ⟨d,_,eq⟩ := mem_image.mp c
  change mkEdge q (q+d) = mkEdge p (p+v) at eq
  rcases incidence eq with ⟨rfl,_⟩|⟨rfl,_⟩
  · have he := h.1.1.symm.trans g.1.1
    exact hne (Prod.ext rfl (singleton_inj.mp he))
  · have col := (color_of_recent hn h.1.inc h.2).1.trans
      (color_of_recent hn g.1.inc g.2).1.symm
    have lim := (turn (unit h.1.inc) (List.mem_toFinset.mp hv)).1
    simp only [UnitD,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at lim
    simp only [Prod.fst_add,Prod.snd_add] at col hy
    omega

theorem front_count {n : ℕ} (hn : 2 ≤ n) (L : Finset Edge)
    (spec : ∀ p u, (p,u) ∈ L ↔ Fresh n p u)
    (top : ∀ p u, Fresh n p u → p.2 = n) :
    (addedEdges (structureAt n)).card = L.card * 2 := by
  have eq : addedEdges (structureAt n) = L.biUnion fan := by
    ext e
    constructor
    · intro he
      obtain ⟨p,u,v,h,hv,rfl⟩ := raw_iff.mp (add_raw he)
      have f : Fresh n p u := ⟨h,recent (by omega) h hv (mem_filter.mp he).1⟩
      exact mem_biUnion.mpr ⟨(p,u),(spec _ _).mpr f,
        mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩⟩
    · intro he
      obtain ⟨⟨p,u⟩,hw,he⟩ := mem_biUnion.mp he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      have h := (spec _ _).mp hw
      exact h.emitFront (top _ _ h) (List.mem_toFinset.mp hv)
  have apart : (L : Set Edge).PairwiseDisjoint fan := by
    rintro ⟨p,u⟩ a ⟨q,w⟩ c ne
    have h := (spec p u).mp a
    have g := (spec q w).mp c
    exact h.separate hn g ((top _ _ h).trans (top _ _ g).symm) ne
  rw [eq,card_biUnion apart]
  exact sum_const_nat (fun w _ => fan_card w)

theorem TwoRims.count {n : ℕ} (hn : 2 ≤ n) (h : TwoRims n) :
    (addedEdges (structureAt n)).card = 4 := by
  let w (s : Bool) := (rim s n,rim s (n-1))
  let L : Finset Edge := {w false,w true}
  have neq : w false ≠ w true := by
    intro eq
    have he := congrArg (fun e => e.1.1) eq
    simp only [w,rim,if_true,Bool.false_eq_true,if_false] at he
    omega
  have size : L.card = 2 := card_pair neq
  have spec : ∀ p u, (p,u) ∈ L ↔ Fresh n p u := by
    intro p u
    simp only [L,w,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact rim_fresh (by omega) _
    · intro g
      obtain ⟨s,rfl,rfl⟩ := h p u g
      cases s <;> simp
  have top : ∀ p u, Fresh n p u → p.2 = n := by
    intro p u g
    obtain ⟨s,rfl,_⟩ := h _ _ g
    rfl
  rw [front_count hn L spec top,size]

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

def sideDir (s : Bool) : Point := (if s then -1 else 1,1)
def fourth (d : ℕ) (i : Bool × Bool) : Edge :=
  (rim i.1 (2*d+1) + sideDir i.2,rim i.1 (2*d+1))

theorem fourth_inj {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (fun i => (fourth d i).1) := by
  rintro ⟨a,b'⟩ ⟨c,e⟩ h
  have eq := congrArg Prod.fst h
  cases a <;> cases b' <;> cases c <;> cases e <;>
    first | rfl | (simp only [fourth,rim,sideDir,Prod.fst_add,Bool.false_eq_true,if_false,if_true] at eq; omega)

theorem fourth_high (d : ℕ) (i : Bool × Bool) : (fourth d i).1.2 = ((2*d+2 : ℕ) : ℤ) := by
  simp only [fourth,rim,sideDir,Prod.snd_add]; omega

theorem fourth_cap {d : ℕ} (i : Bool × Bool) : Cap (fourth d i).1 := by
  rcases i with ⟨s,t⟩
  cases s <;> cases t <;> simp only [cap_iff,WideTransfer.D,fourth,sideDir,rim,
    Prod.fst_add,Prod.snd_add,if_true,if_false,Bool.false_eq_true] <;> omega

theorem fourth_seen {d : ℕ} (h : TwoRims (2*d+1)) {p u : Point}
    (a : u ∈ neighbors (structureAt (2*d+2)) p) (fresh : p ∉ vertices (structureAt (2*d+1))) :
    ∃ i, (p,u) = fourth d i := by
  have hn : 1 ≤ 2*d+1 := by omega
  obtain ⟨q,v,hg,hv,hf,rfl⟩ := new_parent hn a fresh
  obtain ⟨s,rfl,rfl⟩ := h _ _ ⟨hg,recent hn hg hv hf⟩
  rcases rim_dir hn hv with ⟨_,hv⟩|⟨ho,_⟩
  · rcases hv with rfl|rfl
    · exact ⟨(s,false),rfl⟩
    · exact ⟨(s,true),rfl⟩
  · omega

theorem fourth_fresh {d : ℕ} (hd : 2 ≤ d) (h : TwoRims (2*d+1)) (i : Bool × Bool) :
    Fresh (2*d+2) (fourth d i).1 (fourth d i).2 := by
  have hn : 1 ≤ 2*d+1 := by omega
  have yh := fourth_high d i
  have high : (fourth d i).1.2 > ((2*d+1:ℕ):ℤ) := by omega
  have fresh := above high
  have pos : (fourth d i).1 ≠ (0,0) := by
    intro e; rw [e] at high; simp only at high; omega
  have candidate : mkEdge (fourth d i).2 (fourth d i).1 ∈ addedEdges (structureAt (2*d+1)) := by
    have hd' : sideDir i.2 ∈ branchDirs (rim i.1 (2*d+1)-rim i.1 (2*d+1-1)) := by
      rw [rim_delta hn,if_neg (show (2*d+1)%2 ≠ 0 by omega)]
      cases e : i.2 <;> simp [sideDir,branchDirs]
    exact emit_rise (rim_fresh hn i.1).1 hd' high
  refine ⟨⟨?_,pos,fourth_cap i⟩,fresh⟩
  apply Subset.antisymm
  · intro u hu
    obtain ⟨j,e⟩ := fourth_seen h hu fresh
    have ex := congrArg Prod.fst e
    have ij : i=j := fourth_inj hd ex
    subst j
    exact mem_singleton.mpr (congrArg Prod.snd e)
  · apply singleton_subset_iff.mpr
    rw [LiveWide.next hn]
    rw [mk_swap] at candidate
    exact incident (mem_union_right _ candidate)

theorem four_count {d : ℕ} (hd : 2 ≤ d) (h : TwoRims (2*d+1)) :
    (addedEdges (structureAt (2*d+2))).card = 8 := by
  let L := univ.image (fourth d)
  have inj : Function.Injective (fourth d) := fun i j e => fourth_inj hd (congrArg Prod.fst e)
  have size : L.card = 4 := by rw [show L = univ.image (fourth d) by rfl,
    card_image_of_injective _ inj]; decide
  have spec : ∀ p u, (p,u) ∈ L ↔ Fresh (2*d+2) p u := by
    intro p u
    constructor
    · intro he
      obtain ⟨i,_,e⟩ := mem_image.mp he
      have g := fourth_fresh hd h i
      rw [e] at g
      exact g
    · intro g
      have a : p ∉ vertices (structureAt (2*d+1)) := g.2
      obtain ⟨i,e⟩ := fourth_seen h g.1.inc a
      exact mem_image.mpr ⟨i,mem_univ _,e.symm⟩
  have top : ∀ p u, Fresh (2*d+2) p u → p.2 = ((2*d+2:ℕ):ℤ) := by
    intro p u hg
    obtain ⟨i,_,e⟩ := mem_image.mp ((spec _ _).mpr hg)
    have hi := fourth_high d i
    rw [e] at hi
    exact hi
  rw [front_count (by omega) L spec top,size]

end WideBeam

namespace WideBeam
open OMA.S_oeis_a194693 Finset LiveWide

/-- The compact cross recurrence in the shared premise has exactly the same
    seed and step as A194433. This uses the boardEq induction from the
    A194435 narrow charts. -/
def board : ℕ → Finset Edge := Nat.rec (motive:=fun _ => Finset Edge) ∅ fun n S =>
  if n = 0 then WideSource.Seed.initialCross else WideSource.Seed.step S

theorem boardEq (n : ℕ) : board n = X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change WideSource.Seed.step (board (n+1)) = WideSource.Seed.step (X (n+1))
      rw [ih]

theorem four_terms {d : ℕ} (hd : 2 ≤ d)
    (hz : addedEdges (structureAt (2*d-1)) = zig d) :
    let W (n : ℕ) := (addedEdges (structureAt (n-1))).card
    W (2*d) = 2*d ∧ W (2*d+1) = 4 ∧ W (2*d+2) = 4 ∧ W (2*d+3) = 8 := by
  have a := zigRims hd hz
  have c := oneStepRims hd a
  exact ⟨congrArg card hz |>.trans (zig_card d),a.count (by omega),c.count (by omega),four_count hd c⟩

theorem pow_two {k : ℕ} (hk : 2 ≤ k) : 2 ≤ 2^(k-1) ∧ 2^k = 2 * 2^(k-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [show m+2-1=m+1 by omega, pow_succ]
  have a : 0 < (2:ℕ)^m := by positivity
  omega

set_option maxRecDepth 4096 in
theorem result : OMA.R_oeis_a194693_R3.H2 := by
  intro shell
  have each (k : ℕ) : SquareTop (2*2^k-1) := by
    have a : ∀ p, p ∉ vertices (board (2*2^k-1-1)) →
        (neighbors (board (2*2^k-1)) p).card = 1 →
        |p.1| = ((2*2^k-1:ℕ):ℤ) ∨ |p.2| = ((2*2^k-1:ℕ):ℤ) := shell k
    rw [boardEq,boardEq] at a
    exact a
  have rows (k : ℕ) (hk : 2 ≤ k) :
      addedEdges (structureAt (2*2^(k-1)-1)) = zig (2^(k-1)) :=
    allZig (pow_two hk).1 rfl (each (k-1))
  constructor
  · exact rows
  · intro W k hk
    have a := four_terms (pow_two hk).1 (rows k hk)
    rw [← (pow_two hk).2] at a
    exact a

end WideBeam

theorem OMA.solution : OMA.R_oeis_a194693_R3.H2 := WideBeam.result
