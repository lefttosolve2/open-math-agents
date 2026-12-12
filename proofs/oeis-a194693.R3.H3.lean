import OMAReductions.R_oeis_a194693_R3
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266994 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262196
-- A194693 desk notes 1449451 (@chikchikchak), 2406772 and 2404644, PLAN 2452943.
-- @avivorly's axial room and @sturdy4days's frontier framework, with the
-- western census from the A194435 proof, give the clock and geometry.
-- Below we identify the exact live row, its odd tangent coincidences, the
-- two edge batches that form a three-tip state, and its six and nine successors.

-- Shared chamber input to both A194443 (PR #263293) and A194435.
-- The earlier A194433 proofs are credited at their source lines below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293 (via LTS Wiki)
-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean (via LTS Wiki)
namespace RoomSource.Seed
abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S
def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))
def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card
end RoomSource.Seed

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
namespace RoomSource.Frontier
open RoomSource.Seed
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @RoomSource.Frontier.turn_mk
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
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @RoomSource.Frontier.turn_four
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @RoomSource.Frontier.turn_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @RoomSource.Frontier.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @RoomSource.Frontier.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have rot_inj : Function.Injective rot := @RoomSource.Frontier.rot_inj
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @RoomSource.Frontier.turn_mk
  have rot_inj : Function.Injective rot := @RoomSource.Frontier.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @RoomSource.Frontier.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @RoomSource.Frontier.dirs_turn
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @RoomSource.Frontier.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @RoomSource.Frontier.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @RoomSource.Frontier.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @RoomSource.Frontier.raw_canon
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @RoomSource.Frontier.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @RoomSource.Frontier.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @RoomSource.Frontier.opp_turn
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
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @RoomSource.Frontier.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @RoomSource.Frontier.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @RoomSource.Frontier.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @RoomSource.Frontier.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @RoomSource.Frontier.raw_unit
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @RoomSource.Frontier.added_invariants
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @RoomSource.Frontier.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @RoomSource.Frontier.bound_next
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @RoomSource.Frontier.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @RoomSource.Frontier.bounds_at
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @RoomSource.Frontier.vertex_bound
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @RoomSource.Frontier.vertex_bound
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @RoomSource.Frontier.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @RoomSource.Frontier.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @RoomSource.Frontier.outgoing_column_added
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
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @RoomSource.Frontier.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @RoomSource.Frontier.bit_succ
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
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @RoomSource.Frontier.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @RoomSource.Frontier.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @RoomSource.Frontier.columnLeaf_one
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @RoomSource.Frontier.local_turn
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @RoomSource.Frontier.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @RoomSource.Frontier.free_origin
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
      (_h : e ∈ rawCandidates S), UnitEdge e := @RoomSource.Frontier.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @RoomSource.Frontier.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @RoomSource.Frontier.opposite_changes_color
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @RoomSource.Frontier.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @RoomSource.Frontier.free_origin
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
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @RoomSource.Frontier.raw_of_proposes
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @RoomSource.Frontier.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @RoomSource.Frontier.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @RoomSource.Frontier.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @RoomSource.Frontier.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @RoomSource.Frontier.next_color_formula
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @RoomSource.Frontier.stages_from_two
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @RoomSource.Frontier.stages_from_two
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @RoomSource.Frontier.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @RoomSource.Frontier.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @RoomSource.Frontier.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))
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
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @RoomSource.Frontier.slantHeight_succ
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
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @RoomSource.Frontier.slantHeight_lt_succ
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
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @RoomSource.Frontier.slantHeight_succ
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
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @RoomSource.Frontier.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @RoomSource.Frontier.stage_profile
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @RoomSource.Frontier.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @RoomSource.Frontier.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @RoomSource.Frontier.moving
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
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @RoomSource.Frontier.slant_at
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
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @RoomSource.Frontier.slant_at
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
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @RoomSource.Frontier.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @RoomSource.Frontier.slant_point_sum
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
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @RoomSource.Frontier.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @RoomSource.Frontier.slant_point_sum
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
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @RoomSource.Frontier.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @RoomSource.Frontier.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @RoomSource.Frontier.outward_step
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @RoomSource.Frontier.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @RoomSource.Frontier.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @RoomSource.Frontier.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @RoomSource.Frontier.slant_added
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
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @RoomSource.Frontier.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @RoomSource.Frontier.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @RoomSource.Frontier.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @RoomSource.Frontier.slantLeaf_one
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
end RoomSource.Frontier

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
namespace Chamber1
section
namespace ToothpickGrowth
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth
end
section
namespace ToothpickGrowth.Room
namespace FencesFacts
end FencesFacts
open FencesFacts
open RoomSource.Seed RoomSource.Frontier
def Adjacent (p w : Point) : Prop := -1≤p.1-w.1 ∧ p.1-w.1≤1 ∧ -1≤p.2-w.2 ∧ p.2-w.2≤1
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
def pascal : ℕ → ℤ → ZMod 2 :=
  Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
def supported (H y : ℤ) : Prop := -H < y ∧ y < H ∧ (y+H-1)%2=0
instance (H y : ℤ) : Decidable (supported H y) := by unfold supported; infer_instance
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
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
def Oct (w : Point) : Prop := 0 < w.2 ∧ w.2 < w.1
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth
namespace SeparatorFacts
end SeparatorFacts
open SeparatorFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
namespace AnnulusFacts
end AnnulusFacts
open AnnulusFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
def flipY (p : Point) : Point := (p.1,-p.2)
namespace GridSym
namespace SymmetriesFacts
end SymmetriesFacts
open SymmetriesFacts
end GridSym
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
def branches (p u : Point) : Finset Edge :=
  (branchDirs (p.1-u.1,p.2-u.2)).toFinset.image fun b => mkEdge p (p.1+b.1,p.2+b.2)
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
namespace FrontScriptsFacts
end FrontScriptsFacts
open FrontScriptsFacts
open RoomSource.Seed RoomSource.Frontier
def alongSlant (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2,(n:ℤ)-i)
def slantBit (n : ℕ) (i : ℤ) : Prop := pascal ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ))≠0
def columnJet (a : ℕ) (z : ℤ) (q : Point) : Prop :=
  a%2≠0 ∧ pascal ((a+1)/2) z≠0 ∧ ∃ s : ℤ, (s= -1 ∨ s=1) ∧
    pascal (a/2) (z-s)≠0 ∧ q=((a:ℤ)+1,z+s)
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room.Diamond
namespace DiamondFrontFacts
end DiamondFrontFacts
open DiamondFrontFacts
private theorem DiamondFrontFacts.pascalStep (t : ℕ) (y : ℤ) : pascal (t+1) y=pascal t (y-1)+pascal t (y+1) := rfl
theorem scaledAt (b m : ℕ) (z : ℤ) :
    pascal (m*2^b) ((2:ℤ)^b*z)=pascal m z := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.zero_mul]
    change (if (2:ℤ)^b*z=0 then 1 else 0)=(if z=0 then 1 else 0)
    have nz : (2:ℤ)^b≠0 := by positivity
    simp [nz]
  | succ m ih =>
    rw [Nat.succ_mul,RoomSource.Frontier.power_step pascal pascalStep]
    rw [show (2:ℤ)^b*z-2^b=(2:ℤ)^b*(z-1) by ring,show (2:ℤ)^b*z+2^b=(2:ℤ)^b*(z+1) by ring,ih,ih]
    rfl
end ToothpickGrowth.Room.Diamond
end
section
namespace ToothpickGrowth.Room.Primary
namespace PascalCellsFacts
end PascalCellsFacts
open PascalCellsFacts
def cell (p q : ℕ) : ZMod 2 := pascal (p+q) ((p:ℤ)-q)
private theorem PascalCellsFacts.parity (n : ℕ) (y : ℤ) (off : (y-(n:ℤ))%2≠0) : pascal n y=0 := by
  induction n generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0)=0
    exact if_neg (by rintro rfl; simp at off)
  | succ n ih =>
    change pascal n (y-1)+pascal n (y+1)=0
    push_cast at off
    rw [ih (y-1) (by omega),ih (y+1) (by omega),add_zero]
private theorem PascalCellsFacts.evenAt (n : ℕ) (y : ℤ) : pascal (2*n) (2*y)=pascal n y := by
  simpa only [pow_one,Nat.mul_comm n] using Diamond.scaledAt 1 n y
private theorem PascalCellsFacts.next (n : ℕ) (y : ℤ) : pascal (n+1) y=pascal n (y-1)+pascal n (y+1) := rfl
theorem evenEven (p q : ℕ) : cell (2*p) (2*q)=cell p q := by
  unfold cell
  rw [←Nat.mul_add]
  push_cast
  rw [←mul_sub,evenAt]
theorem oddEven (p q : ℕ) : cell (2*p+1) (2*q)=cell p q := by
  unfold cell
  rw [show 2*p+1+2*q=2*(p+q)+1 by omega,next]
  push_cast
  rw [show 2*(p:ℤ)+1-2*(q:ℤ)-1=2*((p:ℤ)-q) by ring,
    show 2*(p:ℤ)+1-2*(q:ℤ)+1=2*((p:ℤ)-q+1) by ring,evenAt,evenAt]
  rw [parity (p+q) ((p:ℤ)-q+1) (by push_cast; omega),add_zero]
theorem evenOdd (p q : ℕ) : cell (2*p) (2*q+1)=cell p q := by
  unfold cell
  rw [show 2*p+(2*q+1)=2*(p+q)+1 by omega,next]
  push_cast
  rw [show 2*(p:ℤ)-(2*(q:ℤ)+1)-1=2*((p:ℤ)-q-1) by ring,
    show 2*(p:ℤ)-(2*(q:ℤ)+1)+1=2*((p:ℤ)-q) by ring,evenAt,evenAt]
  rw [parity (p+q) ((p:ℤ)-q-1) (by push_cast; omega),zero_add]
theorem oddOdd (p q : ℕ) : cell (2*p+1) (2*q+1)=0 := by
  unfold cell
  rw [show 2*p+1+(2*q+1)=2*(p+q+1) by omega]
  push_cast
  rw [show 2*(p:ℤ)+1-(2*(q:ℤ)+1)=2*((p:ℤ)-q) by ring,evenAt,parity]
  push_cast; omega
theorem stripEven (p q : ℕ) : cell p (2*q)=cell (p/2) q := by
  rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e
  · conv_lhs => rw [e]
    apply evenEven
  · conv_lhs => rw [e]
    apply oddEven
theorem stripe (h m p : ℕ) : cell p ((2*m+1)*2^h)=
    if (p/2^h)%2=0 then cell (p/(2^h*2)) m else 0 := by
  induction h generalizing p with
  | zero =>
    simp only [pow_zero,Nat.mul_one,Nat.div_one,Nat.one_mul]
    rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e
    · rw [if_pos (by omega)]
      conv_lhs => rw [e]
      exact evenOdd _ _
    · rw [if_neg (by omega)]
      conv_lhs => rw [e]
      exact oddOdd _ _
  | succ h ih =>
    rw [pow_succ,show (2*m+1)*(2^h*2)=2*((2*m+1)*2^h) by ring,stripEven,ih]
    simp only [Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^h),show 2*(2^h*2)=2^h*2*2 by ring]
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace PascalBlocksFacts
end PascalBlocksFacts
open PascalBlocksFacts
private theorem PascalBlocksFacts.digitStep (p q : ℕ) :
    cell p q=if p%2=1 ∧ q%2=1 then 0 else cell (p/2) (q/2) := by
  rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e <;>
    rcases (show q=2*(q/2) ∨ q=2*(q/2)+1 by omega) with f|f
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply evenEven
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply evenOdd
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply oddEven
  · rw [if_pos (by omega)]; conv_lhs => rw [e,f]
    apply oddOdd
theorem tile (h u v i j : ℕ) (ib : i<2^h) (jb : j<2^h) :
    cell (u*2^h+i) (v*2^h+j)=cell u v*cell i j := by
  induction h generalizing i j with
  | zero =>
    have iz : i=0 := by simpa using ib
    have jz : j=0 := by simpa using jb
    simp only [iz,jz,pow_zero,Nat.mul_one,Nat.add_zero]
    change cell u v=cell u v*1
    rw [mul_one]
  | succ h ih =>
    let H := 2^h
    have e (a b : ℕ) : a*2^(h+1)+b=2*(a*H)+b := by rw [pow_succ]; dsimp [H]; ring
    have lo (a b : ℕ) : (a*2^(h+1)+b)%2=b%2 := by rw [e]; omega
    have hi (a b : ℕ) : (a*2^(h+1)+b)/2=a*H+b/2 := by rw [e]; omega
    have ii : i/2<2^h := by rw [pow_succ] at ib; omega
    have jj : j/2<2^h := by rw [pow_succ] at jb; omega
    rw [digitStep (u*2^(h+1)+i),digitStep i j,lo,lo,hi,hi]
    split
    · simp
    · exact ih (i/2) (j/2) ii jj
theorem rearRow (h u v i j : ℕ) (row : i+j+1=2^h) :
    cell (u*2^(h+1)+i) (v*2^(h+1)+j)=cell u v := by
  have hp : 0<2^h := by positivity
  have cast : ((2^h:ℕ):ℤ)=(2:ℤ)^h := by norm_cast
  have ri : i<2^(h+1) := by rw [pow_succ]; omega
  have rj : j<2^(h+1) := by rw [pow_succ]; omega
  rw [tile _ _ _ _ _ ri rj]
  have full : cell i j=1 := by
    change pascal (i+j) ((i:ℤ)-j)=1
    rw [show i+j=2^h-1 by omega,fullPascal,if_pos]
    unfold supported
    rw [←cast]
    omega
  rw [full,mul_one]
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace LipsFacts
end LipsFacts
open LipsFacts
structure Lip (p q : ℕ) where
  h : ℕ
  u : ℕ
  v : ℕ
  d : ℕ
  inner : 0<d ∧ d<2^h
  horizontal : p=(u*2)*2^h+d
  vertical : q=(v*2+1)*2^h
  seed : cell u v≠0
private theorem LipsFacts.rowData {h m p : ℕ} (lit : cell p ((2*m+1)*2^h)≠0) :
    (p/2^h)%2=0 ∧ cell (p/(2^h*2)) m≠0 := by
  rw [stripe] at lit
  split at lit
  · exact ⟨by assumption,lit⟩
  · contradiction
theorem locate {p q : ℕ} (pos : 0<p) (interior : 0<q) (lit : cell p q≠0)
    (prior : cell (p-1) q≠0) : Nonempty (Lip p q) := by
  let h := padicValNat 2 q
  let H := 2^h
  have hp : 0<H := by dsimp [H]; positivity
  let m := q.divMaxPow 2/2
  have odd := Nat.not_dvd_divMaxPow (p:=2) (n:=q) (by decide) interior.ne'
  have split : q=(2*m+1)*H := by
    rw [←Nat.divMaxPow_mul_pow_padicValNat 2 q]
    congr 1
    dsimp [m]
    omega
  obtain ⟨even,seed⟩ := rowData (split ▸ lit)
  obtain ⟨prev,_⟩ := rowData (split ▸ prior)
  change p/H%2=0 at even
  change (p-1)/H%2=0 at prev
  let u := p/H/2
  let d := p%H
  have divide : p=(u*2)*H+d := by
    have e : u*2=p/H := by dsimp [u]; omega
    rw [e,Nat.mul_comm (p/H) H]; exact (Nat.div_add_mod _ _).symm
  have strict : d<H := Nat.mod_lt _ hp
  have nonzero : 0<d := by
    by_contra! z
    have dz : d=0 := by omega
    have v := Nat.div_add_mod p H
    change H*(p/H)+d=p at v
    rw [dz,Nat.add_zero] at v
    have qpos : 0 < p/H := by
      apply Nat.pos_of_ne_zero
      intro g; rw [g,Nat.mul_zero] at v; omega
    have prevq : (p-1)/H=p/H-1 := by
      apply Nat.div_eq_of_lt_le
      · have offset := congrArg (fun a : ℕ => a*H) (Nat.sub_add_cancel (show 1≤p/H by omega))
        simp only [Nat.add_mul,Nat.one_mul] at offset
        rw [Nat.mul_comm (p/H) H,v] at offset
        omega
      · rw [Nat.sub_add_cancel (by omega),Nat.mul_comm (p/H) H,v]; omega
    rw [prevq] at prev; omega
  refine ⟨⟨h,u,m,d,⟨nonzero,strict⟩,divide,?_,?_⟩⟩
  · simpa only [Nat.mul_comm m 2] using split
  · change cell (p/H/2) m≠0
    rw [Nat.div_div_eq_div_mul]; exact seed
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace JetAddressFacts
end JetAddressFacts
open JetAddressFacts
open RoomSource.Seed
private theorem JetAddressFacts.span (r : ℕ) (y : ℤ) (live : pascal r y≠0) :
    -(r:ℤ)≤y ∧ y≤r ∧ (y-(r:ℤ))%2=0 := by
  induction r generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0)≠0 at live
    split at live
    · subst y; decide
    · contradiction
  | succ r ih =>
    change pascal r (y-1)+pascal r (y+1)≠0 at live
    push_cast
    by_cases left : pascal r (y-1)=0
    · rw [left,zero_add] at live
      have h := ih (y+1) live
      omega
    · have h := ih (y-1) left
      omega
theorem address {r : ℕ} {z : ℤ} (rp : 0<r) (live : pascal r z≠0)
    (prior : pascal (r-1) (z-1)≠0) :
    z=r ∨ ∃ p q, p+q=r ∧ (p:ℤ)-q=z ∧ Nonempty (Lip p q) := by
  have extent := span r z live
  have earlier := span (r-1) (z-1) prior
  by_cases wing : z=(r:ℤ)
  · exact Or.inl wing
  right
  let p := ((z+r)/2).toNat
  let q := (((r:ℤ)-z)/2).toNat
  have pe : (p:ℤ)=(z+r)/2 := Int.toNat_of_nonneg (by omega)
  have qe : (q:ℤ)=((r:ℤ)-z)/2 := Int.toNat_of_nonneg (by omega)
  have sum : p+q=r := by omega
  have diff : (p:ℤ)-q=z := by omega
  have lit : cell p q≠0 := by simpa only [cell,sum,diff] using live
  have pp : 0<p := by omega
  have qp : 0<q := by omega
  have came : cell (p-1) q≠0 := by
    change pascal (p-1+q) (((p-1:ℕ):ℤ)-q)≠0
    rwa [show p-1+q=r-1 by omega,show ((p-1:ℕ):ℤ)-q=z-1 by omega]
  exact ⟨p,q,sum,diff,locate pp qp lit came⟩
def Lip.half {p q : ℕ} (c : Lip p q) : ℕ := 2^c.h
def Lip.start {p q : ℕ} (c : Lip p q) : ℕ := (2*(c.u+c.v)+1)*c.half
def Lip.axisBase {p q : ℕ} (c : Lip p q) : Point :=
  (2*(c.start:ℤ)-1,((2*(c.u:ℤ)-2*(c.v:ℤ))-1)*c.half)
theorem starts {p q : ℕ} (c : Lip p q) : p+q=c.start+c.d := by
  have h := c.horizontal
  have v := c.vertical
  unfold Lip.start Lip.half
  nlinarith only [h,v]
theorem axialSource {p q : ℕ} (c : Lip p q) :
    ((2*((p:ℤ)+q),(p:ℤ)-q):Point) =
    (c.axisBase.1+2*c.d+1,c.axisBase.2+c.d) := by
  have h := c.horizontal
  have v := c.vertical
  zify at h v
  dsimp [Lip.axisBase,Lip.start,Lip.half]; push_cast at *
  apply Prod.ext <;> dsimp <;> nlinarith only [h,v]
theorem finishesBy {p q k : ℕ} (c : Lip p q) (before : p+q<2^k) :
    c.start+c.half≤2^k := by
  have sp := starts c
  have Hpos : 0<c.half := by dsimp [Lip.half]; positivity
  have width : c.half≤p+q := by
    have le := Nat.mul_le_mul_right c.half (show 1≤2*(c.u+c.v)+1 by omega)
    change p+q=(2*(c.u+c.v)+1)*c.half+c.d at sp
    omega
  have small : c.h<k := by
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt width before)
  have div : 2*c.half∣2^k := by
    change 2*2^c.h∣2^k
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  obtain ⟨s,hs⟩ := div
  have compare : c.u+c.v<s := by
    by_contra! opp
    have m := Nat.mul_le_mul_right (2*c.half) opp
    have loc : c.start=(c.u+c.v)*(2*c.half)+c.half := by dsimp [Lip.start]; ring
    rw [hs,Nat.mul_comm (2*c.half) s] at before
    omega
  have bound := Nat.mul_le_mul_right (2*c.half) (show c.u+c.v+1 ≤ s by omega)
  rw [hs,Nat.mul_comm (2*c.half) s]
  have e : c.start+c.half=(c.u+c.v+1)*(2*c.half) := by dsimp [Lip.start]; ring
  rwa [e]
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
def sideInside (M : ℤ) (p : Point) : Prop :=
  0<p.2 ∧ p.2<M ∧ 1-p.2%2<p.1 ∧ p.1≤2*p.2 ∧ p.1≤2*(M-p.2)
def sideVertex (M : ℤ) (p : Point) : Prop :=
  (0≤p.2 ∧ p.2≤M ∧ p.1=1-p.2%2) ∨
  (1≤p.1 ∧ p.1≤M+1 ∧ (p.2=(p.1-1)/2 ∨ p.2=M-(p.1-1)/2))
def sideDiagonal (M : ℤ) (a b : Point) : Prop :=
  (a.1=0 ∧ 0<a.2 ∧ a.2<M ∧ a.2%2=1 ∧ b.1=1 ∧ (b.2=a.2-1 ∨ b.2=a.2+1)) ∨
  (1≤a.1 ∧ a.1≤M ∧ b.1=a.1+1 ∧ a.1%2=0 ∧
    ((a.2=(a.1-1)/2 ∧ b.2=a.1/2) ∨ (a.2=M-(a.1-1)/2 ∧ b.2=M-a.1/2)))
theorem sideBarrier {M : ℤ} {p q : Point} (even : M%2=0) (inside : sideInside M q)
    (outside : ¬sideInside M p) (neighbor : Adjacent p q) :
    sideVertex M p ∨
      (p.1≠q.1 ∧ p.2≠q.2 ∧
        (sideDiagonal M (p.1,q.2) (q.1,p.2) ∨ sideDiagonal M (q.1,p.2) (p.1,q.2))) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨X,Y⟩ := q
  simp only [sideInside,sideVertex,sideDiagonal,Adjacent] at *
  by_cases back : x≤1-y%2
  · by_cases site : x=1-y%2
    · left; left; omega
    · right
      refine ⟨by omega,by omega,Or.inl (Or.inl ?_)⟩
      omega
  · by_cases roof : x>2*y
    · by_cases site : y=(x-1)/2
      · left; right; omega
      · right
        refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩
        omega
    · by_cases site : y=M-(x-1)/2
      · left; right; omega
      · right
        refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩
        omega
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace SideRowsFacts
end SideRowsFacts
open SideRowsFacts
open RoomSource.Seed RoomSource.Frontier
structure Seed where
  h : ℕ
  u : ℕ
  v : ℕ
  alive : cell u v≠0
def Seed.H (s : Seed) : ℕ := 2^s.h
def Seed.U (s : Seed) : ℕ := s.u*2^(s.h+1)
def Seed.V (s : Seed) : ℕ := s.v*2^(s.h+1)
def Seed.r (s : Seed) : ℕ := s.U+s.V+s.H
def Seed.y (s : Seed) : ℤ := (s.U:ℤ)-s.V-s.H
private theorem SideRowsFacts.reflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
theorem cellSwap (p q : ℕ) : cell p q=cell q p := by
  unfold cell; rw [Nat.add_comm p q,←reflect (q+p) ((q:ℤ)-p),neg_sub]
private theorem SideRowsFacts.coefficient (h d : ℕ) (under : d<2^h) : cell d (2^h)=1 := by
  have z := stripe h 0 d
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.div_eq_of_lt under,Nat.zero_mod,if_true] at z
  have hz : d/(2^h*2)=0 := Nat.div_eq_of_lt (by omega)
  rw [z,hz]; rfl
theorem lipRows (s : Seed) (d : ℕ) (inside : d<s.H) :
    pascal (s.r+d) (s.y+d)≠0 ∧ pascal (s.r+d) (s.y+2*s.H-d)≠0 := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have high : s.H<2^(s.h+1) := by dsimp [Seed.H] at *; rw [pow_succ]; omega
  have low := inside.trans high
  have a := tile (s.h+1) s.u s.v d s.H low high
  have b := tile (s.h+1) s.u s.v s.H d high low
  have bit : cell d s.H=1 := coefficient s.h d inside
  rw [bit,mul_one] at a
  rw [cellSwap s.H d,bit,mul_one] at b
  change cell (s.U+d) (s.V+s.H)=cell s.u s.v at a
  change cell (s.U+s.H) (s.V+d)=cell s.u s.v at b
  change pascal (s.U+d+(s.V+s.H)) (((s.U+d:ℕ):ℤ)-(s.V+s.H))=_ at a
  change pascal (s.U+s.H+(s.V+d)) (((s.U+s.H:ℕ):ℤ)-(s.V+d))=_ at b
  push_cast at a b
  have aT : s.U+d+(s.V+s.H)=s.r+d := by dsimp [Seed.r]; omega
  have bT : s.U+s.H+(s.V+d)=s.r+d := by dsimp [Seed.r]; omega
  have ay : (s.U:ℤ)+d-(s.V+s.H)=s.y+d := by dsimp [Seed.y]; omega
  have byy : (s.U:ℤ)+s.H-(s.V+d)=s.y+2*s.H-d := by dsimp [Seed.y]; omega
  rw [aT,ay] at a; rw [bT,byy] at b
  rw [a,b]; exact ⟨s.alive,s.alive⟩
theorem rearLives (s : Seed) (z : ℤ) (low : 0<z) (high : z<2*s.H) (odd : z%2=1) :
    pascal (s.r-1) (s.y+z)≠0 := by
  let i := ((z-1)/2).toNat
  let j := s.H-1-i
  have ie : (i:ℤ)=(z-1)/2 := Int.toNat_of_nonneg (by omega)
  have row : i+j+1=s.H := by dsimp [j]; omega
  have val := rearRow s.h s.u s.v i j row
  change cell (s.U+i) (s.V+j)=cell s.u s.v at val
  unfold cell at val
  push_cast at val
  have rt : s.U+i+(s.V+j)=s.r-1 := by dsimp [Seed.r]; omega
  have ry : (s.U:ℤ)+i-(s.V+j)=s.y+z := by dsimp [Seed.y]; omega
  rw [rt,ry] at val
  exact val ▸ s.alive
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace SideEdgesFacts
end SideEdgesFacts
open SideEdgesFacts
open RoomSource.Seed RoomSource.Frontier
def Seed.translate (s : Seed) (p : Point) : Point :=
  (2*(s.r:ℤ)-1+p.1,s.y+p.2)
private theorem SideEdgesFacts.movingDiagonal {n : ℕ} {z w : ℤ} (np : 0<n) (odd : n%2=1)
    (lit : pascal (n/2) z≠0) (adj : w=z-1 ∨ w=z+1) :
    mkEdge ((n:ℤ),z) ((n:ℤ)+1,w)∈structureAt (n+1) := by
  have leaf := (columnLeaf_iff_bit (fun _ h => column_neighbors h) np z).mpr lit
  have inc := outgoing_column_added (n:=n) (z:=z) (y:=w) leaf (by simp [odd,adj])
  rw [structure_next np]; exact Finset.mem_union_right _ inc
theorem sideDiagonalPlaced (s : Seed) {a b : Point} (segment : sideDiagonal (2*s.H) a b) :
    ∃ n : ℕ, (n:ℤ)=(s.translate b).1 ∧
       mkEdge (s.translate a) (s.translate b)∈structureAt n := by
  obtain ⟨x,y⟩ := a
  obtain ⟨X,Y⟩ := b
  have Hpos : 0<s.H := by dsimp [Seed.H]; positivity
  have rpos : 0<s.r := by dsimp [Seed.r]; omega
  have q (n : ℕ) (nx : (n:ℤ)=2*s.r-1+x) (delta : X=x+1) (np : 0<n)
      (odd : n%2=1) (lit : pascal (n/2) (s.y+y)≠0) (vert : Y=y-1 ∨ Y=y+1) :
      ∃ n : ℕ, (n:ℤ)=(s.translate (X,Y)).1 ∧
        mkEdge (s.translate (x,y)) (s.translate (X,Y))∈structureAt n := by
    refine ⟨n+1,by dsimp [Seed.translate]; omega,?_⟩
    have edge := movingDiagonal (z:=s.y+y) (w:=s.y+Y) np odd lit (by omega)
    dsimp [Seed.translate]
    rwa [←nx,show 2*(s.r:ℤ)-1+X=(n:ℤ)+1 by omega]
  rcases segment with ⟨zero,low,high,odd,one,vert⟩|⟨low,high,next,ev,roof⟩
  · change x=0 at zero; change X=1 at one
    change 0<y at low; change y<2*(s.H:ℤ) at high; change y%2=1 at odd
    let n := 2*s.r-1
    apply q n (by dsimp [n]; omega) (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega) _ vert
    rw [show n/2=s.r-1 by dsimp [n]; omega]
    exact rearLives _ _ low high odd
  · change 1≤x at low; change x≤2*(s.H:ℤ) at high; change X=x+1 at next; change x%2=0 at ev
    let d := (x/2-1).toNat
    have de : (d:ℤ)=x/2-1 := Int.toNat_of_nonneg (by omega)
    have under : d<s.H := by omega
    let n := 2*(s.r+d)+1
    have nclock : (n:ℤ)=2*s.r-1+x := by dsimp [n]; omega
    have lr := lipRows s d under
    apply q n nclock next (by dsimp [n]; omega) (by dsimp [n]; omega)
    · rw [show n/2=s.r+d by dsimp [n]; omega]
      rcases roof with ⟨lo,hi⟩|⟨lo,hi⟩
      · change y=(x-1)/2 at lo
        rw [show s.y+y=s.y+d by omega]; exact lr.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo
        rw [show s.y+y=s.y+2*s.H-d by omega]; exact lr.2
    · rcases roof with ⟨lo,top⟩|⟨lo,top⟩
      · change y=(x-1)/2 at lo; change Y=x/2 at top; omega
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo; change Y=2*(s.H:ℤ)-x/2 at top; omega
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
theorem sideOtherCorners {M : ℤ} {p q : Point} (even : M%2=0) (inside : sideInside M q)
    (adj : Adjacent p q) (xx : p.1≠q.1) (yy : p.2≠q.2) :
    sideInside M (p.1,q.2) ∨ sideInside M (q.1,p.2) ∨
      sideDiagonal M (p.1,q.2) (q.1,p.2) ∨ sideDiagonal M (q.1,p.2) (p.1,q.2) := by
  by_contra! h
  obtain ⟨l,r,f,b⟩ := h
  have non : ¬sideInside M p := by
    rintro ⟨_,_,_,_,_⟩
    simp only [sideInside] at l r inside
    unfold Adjacent at adj
    omega
  have off : ¬sideVertex M p := by
    intro old
    simp only [sideInside,sideVertex] at old l r inside
    unfold Adjacent at adj
    omega
  rcases (sideBarrier even inside non adj).resolve_left off with ⟨_,_,p|p⟩
  · exact f p
  · exact b p
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.CensusBits
def bit (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0
theorem single {α : Type} [DecidableEq α] (a : α) (P : α → Prop) [DecidablePred P] :
    bit ((({a}:Finset α).filter P).card=1) = bit (P a) := by
  by_cases ha : P a <;> simp [bit,Finset.filter_singleton,ha]
theorem two {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] (J : Prop) [Decidable J] :
    bit (((({a,b}:Finset α).filter P) ∪ (if J then {b} else ∅)).card=1) =
      bit (P a) + (if J then 1 else bit (P b)) := by
  by_cases j : J <;> by_cases ha : P a <;> by_cases hb : P b <;>
    simp [bit,Finset.filter_insert,Finset.filter_singleton,j,ha,hb,ab,Ne.symm ab] <;> decide
theorem plain {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] :
    bit ((({a,b}:Finset α).filter P).card=1)=bit (P a)+bit (P b) := by
  simpa using two a b ab P False
end ToothpickGrowth.Room.Frozen.CensusBits
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
def obInside (H : ℤ) (p : Point) : Prop :=
  H<p.1+p.2 ∧ 2*(p.2-H)<p.1 ∧ 2*(p.1-H)<p.2
def obRim (H : ℤ) (p : Point) : Prop :=
  0≤p.1 ∧ p.1≤2*H ∧ p.2=H+(p.1+1)/2
def obVertex (H : ℤ) (p : Point) : Prop :=
  (0≤p.1 ∧ 0≤p.2 ∧ (p.1+p.2=H-1 ∨ p.1+p.2=H)) ∨ obRim H p ∨ obRim H p.swap
def roofDiagonal (H : ℤ) (a b : Point) : Prop :=
  0≤a.1 ∧ a.1<2*H ∧ a.1%2=0 ∧ a.2=H+a.1/2 ∧ b.1=a.1+1 ∧ b.2=a.2+1
def obDiagonal (H : ℤ) (a b : Point) : Prop :=
  roofDiagonal H a b ∨ roofDiagonal H a.swap b.swap
theorem obBarrier {H : ℤ} {p q : Point} (hp : 0<H) (inside : obInside H q)
    (outside : ¬obInside H p) (neighbor : Adjacent p q) :
    obVertex H p ∨
      (p.1≠q.1 ∧ p.2≠q.2 ∧
        (obDiagonal H (p.1,q.2) (q.1,p.2) ∨ obDiagonal H (q.1,p.2) (p.1,q.2))) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  simp only [obInside,obVertex,obRim,obDiagonal,roofDiagonal,Adjacent,Prod.swap] at *
  by_cases back : x+y≤H
  · left; omega
  · by_cases upper : x≤2*(y-H)
    · by_cases on : y=H+(x+1)/2
      · left; omega
      · right; refine ⟨by omega,by omega,Or.inl (Or.inl ?_)⟩; omega
    · by_cases on : x=H+(y+1)/2
      · left; omega
      · right; refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩; omega
def Seed.obTranslate (s : Seed) (p : Point) : Point :=
  (2*(s.U:ℤ)+s.V+s.H-1+p.1,(s.U:ℤ)+2*s.V+s.H-1+p.2)
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
def height (n : ℕ) : ℤ := (n:ℤ)+(n:ℤ)/2
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace RoomAddressesFacts
end RoomAddressesFacts
open RoomAddressesFacts
open RoomSource.Seed RoomSource.Frontier
def Lip.toSeed {p q : ℕ} (c : Lip p q) : Seed := ⟨c.h,c.u,c.v,c.seed⟩
private theorem RoomAddressesFacts.seedStart {p q : ℕ} (c : Lip p q) : c.toSeed.r=c.start := by
  dsimp [Seed.r,Seed.U,Seed.V,Seed.H,Lip.toSeed,Lip.start,Lip.half]
  rw [pow_succ]; ring
private theorem RoomAddressesFacts.seedAxis {p q : ℕ} (c : Lip p q) : c.toSeed.translate (0,0)=c.axisBase := by
  simp only [Seed.translate,seedStart,Prod.mk_zero_zero,Int.add_zero,Lip.axisBase]
  dsimp [Seed.y,Seed.U,Seed.V,Seed.H,Lip.toSeed,Lip.half]
  push_cast; rw [pow_succ]; congr 1 <;> ring
def Seed.swap (s : Seed) : Seed := ⟨s.h,s.v,s.u,cellSwap _ _ ▸ s.alive⟩
private theorem RoomAddressesFacts.swapClock (s : Seed) : s.swap.r=s.r := by
  change s.V+s.U+s.H=s.U+s.V+s.H; omega
private theorem RoomAddressesFacts.swapAxis (s : Seed) (w : Point) :
    s.swap.translate (w.1,2*s.H-w.2)=flipY (s.translate w) := by
  simp only [Seed.translate,swapClock,flipY]
  change (_,((s.V:ℤ)-s.U-s.H)+(2*s.H-w.2))=(_, -(((s.U:ℤ)-s.V-s.H)+w.2))
  congr 1 <;> ring
def InSide (k : ℕ) (z : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, sideInside (2*s.H) w ∧ s.translate w=z
private theorem RoomAddressesFacts.mirrorSide {k : ℕ} {z : Point} (hit : InSide k z) : InSide k (flipY z) := by
  obtain ⟨s,size,ends,w,inside,rfl⟩ := hit
  refine ⟨s.swap,size,by rwa [swapClock],(w.1,2*s.H-w.2),?_,swapAxis s w⟩
  change sideInside (2*(s.H:ℤ)) (w.1,2*s.H-w.2)
  dsimp [sideInside] at inside ⊢; omega
private theorem RoomAddressesFacts.axisPositive {k r : ℕ} {z : ℤ} (rp : 0<r) (early : r<2^k)
    (lit : pascal r z≠0) (prior : pascal (r-1) (z-1)≠0) :
    z=r ∨ InSide k (2*(r:ℤ),z+1) := by
  rcases address rp lit prior with wing|⟨p,q,t,y,⟨c⟩⟩
  · exact Or.inl wing
  right
  have d := c.inner
  change 0<c.d ∧ c.d<c.half at d
  have finish := finishesBy c (t ▸ early)
  have front := axialSource c
  have base := seedAxis c
  have xx := congrArg Prod.fst front
  have yy := congrArg Prod.snd front
  have bx := congrArg Prod.fst base
  have byy := congrArg Prod.snd base
  dsimp only [Seed.translate,Int.add_zero] at bx byy
  dsimp only at xx yy
  refine ⟨c.toSeed,by change 2≤c.half; omega,by rw [seedStart]; exact finish,
    (2*(c.d:ℤ)+1,(c.d:ℤ)+1),?_,?_⟩
  · change sideInside (2*(c.half:ℤ)) _; dsimp [sideInside]; omega
  · dsimp [Seed.translate]; apply Prod.ext <;> dsimp <;> omega
private theorem RoomAddressesFacts.pascalReflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
theorem axialDepartureRoom {a k : ℕ} {z : ℤ} {w : Point} (early : (a+1)/2<2^k)
    (oct : Oct w) (lag : w.1+w.2<height (a+2)) (jet : columnJet a z w) : InSide k w := by
  obtain ⟨odd,lit,b,unit,prior,rfl⟩ := jet
  let r := (a+1)/2
  have half : a/2=r-1 := by dsimp [r]; omega
  have rp : 0<r := by dsimp [r]; omega
  have clock : (a:ℤ)+1=2*(r:ℤ) := by dsimp [r]; omega
  rw [half] at prior
  change pascal r z≠0 at lit
  rcases unit with rfl|rfl
  · have h := axisPositive (k:=k) (z:= -z) rp early (by rwa [pascalReflect]) (by
      rwa [show -z-1= -(z- -1) by ring,pascalReflect])
    rcases h with wing|inside
    · dsimp [Oct] at oct; omega
    · have m := mirrorSide inside
      convert m using 1 <;> dsimp [flipY] <;> congr 1 <;> omega
  · rcases axisPositive rp early lit prior with wing|inside
    · dsimp [height] at lag; omega
    · rwa [clock]
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed
structure Script where
  walls : Finset Edge
  jetsAt : ℕ → Finset Edge
  seeds : Finset (Point × Point) := ∅
  allowed : Point → Bool := fun _ => true
  allowsEdge : Edge → Bool := fun _ => true
structure State where
  edges : Finset Edge
  live : Finset (Point × Point)
deriving DecidableEq
def initial (s : Script) : State := ⟨s.walls,s.seeds⟩
def offers (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  z.live.biUnion (fun pair => branches pair.1 pair.2) ∪ s.jetsAt tick
def free (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  (offers s tick z).filter fun e =>
    s.allowsEdge e ∧ e∉z.edges ∧ ¬(isDiag e=true ∧ oppDiag e∈z.edges)
def accepted (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  let candidates := free s tick z
  candidates.filter fun e => ¬(isDiag e=true ∧ oppDiag e∈candidates)
def arrivals (s : Script) (earlier added : Finset Edge) : Finset (Point × Point) :=
  let sites := (vertices added \ vertices earlier).filter fun p =>
    s.allowed p ∧ (neighbors added p).card=1
  sites.biUnion fun p => (neighbors added p).image fun u => (p,u)
def advance (s : Script) (tick : ℕ) (z : State) : State :=
  let add := accepted s tick z
  ⟨z.edges∪add,arrivals s z.edges add⟩
def run (s : Script) : ℕ → State
  | 0 => initial s
  | t+1 => advance s (t+1) (run s t)
def axialRear (H : ℕ) : Finset Edge :=
  (Finset.range H).biUnion fun i =>
    let y : ℤ := 2*(i:ℤ)+1
    {mkEdge (0,y) (1,y-1),mkEdge (0,y) (1,y+1)}
def sideLip (H : ℕ) (upper : Bool) (i : ℕ) : Point :=
  ((i:ℤ)+1,if upper then 2*(H:ℤ)-(i:ℤ)/2 else (i:ℤ)/2)
def axialRoofs (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).biUnion fun i =>
    {mkEdge (sideLip H false i) (sideLip H false (i+1)),
     mkEdge (sideLip H true i) (sideLip H true (i+1))}
def axialJets (H t : ℕ) : Finset (Point × Point) :=
  if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let d : ℤ := (t:ℤ)/2-1
    let x : ℤ := (t:ℤ)-1
    {((x,d),(x,d+1)),((x,2*(H:ℤ)-d),(x,2*(H:ℤ)-d-1))}
  else ∅
def obRear (H : ℕ) : Finset Edge :=
  (Finset.range H).biUnion fun i =>
    let q : Point := ((i:ℤ),(H:ℤ)-1-i)
    {mkEdge q (q.1+1,q.2),mkEdge q (q.1,q.2+1)}
def obLip (H i : ℕ) : Point := (i,(H:ℤ)+((i:ℤ)+1)/2)
def obRoofs (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).biUnion fun i =>
    let p := obLip H i
    let q := obLip H (i+1)
    {mkEdge p q,mkEdge p.swap q.swap}
def obJets (H t : ℕ) : Finset (Point × Point) :=
  if 3≤t ∧ t≤2*H ∧ t%2=1 then
    let p : Point := obLip H (t-1)
    let q : Point := (p.1+1,p.2-1)
    {(p,q),(p.swap,q.swap)}
  else ∅
def unoriented (J : Finset (Point × Point)) : Finset Edge :=
  J.image fun pair => mkEdge pair.1 pair.2
def axial (H : ℕ) : Script where
  walls := axialRear H ∪ axialRoofs H
  jetsAt t := unoriented (axialJets H t)
def oblique (H : ℕ) : Script where
  walls := obRear H ∪ obRoofs H
  jetsAt t := unoriented (obJets H t)
theorem memArrivals {s : Script} {earlier added : Finset Edge} {p u : Point} :
    (p,u)∈arrivals s earlier added ↔
      p∉vertices earlier ∧ s.allowed p=true ∧ (neighbors added p).card=1 ∧
        u∈neighbors added p := by
  simp only [arrivals,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨v,⟨⟨_,old⟩,ok,one⟩,w,mem,rfl,rfl⟩
    exact ⟨old,ok,one,mem⟩
  · rintro ⟨old,ok,one,mem⟩
    exact ⟨p,⟨⟨(RoomSource.Frontier.vertex_iff _ _).mpr ⟨u,mem⟩,old⟩,ok,one⟩,u,mem,rfl,rfl⟩
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialEnvelopeFacts
end AxialEnvelopeFacts
open AxialEnvelopeFacts
open RoomSource.Seed RoomSource.Frontier
def insideCap (c : ℤ) (p : Point) : Bool := decide (p.1+p.2<c)
def oneJet (h t : ℕ) (c : ℤ) : Finset Edge :=
  if 4≤t ∧ t≤2*h ∧ t%2=0 ∧ (t:ℤ)-1+((t:ℤ)/2-1)<c then
    {mkEdge ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)}
  else ∅
def oneRoof (h : ℕ) : Finset Edge :=
  (Finset.range (2*h)).image fun i => mkEdge (sideLip h false i) (sideLip h false (i+1))
def oneSide (h : ℕ) (c : ℤ) : Script where
  walls := axialRear h ∪ oneRoof h
  jetsAt t := oneJet h t c
  allowed := insideCap c
def heading (t : ℕ) (x y : ℤ) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧
  if t%2=0 then (x=0 ∧ y≠0) ∨ (x≠0 ∧ y=0) else x≠0 ∧ y≠0
def siteBound (t : ℕ) (p : Point) : Prop :=
  p.1≤(t:ℤ)-1 ∧ p.2≤(t:ℤ)-2 ∧ p.1+p.2≤(t:ℤ)+((t:ℤ)+1)/2-1
def segmentBound (t : ℕ) (e : Edge) : Prop :=
  siteBound t e.1 ∧ siteBound t e.2 ∧
    heading t (e.1.1-e.2.1) (e.1.2-e.2.2)
theorem reverseHeading {t x y} (hg : heading t x y) : heading t (-x) (-y) := by
  unfold heading at *
  by_cases ev : t%2=0 <;> simp [ev] at hg ⊢ <;> omega
private theorem AxialEnvelopeFacts.pairBound {t : ℕ} {p q : Point} (hp : siteBound t p) (hq : siteBound t q)
    (hd : heading t (q.1-p.1) (q.2-p.2)) : segmentBound t (mkEdge p q) := by
  rcases mk_cases p q with eq|eq <;> rw [eq]
  · exact ⟨hp,hq,by simpa [neg_sub] using reverseHeading hd⟩
  · exact ⟨hq,hp,hd⟩
private theorem AxialEnvelopeFacts.monotoneBound {t p} (hp : siteBound t p) : siteBound (t+1) p := by
  unfold siteBound at *; push_cast; omega
theorem nextDirection {t x y b} (h : heading t x y) (turn : b∈branchDirs (x,y)) :
    heading (t+1) b.1 b.2 := by
  rcases b with ⟨a,c⟩
  unfold heading at *
  by_cases even : t%2=0
  · have odd : (t+1)%2≠0 := by omega
    rw [if_pos even] at h; rw [if_neg odd]
    rcases h with ⟨hx,hX,hy,hY,⟨rfl,nov⟩|⟨nov,rfl⟩⟩ <;>
      simp [branchDirs,nov] at turn <;> rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  · have odd : (t+1)%2=0 := by omega
    rw [if_neg even] at h; rw [if_pos odd]
    obtain ⟨hx,hX,hy,hY,nx,ny⟩:=h
    simp [branchDirs,nx,ny] at turn
    rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
private theorem AxialEnvelopeFacts.targetBound {t p} (hp : siteBound t p) {b : Point}
    (hd : heading (t+1) b.1 b.2) : siteBound (t+1) (p+b) := by
  unfold siteBound at *
  unfold heading at hd
  rcases p with ⟨x,y⟩; rcases b with ⟨a,c⟩
  dsimp at hp hd ⊢
  split at hd <;> omega
private theorem AxialEnvelopeFacts.jetBound {h t c e} (jet : e∈oneJet h (t+1) c) : segmentBound (t+1) e := by
  unfold oneJet at jet
  split at jet
  · rename_i ok
    simp only [Finset.mem_singleton] at jet
    subst e
    apply pairBound <;> simp [siteBound,heading,ok.2.2.1] <;> omega
  · simp at jet
def TipBound (t : ℕ) (p u : Point) : Prop :=
  siteBound t p ∧ heading t (p.1-u.1) (p.2-u.2)
theorem currentEdges {h c t z} (tips : ∀ p u, (p,u)∈z.live → TipBound t p u)
    {e} (he : e∈accepted (oneSide h c) (t+1) z) : segmentBound (t+1) e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp he
  obtain ⟨sup,_⟩:=Finset.mem_filter.mp hf
  rcases Finset.mem_union.mp sup with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=Finset.mem_biUnion.mp seed
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp branch
    obtain ⟨bound,old⟩:=tips p u mem
    have hd:=nextDirection old (List.mem_toFinset.mp hb)
    apply pairBound (monotoneBound bound) (targetBound bound hd)
    simpa using hd
  · exact jetBound jet
theorem allTips (h : ℕ) (c : ℤ) (t : ℕ) :
    ∀ p u, (p,u)∈(run (oneSide h c) t).live → TipBound t p u := by
  induction t with
  | zero => simp [run,initial,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨_,_,_,nbr⟩:=memArrivals.mp rec
    obtain ⟨e,mem,ep⟩:=(neighbor_iff _ _ _).mp nbr
    obtain ⟨a,b,hd⟩:=currentEdges ih mem
    rcases ep with ⟨hp,hu⟩|⟨hu,hp⟩
    · exact ⟨hp ▸ a,by simpa [hp,hu] using hd⟩
    · exact ⟨hp ▸ b,by simpa [hp,hu,neg_sub] using reverseHeading hd⟩
theorem allDynamic (h : ℕ) (c : ℤ) (t : ℕ) {e} (he : e∈(run (oneSide h c) t).edges)
    (notWall : e∉(oneSide h c).walls) : siteBound t e.1 ∧ siteBound t e.2 := by
  induction t with
  | zero => exact False.elim (notWall he)
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|new
    · obtain ⟨a,b⟩:=ih old; exact ⟨monotoneBound a,monotoneBound b⟩
    · obtain ⟨a,b,_⟩:=currentEdges (allTips h c t) new; exact ⟨a,b⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialColorsFacts
end AxialColorsFacts
open AxialColorsFacts
open RoomSource.Seed RoomSource.Frontier
def color (t : ℕ) (p : Point) : Prop :=
  (p.1+p.2)%2=(((t:ℤ)/2)+1)%2
theorem bothVertices {F : Finset Edge} {p q} (he : mkEdge p q∈F) :
    p∈vertices F ∧ q∈vertices F := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨_,he,?_⟩ <;>
    rcases mk_cases p q with eq|eq <;> simp [eq]
theorem wallsRemain (s : Script) (t : ℕ) : s.walls⊆(run s t).edges := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans Finset.subset_union_left
theorem liveOld {s : Script} (empty : s.seeds=∅) {t : ℕ} {p u}
    (hl : (p,u)∈(run s t).live) : p∈vertices (run s t).edges := by
  cases t with
  | zero => simp [run,initial,empty] at hl
  | succ t =>
    obtain ⟨_,_,_,nbr⟩:=memArrivals.mp hl
    apply (vertex_iff _ _).mpr
    obtain ⟨ed,he,ep⟩:=(neighbor_iff _ _ _).mp nbr
    exact ⟨u,(neighbor_iff _ _ _).mpr ⟨ed,Finset.mem_union_right _ he,ep⟩⟩
theorem jetSource {h t : ℕ} (start : 4≤t) (end_ : t≤2*h) :
    ((t:ℤ)-1,(t:ℤ)/2-1)∈vertices (oneSide h c).walls := by
  have he : mkEdge (sideLip h false (t-2)) (sideLip h false ((t-2)+1))∈oneRoof h :=
    Finset.mem_image.mpr ⟨t-2,Finset.mem_range.mpr (by omega),rfl⟩
  have ev:= (bothVertices (F:=(oneSide h c).walls) (Finset.mem_union_right _ he)).1
  have hp : sideLip h false (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
    apply Prod.ext <;> dsimp [sideLip] <;> omega
  rwa [hp] at ev
private theorem AxialColorsFacts.colorStep {t : ℕ} {p b : Point} (old : color t p)
    (hd : heading (t+1) b.1 b.2) : color (t+1) (p+b) := by
  rcases p with ⟨x,y⟩; rcases b with ⟨a,c⟩
  unfold color at *; unfold heading at hd
  dsimp at hd old ⊢
  split at hd <;> omega
theorem offerOrigin {h : ℕ} {c : ℤ} {t : ℕ}
    (colors : ∀ p u, (p,u)∈(run (oneSide h c) t).live → color t p)
    {e} (he : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    ∃ p q, e=mkEdge p q ∧ p∈vertices (run (oneSide h c) t).edges ∧
      (p.2≤(t:ℤ)-2 ∧ p.1+p.2≤(t:ℤ)+((t:ℤ)+1)/2-1) ∧
      color t p ∧ color (t+1) q ∧ heading (t+1) (q.1-p.1) (q.2-p.2) := by
  rcases Finset.mem_union.mp he with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=Finset.mem_biUnion.mp seed
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp branch
    have old:=colors _ _ mem
    have dir:=(allTips h c t _ _ mem).2
    have next := nextDirection dir (List.mem_toFinset.mp hb)
    exact ⟨p,p+b,rfl,liveOld (s:=oneSide h c) rfl mem,(allTips h c t _ _ mem).1.2,old,colorStep old next,by simpa using next⟩
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    · rename_i ok
      simp only [Finset.mem_singleton] at jet
      refine ⟨_,_,jet,?_,?_,?_,?_,?_⟩
      · have hv := (vertex_iff _ _).mp (jetSource (c:=c) ok.1 ok.2.1)
        obtain ⟨z,hit⟩:=hv
        obtain ⟨ed,mem,ep⟩:=(neighbor_iff _ _ _).mp hit
        exact (vertex_iff _ _).mpr ⟨z,(neighbor_iff _ _ _).mpr ⟨ed,wallsRemain _ _ mem,ep⟩⟩
      · dsimp; omega
      · simp [color]; omega
      · simp [color]; omega
      · simp [heading,ok.2.2.1]
    · simp at jet
theorem liveColor (h : ℕ) (c : ℤ) (t : ℕ) :
    ∀ p u, (p,u)∈(run (oneSide h c) t).live → color t p := by
  induction t with
  | zero => simp [run,initial,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp rec
    obtain ⟨e,mem,ep⟩:=(neighbor_iff _ _ _).mp nbr
    obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    obtain ⟨v,w,rfl,old,_,_,new,_⟩:=offerOrigin ih raw
    have ends : v=p ∨ w=p := by
      rcases mk_cases v w with eq|eq <;> rw [eq] at ep <;> dsimp at ep <;> tauto
    rcases ends with same|same
    · exact False.elim (absent (same ▸ old))
    · exact same ▸ new
theorem noCross {h c t e} (dia : isDiag e=true)
    (raw : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    oppDiag e∉offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  intro other
  obtain ⟨p,q,eq,_,_,cp,_,dir⟩:=offerOrigin (liveColor h c t) raw
  obtain ⟨a,b,eq',_,_,ca,_,_⟩:=offerOrigin (liveColor h c t) other
  subst e
  rw [diag_mk] at dia
  rw [opp_mk] at eq'
  rcases in_mk_edge eq' with ⟨ha,_⟩|⟨_,ha⟩ <;> subst a <;>
    unfold color at cp ca <;> unfold heading at dir <;> simp at dia <;> dsimp at ca <;> omega
theorem accepted_eq_free (h : ℕ) (c : ℤ) (t : ℕ) :
    accepted (oneSide h c) (t+1) (run (oneSide h c) t)=free (oneSide h c) (t+1) (run (oneSide h c) t) := by
  ext e
  simp only [accepted,Finset.mem_filter,and_iff_left_iff_imp]
  intro mem bad
  exact noCross bad.1 (Finset.mem_filter.mp mem).1 (Finset.mem_filter.mp bad.2).1
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthGasketFacts
end NorthGasketFacts
open NorthGasketFacts
open RoomSource.Seed RoomSource.Frontier
def onLip (p : Point) : Prop := p.2=(p.1-1)/2
private theorem NorthGasketFacts.unordered {P : Point → Point → Prop} (symm : ∀ p q, P p q → P q p)
    (p q : Point) (h : P p q) : P (mkEdge p q).1 (mkEdge p q).2 := by
  rcases mk_cases p q with eq|eq <;> rw [eq]
  · exact h
  · exact symm p q h
private theorem NorthGasketFacts.wallShape {h : ℕ} {c : ℤ} {e} (wall : e∈(oneSide h c).walls) :
    (e.1.1≤1 ∧ e.2.1≤1) ∨ (onLip e.1 ∧ onLip e.2) := by
  rcases Finset.mem_union.mp wall with back|roof
  · left
    obtain ⟨i,_,mem⟩:=Finset.mem_biUnion.mp back
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;>
      apply unordered (P:=fun p q => p.1≤1 ∧ q.1≤1) (fun _ _ h => h.symm) <;> norm_num
  · right
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp roof
    apply unordered (P:=fun p q => onLip p ∧ onLip q) (fun _ _ h => h.symm)
    simp [onLip,sideLip]
theorem oldSegment {h t : ℕ} {c : ℤ} {p q : Point} (old : mkEdge p q∈(run (oneSide h c) t).edges) :
    (p.1≤1 ∧ q.1≤1) ∨ (onLip p ∧ onLip q) ∨ (siteBound t p ∧ siteBound t q) := by
  by_cases wall : mkEdge p q∈(oneSide h c).walls
  · have w:=wallShape wall
    rcases mk_cases p q with eq|eq <;> rw [eq] at w <;> dsimp at w <;> tauto
  · have w:=allDynamic h c t old wall
    rcases mk_cases p q with eq|eq <;> rw [eq] at w <;> dsimp at w <;> tauto
theorem topVacant {h t : ℕ} {c : ℤ} {p : Point} (tall : (t:ℤ)-2<p.2) (east : 1<p.1) (roof : (p.1-1)/2<p.2) :
    p∉vertices (run (oneSide h c) t).edges := by
  intro old
  obtain ⟨u,hn⟩:=(vertex_iff _ _).mp old
  obtain ⟨e,he,ends⟩:=(neighbor_iff _ _ _).mp hn
  by_cases wall : e∈(oneSide h c).walls
  · have w:=wallShape wall
    unfold onLip at w
    rcases ends with ⟨hp,_⟩|⟨_,hp⟩ <;> rw [hp] at w <;> omega
  · have w:=allDynamic h c t he wall
    unfold siteBound at w
    rcases ends with ⟨hp,_⟩|⟨_,hp⟩ <;> rw [hp] at w <;> omega
theorem northAccepted {h t : ℕ} {c : ℤ} (age : 4≤t) {p q : Point} (prev : p.2=(t:ℤ)-2)
    (next : q.2=(t:ℤ)-1) (right : 1<q.1) (past : p.1≤(t:ℤ)+1) (width : q.1≤(t:ℤ)+1) :
    mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ↔
    mkEdge p q∈offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  have fresh : mkEdge p q∉(run (oneSide h c) t).edges := by
    intro he
    have alt:=oldSegment he
    unfold onLip siteBound at alt; omega
  have clear : oppDiag (mkEdge p q)∉(run (oneSide h c) t).edges := by
    rw [opp_mk]
    intro he
    have alt:=oldSegment he
    unfold onLip siteBound at alt; dsimp at alt; omega
  constructor
  · exact fun he => (Finset.mem_filter.mp he).1
  · exact fun raw => Finset.mem_filter.mpr ⟨raw,rfl,fresh,fun hx => clear hx.2⟩
theorem oldEnd {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) (t+1)).live) :
    u.2≤(t:ℤ)-2 ∧ u.1+u.2≤(t:ℤ)+((t:ℤ)+1)/2-1 := by
  obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp hl
  obtain ⟨e,mem,ends⟩:=(neighbor_iff _ _ _).mp nbr
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨v,w,rfl,old,bound,_,_,_⟩:=offerOrigin (liveColor h c t) raw
  have choice : (v=p ∧ w=u) ∨ (v=u ∧ w=p) := by
    rcases mk_cases v w with eq|eq <;> rw [eq] at ends <;> dsimp at ends <;> tauto
  rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (absent old)
  · exact bound
theorem topDirection {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) t).live)
    (top : p.2=(t:ℤ)-2) : p.2-u.2=1 := by
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    have prior:=(oldEnd hl).1
    have hd:=(allTips h c (t+1) _ _ hl).2
    unfold heading at hd; omega
def northSteps (t : ℕ) : Finset Point :=
  if t%2=0 then {(1,1),(-1,1)} else {(0,1)}
theorem northTurns {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) t).live)
    (top : p.2=(t:ℤ)-2) {b : Point} (vertical : b.2=1) :
    b∈branchDirs (p.1-u.1,p.2-u.2) ↔ b∈northSteps t := by
  have vert := topDirection hl top
  have dir := (allTips h c t p u hl).2
  unfold heading at dir
  rcases b with ⟨a,z⟩; change z=1 at vertical; subst z
  by_cases ev : t%2=0
  · have xx : p.1-u.1=0 := by rw [if_pos ev] at dir; omega
    simp [branchDirs,vert,xx,northSteps,ev]
  · have xx : p.1-u.1≠0 := by rw [if_neg ev] at dir; omega
    simp [branchDirs,vert,xx,northSteps,ev]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthWaveFacts
end NorthWaveFacts
open NorthWaveFacts
open RoomSource.Seed RoomSource.Frontier
def points (z : State) : Finset Point := z.live.image Prod.fst
theorem point_mem {z : State} {p : Point} : p∈points z ↔ ∃u,(p,u)∈z.live := by
  simp only [points,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hit,rfl⟩; exact ⟨b,hit⟩
  · rintro ⟨u,hit⟩; exact ⟨(p,u),hit,rfl⟩
private theorem NorthWaveFacts.canonicalBatch {h t : ℕ} {c : ℤ} {e}
    (mem : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨p,q,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _
private theorem NorthWaveFacts.jetBelow {h t : ℕ} {c : ℤ} {u q : Point} (age : 4≤t) (high : q.2=(t:ℤ)-1) :
    mkEdge u q∉oneJet h (t+1) c := by
  intro hit
  unfold oneJet at hit
  split at hit
  · obtain eq:=Finset.mem_singleton.mp hit
    rcases in_mk_edge eq with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at high <;> dsimp at high <;> omega
  · simp at hit
theorem northNeighbor {h t : ℕ} {c : ℤ} (age : 4≤t) {q u : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    u∈points (run (oneSide h c) t) ∧ q-u∈northSteps t := by
  rw [neighbor_mk (fun _ he => canonicalBatch he),mk_swap u q]
  constructor
  · intro hit
    obtain ⟨hf,_⟩:=Finset.mem_filter.mp hit
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=Finset.mem_biUnion.mp base
      obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dh:=nextDirection old (List.mem_toFinset.mp hb)
      rcases in_mk_edge eq with ⟨rfl,hq⟩|⟨rfl,_⟩
      · have yh:=congrArg Prod.snd hq
        change v.2+b.2=q.2 at yh
        have top : v.2=(t:ℤ)-2 := by unfold heading at dh; unfold siteBound at bound; omega
        have vert : b.2=1 := by omega
        have turn:=(northTurns hl top vert).mp (List.mem_toFinset.mp hb)
        have pd : q-v=b := by change v+b=q at hq; rw [←hq]; abel
        exact ⟨point_mem.mpr ⟨w,hl⟩,pd ▸ turn⟩
      · change v.2=(t:ℤ)-1 at high
        unfold siteBound at bound; omega
    · exact False.elim (jetBelow age high jet)
  · rintro ⟨hu,hstep⟩
    obtain ⟨w,hl⟩:=point_mem.mp hu
    have vy : (q-u).2=1 := by
      unfold northSteps at hstep
      split at hstep <;> simp at hstep
      · rcases hstep with h'|h' <;> rw [h']
      · rw [hstep]
    have top : u.2=(t:ℤ)-2 := by change q.2-u.2=1 at vy; omega
    have br:=(northTurns hl top vy).mpr hstep
    have ux:=(allTips _ _ _ _ _ hl).1.1
    apply (northAccepted age top high right (by omega) width).mpr
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨(u,w),hl,Finset.mem_image.mpr ⟨q-u,List.mem_toFinset.mpr br,?_⟩⟩
    change mkEdge u (u+(q-u))=_
    have eq : u+(q-u)=q := by abel
    rw [eq]
def northParents (z : State) (t : ℕ) (q : Point) : Finset Point :=
  ((northSteps t).image fun d => q-d).filter fun p => p∈points z
theorem northStar {h t : ℕ} {c : ℤ} (age : 4≤t) {q : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1) :
    neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q=
    northParents (run (oneSide h c) t) t q := by
  ext p
  rw [northNeighbor age high right width]
  simp only [northParents,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hp,step⟩; exact ⟨⟨q-p,step,by abel⟩,hp⟩
  · rintro ⟨⟨b,mem,rfl⟩,hp⟩; exact ⟨hp,by simpa using mem⟩
theorem northCensus {h t : ℕ} {c : ℤ} (age : 4≤t) {q : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1)
    (cap : q.1+q.2<c) :
    q∈points (run (oneSide h c) (t+1)) ↔
    (northParents (run (oneSide h c) t) t q).card=1 := by
  rw [point_mem,←northStar age high right width]
  have absent := @topVacant h t c q (by omega) right (by omega)
  constructor
  · rintro ⟨u,hl⟩; exact (memArrivals.mp hl).2.2.1
  · intro one
    obtain ⟨u,hu⟩:=Finset.card_pos.mp (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
    exact ⟨u,memArrivals.mpr ⟨absent,by simpa [oneSide,insideCap] using cap,one,hu⟩⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem quietBeforeFour (h : ℕ) (c : ℤ) (t : ℕ) (early : t<4) :
    (run (oneSide h c) t).edges=(oneSide h c).walls ∧ (run (oneSide h c) t).live=∅ := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨edges,live⟩:=ih (by omega)
    have noJet : oneJet h (t+1) c=∅ := by
      unfold oneJet; rw [if_neg (by omega)]
    have none : accepted (oneSide h c) (t+1) (run (oneSide h c) t)=∅ := by
      simp only [accepted,free,offers,live,Finset.biUnion_empty,Finset.empty_union]
      change (((oneJet h (t+1) c).filter _).filter _)=∅
      simp [noJet]
    change (run (oneSide h c) t).edges∪_= _ ∧ arrivals _ _ _=∅
    rw [none]
    simp [edges,arrivals,vertices]
theorem firstEdges (h : ℕ) (c : ℤ) (size : 2≤h) (cap : 5<c) :
    accepted (oneSide h c) 4 (run (oneSide h c) 3) = {mkEdge (3,1) (3,2)} := by
  have l0:=(quietBeforeFour h c 3 (by decide)).2
  have jet : oneJet h 4 c={mkEdge (3,1) (3,2)} := by
    unfold oneJet
    rw [if_pos (by norm_num; omega)]
    decide
  have none := @topVacant h 3 c (3,2) (by decide) (by decide) (by decide)
  have fresh : mkEdge (3,1) (3,2)∉(run (oneSide h c) 3).edges :=
    fun he => none (bothVertices he).2
  rw [accepted_eq_free h c 3]
  unfold free offers
  rw [l0,Finset.biUnion_empty,Finset.empty_union]
  change (oneJet h 4 c).filter _=_
  rw [jet]
  apply Finset.filter_true_of_mem
  intro e eq
  obtain rfl:=Finset.mem_singleton.mp eq
  exact ⟨rfl,fresh,fun bad => (by decide : isDiag (mkEdge (3,1) (3,2))≠true) bad.1⟩
theorem firstLive (h : ℕ) (c : ℤ) (size : 2≤h) (cap : 5<c) :
    (run (oneSide h c) 4).live={((3,2),(3,1))} := by
  change arrivals _ _ _=_
  rw [firstEdges h c size cap]
  let S:=(run (oneSide h c) 3).edges
  have nv : (3,2)∉vertices S := @topVacant h 3 c (3,2) (by decide) (by decide) (by decide)
  have sv : (3,1)∈vertices S := by
    have h0:=(quietBeforeFour h c 3 (by decide)).1
    dsimp [S]; rw [h0]
    convert jetSource (h:=h) (t:=4) (c:=c) (by decide) (by omega) using 1 <;> norm_num
  have loc : vertices {mkEdge (3,1) (3,2)}={(3,1),(3,2)} := by decide
  have nbr : neighbors {mkEdge (3,1) (3,2)} (3,2)={(3,1)} := by decide
  have yes : (oneSide h c).allowed (3,2)=true := by simp [oneSide,insideCap]; omega
  ext r
  rcases r with ⟨p,u⟩
  change (p,u)∈arrivals _ S _ ↔ _
  rw [memArrivals,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨fresh,_,_,hn⟩
    have atSite:=(vertex_iff _ _).mpr ⟨u,hn⟩
    rw [loc,Finset.mem_insert,Finset.mem_singleton] at atSite
    rcases atSite with rfl|rfl
    · contradiction
    · rw [nbr,Finset.mem_singleton] at hn
      exact ⟨rfl,hn⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨nv,yes,by rw [nbr]; simp,by rw [nbr]; simp⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Axial
namespace AxialRetirementFacts
end AxialRetirementFacts
open AxialRetirementFacts
open RoomSource.Seed RoomSource.Frontier
def north : ℕ → ℤ → ZMod 2
  | 0,x => if x=3 then 1 else 0
  | h+1,x => if 1<x then north h (x-1)+north h (x+1) else 0
private theorem AxialRetirementFacts.reflectPascal (b : ℕ) (z : ℤ) : pascal b (-z)=pascal b z := by
  induction b generalizing z with
  | zero => change (if -z=0 then 1 else 0)=(if z=0 then 1 else 0); simp
  | succ b ih =>
    change pascal b (-z-1)+pascal b (-z+1)=pascal b (z-1)+pascal b (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
private theorem AxialRetirementFacts.centralZero (s : ℕ) : pascal (s+1) 0=0 := by
  change pascal s (-1)+pascal s 1=0
  rw [reflectPascal,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
theorem northFormula (h : ℕ) (x : ℤ) :
    north h x=if 1<x then pascal (h+2) (x-1) else 0 := by
  induction h generalizing x with
  | zero =>
    have pp := power_step pascal (fun _ _ => rfl) 1 0 (x-1)
    change pascal 2 (x-1)=(if x-1-2=0 then 1 else 0)+(if x-1+2=0 then 1 else 0) at pp
    change (if x=3 then 1 else 0)=if 1<x then pascal 2 (x-1) else 0
    rw [pp]
    split_ifs <;> first | decide | omega
  | succ h ih =>
    change (if 1<x then north h (x-1)+north h (x+1) else 0)=_
    by_cases inside : 1<x
    · rw [if_pos inside,if_pos inside,ih,ih,if_pos (by omega : 1<x+1)]
      have next : h+1+2=(h+2)+1 := by omega
      rw [next]
      change _=pascal (h+2) (x-1-1)+pascal (h+2) (x-1+1)
      rw [show x-1+1=x+1-1 by ring]
      by_cases left : 1<x-1
      · rw [if_pos left]
      · rw [if_neg left,show x-1-1=0 by omega,centralZero (h+1)]
    · rw [if_neg inside,if_neg inside]
end ToothpickGrowth.Room.Axial
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthPascalFacts
end NorthPascalFacts
open NorthPascalFacts
open RoomSource.Seed RoomSource.Frontier
private theorem NorthPascalFacts.bitCongr {p q : Prop} [Decidable p] [Decidable q] (eq : p↔q) :
    CensusBits.bit p=CensusBits.bit q := by
  by_cases hp : p
  · simp [CensusBits.bit,hp,eq.mp hp]
  · simp [CensusBits.bit,hp,mt eq.mpr hp]
def northSite (t : ℕ) (x : ℤ) : Point := (x,(t:ℤ)-2)
def northBit (h : ℕ) (c : ℤ) (t : ℕ) (x : ℤ) : ZMod 2 :=
  if northSite t x∈points (run (oneSide h c) t) then 1 else 0
theorem oddArrival {h t : ℕ} {c x : ℤ} (age : 4≤t) (ev : t%2=0)
    (right : 1<x) (width : x≤(t:ℤ)+1) (cap : x+(t:ℤ)-1<c) :
    northBit h c (t+1) x=northBit h c t (x-1)+northBit h c t (x+1) := by
  let z:=run (oneSide h c) t
  let q:=northSite (t+1) x
  let a:=northSite t (x-1)
  let b:=northSite t (x+1)
  have ab : a≠b := by intro same; have h':=congrArg Prod.fst same; dsimp [a,b,northSite] at h'; omega
  have ca : q-(1,1)=a := by apply Prod.ext <;> dsimp [q,a,northSite] <;> omega
  have cb : q-(-1,1)=b := by apply Prod.ext <;> dsimp [q,b,northSite] <;> omega
  have census:=@northCensus h t c age q (by dsimp [q,northSite]; omega) right width (by dsimp [q,northSite]; omega)
  have shape : northParents z t q=({a,b}:Finset Point).filter (·∈points z) := by
    simp [northParents,northSteps,ev,ca,cb]
  change q∈points _ ↔ (northParents z t q).card=1 at census
  rw [shape] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1))) = CensusBits.bit (a∈points z) + CensusBits.bit (b∈points z)
  calc
    _ = CensusBits.bit ((({a,b}:Finset Point).filter (·∈points z)).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.plain a b ab _
theorem evenArrival {h t : ℕ} {c x : ℤ} (age : 4≤t) (ev : t%2≠0)
    (right : 1<x) (width : x≤(t:ℤ)+1) (cap : x+(t:ℤ)-1<c) :
    northBit h c (t+1) x=northBit h c t x := by
  let z:=run (oneSide h c) t
  let q:=northSite (t+1) x
  let a:=northSite t x
  have ca : q-(0,1)=a := by apply Prod.ext <;> dsimp [q,a,northSite] <;> omega
  have census:=@northCensus h t c age q (by dsimp [q,northSite]; omega) right width (by dsimp [q,northSite]; omega)
  have shape : northParents z t q=({a}:Finset Point).filter (·∈points z) := by
    simp [northParents,northSteps,ev,ca]
  change q∈points _ ↔ (northParents z t q).card=1 at census
  rw [shape] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1))) = CensusBits.bit (a∈points z)
  calc
    _ = CensusBits.bit ((({a}:Finset Point).filter (·∈points z)).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.single a _
theorem rearEven {h n : ℕ} {c : ℤ} (small : n<h) :
    (1,2*(n:ℤ)+2)∈vertices (oneSide h c).walls := by
  have e : mkEdge (0,2*(n:ℤ)+1) (1,2*(n:ℤ)+1+1)∈axialRear h :=
    Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr small,by simp⟩
  have atWall:= (bothVertices (F:=(oneSide h c).walls) (Finset.mem_union_left _ e)).2
  convert atWall using 1 <;> apply Prod.ext <;> dsimp <;> omega
theorem oldWallQuiet {h t : ℕ} {c : ℤ} {p : Point} (mem : p∈vertices (oneSide h c).walls) :
    p∉points (run (oneSide h c) t) := by
  intro active
  obtain ⟨u,hl⟩:=point_mem.mp active
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    apply (memArrivals.mp hl).1
    obtain ⟨e,wall,hp⟩:=Finset.mem_biUnion.mp mem
    exact Finset.mem_biUnion.mpr ⟨e,wallsRemain _ t wall,hp⟩
private theorem NorthPascalFacts.farNorth {n : ℕ} {x : ℤ} (far : (n:ℤ)+3<x) : Axial.north n x=0 := by
  induction n generalizing x with
  | zero => simp [Axial.north,show x≠3 by omega]
  | succ n ih =>
    have lo : 1<x:=by omega
    simp [Axial.north,lo,ih (x:=x-1) (by omega),ih (x:=x+1) (by omega)]
theorem northPascal {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c) :
    northBit h c (4+2*n) x=Axial.north n x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,northBit,points,firstLive h c size start]
    simp [northSite,Axial.north]
  | succ n ih =>
    let t:=4+2*n
    have te : t%2=0 := by dsimp [t]; omega
    have age : 4≤t := by dsimp [t]; omega
    have ttl : 4+2*(n+1)=t+2 := by dsimp [t]; omega
    by_cases width : x≤(t:ℤ)+1
    · rw [ttl,evenArrival (t:=t+1) (by omega) (by omega) right (by omega) (by dsimp [t]; omega),
          oddArrival age te right width (by dsimp [t]; omega)]
      have xr : northBit h c t (x+1)=Axial.north n (x+1) :=
        ih (by omega) (x+1) (by omega) (by omega)
      have xl : northBit h c t (x-1)=Axial.north n (x-1) := by
        by_cases lo : 1<x-1
        · exact ih (by omega) (x-1) lo (by omega)
        · have x2 : x=2 := by omega
          subst x
          have hp : northSite t (2-1)=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [northSite,t] <;> omega
          have no := @oldWallQuiet h t c (1,2*(n:ℤ)+2) (rearEven (by omega))
          have az : Axial.north n 1=0 := by cases n <;> simp [Axial.north]
          change (if northSite t (2-1)∈_ then (1:ZMod 2) else 0)=Axial.north n (2-1)
          rw [hp,if_neg no]
          exact az.symm
      rw [xl,xr,Axial.north,if_pos right]
    · have absent : northSite (4+2*(n+1)) x∉points (run (oneSide h c) (4+2*(n+1))) := by
        intro hit
        obtain ⟨u,hu⟩:=point_mem.mp hit
        have bound:=(allTips _ _ _ _ _ hu).1.1
        dsimp [northSite,t] at bound width
        omega
      rw [farNorth (by dsimp [t] at width; omega)]
      simp [northBit,absent]
theorem northSigned {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c) :
    northBit h c (4+2*n) x=pascal (n+2) (x-1) := by
  rw [northPascal size start n stop x right cap,Axial.northFormula,if_pos right]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem northEvenRecord {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c)
    (on : pascal (n+2) (x-1)≠0) :
    ((x,2+2*(n:ℤ)),(x,1+2*(n:ℤ)))∈(run (oneSide h c) (4+2*n)).live := by
  let t:=4+2*n
  let p:=northSite t x
  have nz:= (northSigned size start n stop x right cap).trans_ne on
  have active : p∈points (run (oneSide h c) t) := by
    by_contra absent
    exact nz (if_neg absent)
  obtain ⟨u,hl⟩:=point_mem.mp active
  have hy:=topDirection hl (show p.2=(t:ℤ)-2 by rfl)
  have hd:=(allTips h c t p u hl).2
  have ev : t%2=0 := by dsimp [t]; omega
  rw [heading,if_pos ev] at hd
  have ue : u=(x,1+2*(n:ℤ)) := by
    apply Prod.ext <;> dsimp [p,northSite,t] at hy hd ⊢ <;> omega
  have pe : p=(x,2+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  simpa only [ue,pe] using hl
theorem offeredTurn {s : Script} {t : ℕ} {z : State} {p u b : Point}
    (hl : (p,u)∈z.live) (turn : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    mkEdge p (p+b)∈offers s t z := by
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨(p,u),hl,Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr turn,rfl⟩⟩
theorem northSourceClear {h t : ℕ} {c : ℤ} (age : 4≤t) {p q : Point}
    (prev : p.2=(t:ℤ)-2) (next : q.2=(t:ℤ)-1) (right : 1<p.1)
    (past : p.1≤(t:ℤ)+1) (width : q.1≤(t:ℤ)+1)
    (raw : mkEdge p q∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  have fresh : mkEdge p q∉(run (oneSide h c) t).edges := by
    intro he; have alt:=oldSegment he; unfold onLip siteBound at alt; omega
  have clear : oppDiag (mkEdge p q)∉(run (oneSide h c) t).edges := by
    rw [opp_mk]; intro he; have alt:=oldSegment he
    unfold onLip siteBound at alt; dsimp at alt; omega
  exact Finset.mem_filter.mpr ⟨raw,rfl,fresh,fun hx => clear hx.2⟩
theorem northForwardLink {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c)
    (on : pascal (n+2) (x-1)≠0) (d : ℤ) (step : d=1 ∨ d= -1) :
    mkEdge (x,2+2*(n:ℤ)) (x+d,3+2*(n:ℤ))∈(run (oneSide h c) (4+2*n+1)).edges := by
  let p : Point := (x,2+2*(n:ℤ))
  let u : Point := (x,1+2*(n:ℤ))
  have hl : (p,u)∈(run (oneSide h c) (4+2*n)).live := northEvenRecord size start n stop x right cap on
  have xb:=(allTips _ _ _ _ _ hl).1.1
  have hd : (d,1)∈branchDirs (p.1-u.1,p.2-u.2) := by
    have yy : p.2-u.2=1 := by dsimp [p,u]; omega
    rcases step with rfl|rfl <;> simp [p,u,yy,branchDirs] <;> omega
  have raw:= offeredTurn (s:=oneSide h c) (t:=4+2*n+1) hl hd
  have eq : p+(d,1)=(x+d,3+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p] <;> omega
  rw [eq] at raw
  apply Finset.mem_union_right
  apply northSourceClear (p:=p) (by omega) (by dsimp [p]; omega) (by dsimp; omega)
    right (by dsimp [p] at xb ⊢; omega) (by dsimp [p] at xb ⊢; omega) raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthOddFacts
end NorthOddFacts
open NorthOddFacts
open RoomSource.Seed RoomSource.Frontier
private theorem NorthOddFacts.reflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
private theorem NorthOddFacts.beyond {n : ℕ} {v : ℤ} (far : (n:ℤ)<v) : pascal n v=0 := by
  induction n generalizing v with
  | zero => change (if v=0 then (1:ZMod 2) else 0)=0; rw [if_neg (by omega)]
  | succ n ih => change pascal n (v-1)+pascal n (v+1)=0; rw [ih (by omega),ih (by omega),add_zero]
theorem northOddSigned {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+3+2*(n:ℤ)<c) :
    northBit h c (4+2*n+1) x=pascal (n+3) (x-1) := by
  let t:=4+2*n
  by_cases width : x≤(t:ℤ)+1
  · rw [oddArrival (t:=t) (by dsimp [t]; omega) (by dsimp [t]; omega) right width (by dsimp [t]; omega)]
    have xr:= northSigned size start n stop (x+1) (by omega) (by omega)
    have xl : northBit h c t (x-1)=pascal (n+2) ((x-1)-1) := by
      by_cases lo : 1<x-1
      · exact northSigned size start n stop (x-1) lo (by omega)
      · have eq : x=2 := by omega
        subst x
        have hp : northSite t (2-1)=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [northSite,t] <;> omega
        have no:=@oldWallQuiet h t c (1,2*(n:ℤ)+2) (rearEven (by omega))
        have origin : pascal (n+2) 0=0 := by
          change pascal (n+1) (-1)+pascal (n+1) 1=0
          rw [reflect,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
        simp only [northBit,hp,if_neg no]
        exact origin.symm
    rw [xl,xr]
    change _=pascal (n+2) ((x-1)-1)+pascal (n+2) ((x-1)+1)
    rw [show x+1-1=(x-1)+1 by omega]
  · have absent : northSite (t+1) x∉points (run (oneSide h c) (t+1)) := by
      intro hit
      obtain ⟨u,hu⟩:=point_mem.mp hit
      have bound:=(allTips _ _ _ _ _ hu).1.1
      dsimp [northSite,t] at bound width; omega
    rw [beyond (by dsimp [t] at width; omega)]
    exact if_neg absent
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem northAtRow {h r : ℕ} {c x d : ℤ} (base : 5<c) (age : 2≤r)
    (size : r≤h) (right : 1<x) (cap : x+2*(r:ℤ)-2<c)
    (on : pascal r (x-1)≠0) (step : d=1 ∨ d= -1) :
    mkEdge (x,2*(r:ℤ)-2) (x+d,2*(r:ℤ)-1)∈(run (oneSide h c) (2*r+1)).edges := by
  let n:=r-2
  have ne : n+2=r := by dsimp [n]; omega
  have eq : 4+2*n+1=2*r+1 := by omega
  have a : 2+2*(n:ℤ)=2*(r:ℤ)-2 := by omega
  have b : 3+2*(n:ℤ)=2*(r:ℤ)-1 := by omega
  have o : pascal (n+2) (x-1)≠0 := ne ▸ on
  have result:=northForwardLink (h:=h) (by omega) base n (by omega) x right (by omega) o d step
  simpa only [a,b,eq] using result
theorem northUpLink {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 3≤r)
    (size : r-1≤h) (right : 1<x) (cap : x+2*(r:ℤ)-3<c)
    (on : pascal r (x-1)≠0) :
    mkEdge (x,2*(r:ℤ)-3) (x,2*(r:ℤ)-2)∈(run (oneSide h c) (2*r)).edges := by
  let n:=r-3
  let t:=4+2*n+1
  let p:=northSite t x
  have ne : n+3=r := by dsimp [n]; omega
  have ti : t+1=2*r := by dsimp [t]; omega
  have pa : p=(x,2*(r:ℤ)-3) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have qa : p+(0,1)=(x,2*(r:ℤ)-2) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have active : p∈points (run (oneSide h c) t) := by
    by_contra off
    have formula:=northOddSigned (h:=h) (by omega) base n (by omega) x right (by omega)
    rw [ne] at formula
    exact on (formula.symm.trans (if_neg off))
  obtain ⟨u,hl⟩:=point_mem.mp active
  have hr : p.2=(t:ℤ)-2 := rfl
  have turn := (northTurns (b:=(0,1)) hl hr rfl).mpr (by simp [northSteps,show t%2≠0 by dsimp [t]; omega])
  have raw:=offeredTurn (s:=oneSide h c) (t:=t+1) hl turn
  have hh:=(allTips _ _ _ _ _ hl).1.1
  have sel := (northAccepted (t:=t) (h:=h) (c:=c) (q:=p+(0,1))
      (by dsimp [t]; omega) hr (by dsimp [p,northSite]; omega)
      (by dsimp [p,northSite]; omega) (by omega) (by dsimp; omega)).mpr raw
  have edge : mkEdge p (p+(0,1))∈(run (oneSide h c) (t+1)).edges := Finset.mem_union_right _ sel
  rwa [qa,pa,ti] at edge
theorem northRearEdge (s : Primary.Seed) {h : ℕ} {c z d : ℤ} (base : 5<c)
    (age : 3 ≤ s.r) (size : s.r-1≤h) (lo : 0<z) (hi : z<2*s.H) (odd : z%2=1)
    (right : 0<s.y+z) (cap : 1+s.y+z+2*(s.r:ℤ)-4<c) (step : d=1 ∨ d= -1) :
    mkEdge (1+s.y+z,2*(s.r:ℤ)-4) (1+s.y+z+d,2*(s.r:ℤ)-3)∈
      (run (oneSide h c) (2*s.r-1)).edges := by
  have bit:=Primary.rearLives s z lo hi odd
  let r:=s.r-1
  have lit : pascal r ((1+s.y+z)-1)≠0 := by rw [show 1+s.y+z-1=s.y+z by omega]; exact bit
  have a : 2*(r:ℤ)-2=2*(s.r:ℤ)-4 := by dsimp [r]; omega
  have b : 2*(r:ℤ)-1=2*(s.r:ℤ)-3 := by dsimp [r]; omega
  have tm : 2*r+1=2*s.r-1 := by dsimp [r]; omega
  have got:=northAtRow (h:=h) (r:=r) base (by dsimp [r]; omega) size (by omega) (by dsimp [r]; omega) lit step
  simpa only [a,b,tm] using got
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
def northPlace (s : Primary.Seed) (p : Point) : Point :=
  (1+s.y+p.2,2*(s.r:ℤ)-4+p.1)
theorem northRoofEdge (s : Primary.Seed) {h i : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (age : 3 ≤ s.r) (size : s.r+i/2≤h) (range : i<2*s.H)
    (right : 1<(northPlace s (sideLip s.H upper i)).1)
    (cap : (northPlace s (sideLip s.H upper i)).1+
      (northPlace s (sideLip s.H upper i)).2<c) :
    mkEdge (northPlace s (sideLip s.H upper i)) (northPlace s (sideLip s.H upper (i+1)))∈
      (run (oneSide h c) (2*s.r+i)).edges := by
  let d:=i/2
  let r:=s.r+d
  let p:=northPlace s (sideLip s.H upper i)
  let q:=northPlace s (sideLip s.H upper (i+1))
  have small : d<s.H := by dsimp [d]; omega
  have alive:=Primary.lipRows s d small
  have lit : pascal r (p.1-1)≠0 := by
    cases upper
    · convert alive.1 using 2 <;> dsimp [r,p,northPlace,sideLip,d] <;> omega
    · convert alive.2 using 2 <;> dsimp [r,p,northPlace,sideLip,d] <;> omega
  have ra : 3≤r := by dsimp [r]; omega
  have lim : r≤h := size
  by_cases even : i%2=0
  · have pY : p.2=2*(r:ℤ)-3 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have qeq : q=(p.1,2*(r:ℤ)-2) := by
      cases upper <;> apply Prod.ext <;> dsimp [p,q,r,d,northPlace,sideLip] <;> omega
    have peq : (p.1,2*(r:ℤ)-3)=p := Prod.ext rfl pY.symm
    have time : 2*r=2*s.r+i := by dsimp [r,d]; omega
    have bound : p.1+2*(r:ℤ)-3<c := by change p.1+p.2<c at cap; omega
    have use:=northUpLink base ra (by omega : r-1≤h) right bound lit
    change mkEdge p q∈_
    rwa [peq,←qeq,time] at use
  · let dx : ℤ := if upper then -1 else 1
    have ok : dx=1 ∨ dx= -1 := by cases upper <;> simp [dx]
    have pY : p.2=2*(r:ℤ)-2 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have qeq : q=(p.1+dx,2*(r:ℤ)-1) := by
      cases upper <;> apply Prod.ext <;> dsimp [p,q,r,d,dx,northPlace,sideLip] <;> omega
    have peq : (p.1,2*(r:ℤ)-2)=p := Prod.ext rfl pY.symm
    have time : 2*r+1=2*s.r+i := by dsimp [r,d]; omega
    have bound : p.1+2*(r:ℤ)-2<c := by change p.1+p.2<c at cap; omega
    have use:=northAtRow base (by omega : 2≤r) lim right bound lit ok
    change mkEdge p q∈_
    rwa [peq,←qeq,time] at use
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantGasketFacts
end SlantGasketFacts
open SlantGasketFacts
open RoomSource.Seed RoomSource.Frontier
def level (t : ℕ) : ℤ := (t:ℤ)+((t:ℤ)+1)/2-1
def slantSteps (t : ℕ) : Finset Point :=
  if t%2=0 then {(1,1)} else {(1,0),(0,1)}
theorem strictLevel (t : ℕ) : level t < level (t+1) := by unfold level; omega
theorem maximalHeading {t : ℕ} {p q : Point} (hd : heading (t+1) (q.1-p.1) (q.2-p.2))
    (prior : p.1+p.2≤level t) (high : q.1+q.2=level (t+1)) :
    p.1+p.2=level t ∧ q-p∈slantSteps t := by
  unfold heading at hd
  unfold level at prior high ⊢
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  dsimp at prior high hd ⊢
  by_cases ev : t%2=0
  · have od : (t+1)%2≠0 := by omega
    rw [if_neg od] at hd
    simp [slantSteps,ev,Prod.ext_iff]; omega
  · have od : (t+1)%2=0 := by omega
    rw [if_pos od] at hd
    simp [slantSteps,ev,Prod.ext_iff]; omega
theorem slantTurns {h : ℕ} {c : ℤ} {t p u} (hl : (p,u)∈(run (oneSide h c) t).live)
    (high : p.1+p.2=level t) {b : Point} (want : b∈slantSteps t) :
    b∈branchDirs (p.1-u.1,p.2-u.2) := by
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    obtain ⟨_,inc⟩:=maximalHeading (allTips h c (t+1) p u hl).2 (oldEnd hl).2 high
    by_cases ev : t%2=0
    · have od : (t+1)%2≠0 := by omega
      simp only [slantSteps,if_pos ev,Finset.mem_singleton] at inc
      have hx:=congrArg Prod.fst inc
      have hy:=congrArg Prod.snd inc
      change p.1-u.1=1 at hx; change p.2-u.2=1 at hy
      simpa [branchDirs,hx,hy,slantSteps,od] using want
    · have od : (t+1)%2=0 := by omega
      simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at inc
      simp only [slantSteps,if_pos od,Finset.mem_singleton] at want
      subst b
      rcases inc with inc|inc <;> have hx:=congrArg Prod.fst inc <;> have hy:=congrArg Prod.snd inc <;>
        dsimp at hx hy <;> simp [branchDirs,hx,hy]
private theorem SlantGasketFacts.canonicalLocal {h : ℕ} {c : ℤ} {t} {e}
    (he : e∈(run (oneSide h c) t).edges) : mkEdge e.1 e.2=e := by
  induction t with
  | zero =>
    rcases Finset.mem_union.mp he with rear|roof
    · obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp rear
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> exact canon_mk _ _
    · obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp roof
      exact canon_mk _ _
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|new
    · exact ih old
    · obtain ⟨hf,_⟩:=Finset.mem_filter.mp new
      obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
      obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
      exact canon_mk _ _
theorem slantVacant {h t : ℕ} {c : ℤ} {q : Point} (high : level t<q.1+q.2)
    (right : 1<q.1) (above : (q.1-1)/2<q.2) : q∉vertices (run (oneSide h c) t).edges := by
  intro mem
  obtain ⟨v,nbr⟩:=(vertex_iff _ _).mp mem
  have edge:=(neighbor_mk (fun _ he => canonicalLocal he) q v).mp nbr
  have cases_:=oldSegment edge
  unfold onLip siteBound at cases_; unfold level at high; omega
theorem slantAccepted {h t : ℕ} {c : ℤ} {u q : Point} (high : q.1+q.2=level (t+1))
    (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    mkEdge u q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ↔
    mkEdge u q∈offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  constructor
  · exact fun he => (Finset.mem_filter.mp he).1
  · intro raw
    have empty:= @slantVacant h t c q (by rw [high]; exact strictLevel _) right above
    obtain ⟨p,v,eq,old,bnd,_,_,dir⟩:=offerOrigin (liveColor h c t) raw
    rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have step:=(maximalHeading dir bnd.2 high).2
      apply Finset.mem_filter.mpr
      refine ⟨raw,rfl,fun oldEdge => empty (bothVertices oldEdge).2,?_⟩
      rintro ⟨diag,opp⟩
      rw [opp_mk] at opp
      have alt:=oldSegment opp
      unfold onLip siteBound at alt; dsimp at alt
      rw [diag_mk] at diag
      simp at diag
      by_cases ev : t%2=0
      · simp only [slantSteps,if_pos ev,Finset.mem_singleton] at step
        have dx:=congrArg Prod.fst step
        have dy:=congrArg Prod.snd step
        dsimp at dx dy
        unfold level at high
        omega
      · simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at step
        rcases step with h'|h' <;> have dx:=congrArg Prod.fst h' <;> have dy:=congrArg Prod.snd h' <;>
          dsimp at dx dy <;> omega
    · exact False.elim (empty old)
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantWaveFacts
end SlantWaveFacts
open SlantWaveFacts
open RoomSource.Seed RoomSource.Frontier
private theorem SlantWaveFacts.batchCanon {h c t} {e} (he : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp he
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _
theorem slantNeighbor {h t : ℕ} {c : ℤ} {q u : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    (u∈points (run (oneSide h c) t) ∧ q-u∈slantSteps t) ∨ mkEdge u q∈oneJet h (t+1) c := by
  rw [neighbor_mk (fun _ he => batchCanon he),mk_swap u q,slantAccepted high right above]
  constructor
  · intro raw
    rcases Finset.mem_union.mp raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=Finset.mem_biUnion.mp base
      obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dir:=nextDirection old (List.mem_toFinset.mp hb)
      rcases in_mk_edge eq with ⟨rfl,hq⟩|⟨rfl,_⟩
      · change v+b=q at hq
        have dh : heading (t+1) (q.1-v.1) (q.2-v.2) := by rw [←hq]; simpa using dir
        exact Or.inl ⟨point_mem.mpr ⟨w,hl⟩,(maximalHeading dh bound.2.2 high).2⟩
      · change v.1+v.2=level (t+1) at high
        have pre : v.1+v.2≤level t:=bound.2.2
        have strict:=strictLevel t; omega
    · exact Or.inr jet
  · rintro (⟨alive,step⟩|jet)
    · obtain ⟨v,hl⟩:=point_mem.mp alive
      have prior : u.1+u.2=level t := by
        unfold slantSteps at step
        unfold level at high ⊢
        split at step
        · obtain eq:=Finset.mem_singleton.mp step
          have a:=congrArg Prod.fst eq; have b:=congrArg Prod.snd eq
          dsimp at a b; omega
        · simp only [Finset.mem_insert,Finset.mem_singleton] at step
          rcases step with eq|eq <;> have a:=congrArg Prod.fst eq <;> have b:=congrArg Prod.snd eq <;>
            dsimp at a b <;> omega
      have turn:=slantTurns hl prior step
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨(u,v),hl,Finset.mem_image.mpr ⟨q-u,List.mem_toFinset.mpr turn,?_⟩⟩
      change mkEdge u (u+(q-u))=_
      have eq : u+(q-u)=q := by abel
      rw [eq]
    · exact Finset.mem_union_right _ jet
def slantParents (h t : ℕ) (c : ℤ) (q : Point) : Finset Point :=
  (((slantSteps t).image fun b => q-b).filter fun p => p∈points (run (oneSide h c) t)) ∪
    neighbors (oneJet h (t+1) c) q
private theorem SlantWaveFacts.jetCanon (h t : ℕ) (c : ℤ) : ∀ e∈oneJet h t c, mkEdge e.1 e.2=e := by
  intro e he
  unfold oneJet at he
  split at he
  · obtain rfl:=Finset.mem_singleton.mp he; exact canon_mk _ _
  · simp at he
theorem slantStar {h t : ℕ} {c : ℤ} {q : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q=slantParents h t c q := by
  ext p
  rw [slantNeighbor high right above]
  simp only [slantParents,Finset.mem_union,Finset.mem_filter,Finset.mem_image,
    neighbor_mk (jetCanon _ _ _),mk_swap p q]
  constructor
  · rintro (⟨hp,step⟩|hj)
    · exact Or.inl ⟨⟨q-p,step,by abel⟩,hp⟩
    · exact Or.inr hj
  · rintro (⟨⟨b,hb,rfl⟩,hp⟩|hj)
    · exact Or.inl ⟨hp,by simpa using hb⟩
    · exact Or.inr hj
theorem slantCensus {h t : ℕ} {c : ℤ} {q : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) (cap : q.1+q.2<c) :
    q∈points (run (oneSide h c) (t+1)) ↔ (slantParents h t c q).card=1 := by
  rw [point_mem,←slantStar high right above]
  have absent := @slantVacant h t c q (by rw [high]; exact strictLevel _) right above
  constructor
  · rintro ⟨u,hl⟩; exact (memArrivals.mp hl).2.2.1
  · intro one
    obtain ⟨u,hu⟩:=Finset.card_pos.mp (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
    exact ⟨u,memArrivals.mpr ⟨absent,by simpa [oneSide,insideCap] using cap,one,hu⟩⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantBitsFacts
end SlantBitsFacts
open SlantBitsFacts
open RoomSource.Seed RoomSource.Frontier
private theorem SlantBitsFacts.bitCongr {p q : Prop} [Decidable p] [Decidable q] (eq : p↔q) :
    CensusBits.bit p=CensusBits.bit q := by
  by_cases hp : p
  · simp [CensusBits.bit,hp,eq.mp hp]
  · simp [CensusBits.bit,hp,mt eq.mpr hp]
def atBit (z : State) (p : Point) : ZMod 2 := if p∈points z then 1 else 0
def slantNode (i j : ℤ) : Point := (2*i+j+2,i+2*j)
def nodeClock (i j : ℕ) : ℕ := 2*(i+j+1)
def pupil (i j : ℕ) : Point := slantNode i j
theorem slantAdvance {h t : ℕ} {c : ℤ} {p : Point} (ev : t%2=0)
    (high : p.1+p.2=level t) (right : 1<p.1) (above : (p.1-1)/2<p.2)
    (cap : p.1+p.2+2<c) :
    atBit (run (oneSide h c) (t+1)) (p+(1,1)) = atBit (run (oneSide h c) t) p := by
  let q:=p+(1,1)
  have qh : q.1+q.2=level (t+1) := by dsimp [q]; unfold level at high ⊢; omega
  have qr : 1<q.1 := by dsimp [q]; omega
  have qa : (q.1-1)/2<q.2 := by dsimp [q]; omega
  have qc : q.1+q.2<c := by dsimp [q]; omega
  have jet : oneJet h (t+1) c=∅ := by unfold oneJet; rw [if_neg (by omega)]
  have qi : q-(1,1)=p := by dsimp [q]; abel
  have census:=slantCensus (h:=h) qh qr qa qc
  have parents : slantParents h t c q=({p}:Finset Point).filter (·∈points (run (oneSide h c) t)) := by
    simp [slantParents,slantSteps,ev,qi,jet,neighbors]
  rw [parents] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1)))=CensusBits.bit (p∈points (run (oneSide h c) t))
  calc
    _ = CensusBits.bit ((({p}:Finset Point).filter (·∈points (run (oneSide h c) t))).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.single p _
theorem jetAtNode {h i j : ℕ} {c : ℤ} (jpos : 0<j) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    neighbors (oneJet h (nodeClock i j) c) (pupil i j) =
    if j=1 then {pupil i j-(0,1)} else ∅ := by
  let T:=nodeClock i j
  let a : Point := ((T:ℤ)-1,(T:ℤ)/2-1)
  let b : Point := ((T:ℤ)-1,(T:ℤ)/2)
  have st : 4≤T := by dsimp [T,nodeClock]; omega
  have ev : T%2=0 := by dsimp [T,nodeClock]; omega
  have low : a.1+a.2<c := by dsimp [a,T,nodeClock,pupil,slantNode] at cap ⊢; omega
  have only : oneJet h T c={mkEdge a b} := by
    unfold oneJet; rw [if_pos ⟨st,sz,ev,low⟩]
  change neighbors (oneJet h T c) _=_
  rw [only]
  have src : pupil i j≠a := by
    intro eq
    have xx:=congrArg Prod.fst eq
    have yy:=congrArg Prod.snd eq
    dsimp [pupil,slantNode,a,T,nodeClock] at xx yy; omega
  have dest : pupil i j=b ↔ j=1 := by
    constructor
    · intro eq
      have xx:=congrArg Prod.fst eq; dsimp [pupil,slantNode,b,T,nodeClock] at xx; omega
    · rintro rfl; apply Prod.ext <;> dsimp [pupil,slantNode,b,T,nodeClock] <;> omega
  ext u
  rw [neighbor_iff]
  simp only [Finset.mem_singleton,exists_eq_left]
  rcases mk_cases a b with eq|eq <;> rw [eq] <;> dsimp
  all_goals by_cases j1 : j=1
  all_goals first
    | rw [if_pos j1,Finset.mem_singleton]
      have pb:=dest.mpr j1
      have eqn : pupil i j-(0,1)=a := by rw [pb]; apply Prod.ext <;> dsimp [a,b] <;> omega
      rw [eqn]; tauto
    | rw [if_neg j1]
      have ne:=fun (h':pupil i j=b) => j1 (dest.mp h')
      simp; tauto
theorem nodeRec {h i j : ℕ} {c : ℤ} (jp : 0<j) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    let T:=nodeClock i j
    let z:=run (oneSide h c) (T-1)
    let q:=pupil i j
    atBit (run (oneSide h c) T) q=
      atBit z (q-(1,0)) + (if j=1 then 1 else atBit z (q-(0,1))) := by
  dsimp only
  let T:=nodeClock i j
  let q:=pupil i j
  let z:=run (oneSide h c) (T-1)
  let a:=q-(1,0); let b:=q-(0,1)
  have age : 4≤T := by dsimp [T,nodeClock]; omega
  have back : T-1+1=T := by omega
  have odd : (T-1)%2≠0 := by dsimp [T,nodeClock]; omega
  have hi : q.1+q.2=level ((T-1)+1) := by rw [back]; dsimp [q,pupil,slantNode,level,T,nodeClock]; omega
  have right : 1<q.1 := by dsimp [q,pupil,slantNode]; omega
  have above : (q.1-1)/2<q.2 := by dsimp [q,pupil,slantNode]; omega
  have cen:=slantCensus (h:=h) hi right above cap
  have jets:=jetAtNode (h:=h) jp sz cap
  change neighbors (oneJet h T c) q=(if j=1 then {b} else ∅) at jets
  have parents : slantParents h (T-1) c q =
      ({a,b}:Finset Point).filter (·∈points z) ∪ (if j=1 then {b} else ∅) := by
    simp [slantParents,slantSteps,odd,back,jets,z,a,b]
  rw [parents,back] at cen
  have ab : a≠b := by intro contra; have hh:=congrArg Prod.fst contra; dsimp [a,b] at hh; omega
  change CensusBits.bit (q∈points (run (oneSide h c) T)) =
    CensusBits.bit (a∈points z)+(if j=1 then 1 else CensusBits.bit (b∈points z))
  calc
    _ = CensusBits.bit (((({a,b}:Finset Point).filter (·∈points z)) ∪ (if j=1 then {b} else ∅)).card=1) := by
      exact bitCongr cen
    _ = _ := CensusBits.two a b ab _ _
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantPascalFacts
end SlantPascalFacts
open SlantPascalFacts
def nodeValue (h : ℕ) (c : ℤ) (i j : ℕ) : ZMod 2 :=
  if j=0 then 1 else atBit (run (oneSide h c) (nodeClock i j)) (pupil i j)
private theorem SlantPascalFacts.midValue {h i j : ℕ} {c : ℤ} (pos : 0<j)
    (cap : (pupil i j).1+(pupil i j).2+2<c) :
    atBit (run (oneSide h c) (nodeClock i j+1)) (pupil i j+(1,1))=nodeValue h c i j := by
  rw [nodeValue,if_neg (by omega)]
  apply slantAdvance (by dsimp [nodeClock]; omega) _ _ _ cap <;>
    dsimp [pupil,slantNode,level,nodeClock] <;> omega
private theorem SlantPascalFacts.eastSlot {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (cap : (pupil (i+1) j).1+(pupil (i+1) j).2<c) :
    atBit (run (oneSide h c) (nodeClock (i+1) j-1)) (pupil (i+1) j-(1,0))=nodeValue h c i j := by
  have eq : pupil (i+1) j-(1,0)=pupil i j+(1,1) := by
    apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
  rw [eq,show nodeClock (i+1) j-1=nodeClock i j+1 by dsimp [nodeClock]; omega]
  apply midValue jp
  dsimp [pupil,slantNode] at cap ⊢; omega
private theorem SlantPascalFacts.eastZero {h j : ℕ} {c : ℤ} :
    atBit (run (oneSide h c) (nodeClock 0 j-1)) (pupil 0 j-(1,0))=0 := by
  apply if_neg
  intro mem
  obtain ⟨u,live⟩:=point_mem.mp mem
  have top:=(allTips _ _ _ _ _ live).1.2.1
  dsimp [pupil,slantNode,nodeClock] at top; omega
private theorem SlantPascalFacts.northSlot {h i j : ℕ} {c : ℤ}
    (cap : (pupil i (j+1)).1+(pupil i (j+1)).2<c) :
    (if j+1=1 then (1:ZMod 2) else
      atBit (run (oneSide h c) (nodeClock i (j+1)-1)) (pupil i (j+1)-(0,1)))=nodeValue h c i j := by
  by_cases zero : j=0
  · subst j; simp [nodeValue]
  · rw [if_neg (by omega)]
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero zero
    have eq : pupil i (k+1+1)-(0,1)=pupil i (k+1)+(1,1) := by
      apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
    rw [eq,show nodeClock i (k+1+1)-1=nodeClock i (k+1)+1 by dsimp [nodeClock]; omega]
    apply midValue (by omega)
    dsimp [pupil,slantNode] at cap ⊢; omega
private theorem SlantPascalFacts.leftValue {h j : ℕ} {c : ℤ} (size : nodeClock 0 (j+1)≤2*h)
    (cap : (pupil 0 (j+1)).1+(pupil 0 (j+1)).2<c) :
    nodeValue h c 0 (j+1)=nodeValue h c 0 j := by
  simp only [nodeValue,if_neg (Nat.succ_ne_zero j)]
  rw [nodeRec (by omega) size cap]
  simp only [eastZero,zero_add]
  exact northSlot cap
private theorem SlantPascalFacts.interiorValue {h i j : ℕ} {c : ℤ} (size : nodeClock (i+1) (j+1)≤2*h)
    (cap : (pupil (i+1) (j+1)).1+(pupil (i+1) (j+1)).2<c) :
    nodeValue h c (i+1) (j+1)=nodeValue h c i (j+1)+nodeValue h c (i+1) j := by
  rw [show nodeValue h c (i+1) (j+1)=_ from if_neg (Nat.succ_ne_zero j),nodeRec (by omega) size cap]
  rw [eastSlot (by omega) cap,northSlot cap]
private theorem SlantPascalFacts.past {n : ℕ} {v : ℤ} (far : v < -(n:ℤ) ∨ (n:ℤ)<v) : pascal n v=0 := by
  induction n generalizing v with
  | zero => change (if v=0 then (1:ZMod 2) else 0)=0; rw [if_neg (by omega)]
  | succ n ih => change pascal n (v-1)+pascal n (v+1)=0; rw [ih (by omega),ih (by omega),add_zero]
private theorem SlantPascalFacts.extremes (n : ℕ) : pascal n (n:ℤ)=1 ∧ pascal n (-(n:ℤ))=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · change pascal n (((n+1:ℕ):ℤ)-1)+pascal n (((n+1:ℕ):ℤ)+1)=1
      rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,ih.1,past (Or.inr (by omega)),add_zero]
    · change pascal n (-((n+1:ℕ):ℤ)-1)+pascal n (-((n+1:ℕ):ℤ)+1)=1
      rw [show -((n+1:ℕ):ℤ)+1= -(n:ℤ) by omega,ih.2,past (Or.inl (by omega)),zero_add]
private theorem SlantPascalFacts.cellNext (i j : ℕ) :
    Primary.cell (i+1) (j+1)=Primary.cell i (j+1)+Primary.cell (i+1) j := by
  unfold Primary.cell
  rw [show i+1+(j+1)=(i+j+1)+1 by omega]
  change pascal (i+j+1) (_-1)+pascal (i+j+1) (_+1)=_
  congr 1 <;> congr 1 <;> omega
theorem slantCell (h : ℕ) (c : ℤ) (i j : ℕ) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    nodeValue h c i j=Primary.cell i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [leftValue sz cap,ih (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]
      have axis (n : ℕ) : Primary.cell 0 n=1 := by
        simpa only [Primary.cell,Nat.zero_add,Int.natCast_zero,zero_sub] using (extremes n).2
      rw [axis,axis]
  | succ i old =>
    induction j with
    | zero => simpa [nodeValue,Primary.cell] using (extremes (i+1)).1.symm
    | succ j ih =>
      rw [interiorValue sz cap,cellNext]
      rw [old (j+1) (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]
      rw [ih (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem edgePersists (s : Script) {a b : ℕ} (h : a≤b) :
    (run s a).edges⊆(run s b).edges := by
  induction b,h using Nat.le_induction with
  | base => exact fun _ m => m
  | succ b h ih => exact ih.trans Finset.subset_union_left
theorem sitePersists (s : Script) {a b : ℕ} (h : a≤b) :
    vertices (run s a).edges⊆vertices (run s b).edges := by
  intro p hit
  obtain ⟨e,mem,ep⟩:=Finset.mem_biUnion.mp hit
  exact Finset.mem_biUnion.mpr ⟨e,edgePersists s h mem,ep⟩
theorem atMostBirth {s : Script} {a t : ℕ} {p u : Point}
    (seen : p∈vertices (run s a).edges) (live : (p,u)∈(run s t).live) : t≤a := by
  cases t with
  | zero => omega
  | succ t => by_contra bad; exact (memArrivals.mp live).1 (sitePersists s (by omega : a≤t) seen)
theorem northWallClock {h a t : ℕ} {c : ℤ} {p u : Point}
    (row : p.2=(a:ℤ)-2) (seen : p∈vertices (run (oneSide h c) a).edges)
    (live : (p,u)∈(run (oneSide h c) t).live) : t=a := by
  have past:=atMostBirth seen live
  have height:=(allTips h c t p u live).1.2.1
  omega
theorem slantWallClock {h a t : ℕ} {c : ℤ} {p u : Point}
    (row : p.1+p.2=level a) (seen : p∈vertices (run (oneSide h c) a).edges)
    (live : (p,u)∈(run (oneSide h c) t).live) : t=a := by
  have past:=atMostBirth seen live
  have height:=(allTips h c t p u live).1.2.2
  unfold level at row; omega
theorem slantAddress {h r : ℕ} {c : ℤ} {p u : Point} (size : r≤h)
    (high : p.1+p.2=level (2*r)) (live : (p,u)∈(run (oneSide h c) (2*r)).live) :
    ∃ i j : ℕ, 0<j ∧ nodeClock i j=2*r ∧ pupil i j=p ∧ Primary.cell i j≠0 := by
  have bound:=(allTips _ _ _ _ _ live).1
  unfold siteBound at bound; unfold level at high
  let i:=(p.1-(r:ℤ)-1).toNat
  let j:=(2*(r:ℤ)-p.1).toNat
  have ii : (i:ℤ)=p.1-(r:ℤ)-1 := Int.toNat_of_nonneg (by omega)
  have jj : (j:ℤ)=2*(r:ℤ)-p.1 := Int.toNat_of_nonneg (by omega)
  have pos : 0<j := by omega
  have clock : nodeClock i j=2*r := by dsimp [nodeClock]; omega
  have whereAt : pupil i j=p := by apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
  have allowed : p.1+p.2<c := by
    cases q : 2*r with
    | zero => rw [q] at live; simp [run,initial,oneSide] at live
    | succ t =>
      rw [q] at live
      simpa only [oneSide,insideCap,decide_eq_true_eq] using (memArrivals.mp live).2.1
  have coeff:=slantCell h c i j (by omega) (by rwa [whereAt])
  rw [nodeValue,if_neg (by omega),clock,whereAt,atBit,if_pos (point_mem.mpr ⟨u,live⟩)] at coeff
  exact ⟨i,j,pos,clock,whereAt,coeff ▸ one_ne_zero⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRimFacts
end NorthRimFacts
open NorthRimFacts
open RoomSource.Seed RoomSource.Frontier Primary
theorem northRowLive {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 2≤r) (limit : r≤h)
    (right : 1<x) (cap : x+2*(r:ℤ)-2<c) (on : pascal r (x-1)≠0) :
    (x,2*(r:ℤ)-2)∈points (run (oneSide h c) (2*r)) := by
  let n:=r-2
  have nrow : n+2=r := by dsimp [n]; omega
  have t : 4+2*n=2*r := by omega
  have value:=northSigned (h:=h) (by omega) base n (by omega) x right (by omega)
  rw [nrow,t] at value
  by_contra off
  have eq : northSite (2*r) x=(x,2*(r:ℤ)-2) := by apply Prod.ext <;> dsimp [northSite] <;> omega
  exact on (value.symm.trans (if_neg (eq ▸ off)))
theorem northOddLive {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 3≤r) (limit : r-1≤h)
    (right : 1<x) (cap : x+2*(r:ℤ)-3<c) (on : pascal r (x-1)≠0) :
    (x,2*(r:ℤ)-3)∈points (run (oneSide h c) (2*r-1)) := by
  let n:=r-3
  have nrow : n+3=r := by dsimp [n]; omega
  have t : 4+2*n+1=2*r-1 := by omega
  have value:=northOddSigned (h:=h) (by omega) base n (by omega) x right (by omega)
  rw [nrow,t] at value
  by_contra off
  have eq : northSite (2*r-1) x=(x,2*(r:ℤ)-3) := by apply Prod.ext <;> dsimp [northSite] <;> omega
  exact on (value.symm.trans (if_neg (eq ▸ off)))
theorem northRoofTip (s : Seed) {h i : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (age : 3 ≤ s.r) (size : s.r+i/2≤h) (range : i<2*s.H)
    (right : 1<(northPlace s (sideLip s.H upper i)).1)
    (cap : (northPlace s (sideLip s.H upper i)).1+(northPlace s (sideLip s.H upper i)).2<c) :
    northPlace s (sideLip s.H upper i)∈points (run (oneSide h c) (2*s.r+i-1)) := by
  let d:=i/2
  let r:=s.r+d
  let p:=northPlace s (sideLip s.H upper i)
  have lit:=lipRows s d (by dsimp [d]; omega)
  have on : pascal r (p.1-1)≠0 := by
    cases upper
    · convert lit.1 using 2 <;> dsimp [r,p,d,northPlace,sideLip] <;> omega
    · convert lit.2 using 2 <;> dsimp [r,p,d,northPlace,sideLip] <;> omega
  have hi : r≤h := size
  have lo : 3≤r := by dsimp [r]; omega
  change p.1+p.2<c at cap
  change 1<p.1 at right
  by_cases even : i%2=0
  · have py : p.2=2*(r:ℤ)-3 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have clock : 2*r-1=2*s.r+i-1 := by dsimp [r,d]; omega
    have get:=northOddLive (h:=h) base lo (by omega) right (by omega) on
    rwa [show (p.1,2*(r:ℤ)-3)=p from Prod.ext rfl py.symm,clock] at get
  · have py : p.2=2*(r:ℤ)-2 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have clock : 2*r=2*s.r+i-1 := by dsimp [r,d]; omega
    have get:=northRowLive (h:=h) base (by omega) hi right (by omega) on
    rwa [show (p.1,2*(r:ℤ)-2)=p from Prod.ext rfl py.symm,clock] at get
private theorem NorthRimFacts.rimParity (s : Seed) (big : 2 ≤ s.H) : s.y%2=0 ∧ (s.H:ℤ)%2=0 := by
  have hz : s.h≠0 := by intro eq; simp [Seed.H,eq] at big
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hz
  have eq : s.H=2^k*2 := by simp [Seed.H,hk,pow_succ]
  have a : (s.U:ℤ)%2=0 := by simp [Seed.U,pow_succ,Int.mul_emod]
  have b : (s.V:ℤ)%2=0 := by simp [Seed.V,pow_succ,Int.mul_emod]
  have h : (s.H:ℤ)%2=0 := by rw [eq]; push_cast; omega
  exact ⟨by dsimp [Seed.y]; omega,h⟩
theorem northRearSeen (s : Seed) {h : ℕ} {c : ℤ} {p : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (size : s.r-1≤h)
    (rear : 0≤p.2 ∧ p.2≤2*s.H ∧ p.1=1-p.2%2)
    (right : 1<(northPlace s p).1) (cap : (northPlace s p).1+(northPlace s p).2<c) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s p).2+2 ∧ northPlace s p∈vertices (run (oneSide h c) t).edges := by
  obtain ⟨X,Y⟩:=p
  dsimp [northPlace] at rear right cap ⊢
  obtain ⟨yl,yu,xd⟩:=rear
  by_cases odd : Y%2=1
  · have X0 : X=0 := by omega
    subst X
    have par:= (rimParity s big).2
    have bit:=rearLives s Y (by omega) (by omega) odd
    have on : pascal (s.r-1) ((1+s.y+Y)-1)≠0 := by rwa [show 1+s.y+Y-1=s.y+Y by omega]
    have point:=northRowLive (h:=h) base (by omega : 2 ≤ s.r-1) size right (by omega) on
    obtain ⟨u,hit⟩:=point_mem.mp point
    refine ⟨2*(s.r-1),by omega,?_⟩
    convert liveOld (s:=oneSide h c) rfl hit using 2 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)
  · have X1 : X=1 := by omega
    subst X
    have par:=rimParity s big
    have z : ∃ z d : ℤ, 0<z ∧ z<2*s.H ∧ z%2=1 ∧ (d=1 ∨ d= -1) ∧
        z+d=Y ∧ 0<s.y+z ∧ 1+s.y+z+2*(s.r:ℤ)-4<c := by
      by_cases zero : Y=0
      · exact ⟨1,-1,by omega,by omega,by decide,Or.inr rfl,by omega,by omega,by omega⟩
      · exact ⟨Y-1,1,by omega,by omega,by omega,Or.inl rfl,by omega,by omega,by omega⟩
    obtain ⟨z,d,lo,hi,od,step,eq,inside,clip⟩:=z
    have edge:=northRearEdge (h:=h) s base age size lo hi od inside clip step
    have hit:=(bothVertices edge).2
    refine ⟨2*s.r-1,by omega,?_⟩
    convert hit using 2 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed RoomSource.Frontier
def withCuts (wall : Finset Edge) (jets : ℕ → Finset (Point × Point))
    (inside : Point → Bool) : Script where
  walls := wall
  allowed := inside
  jetsAt t := unoriented ((jets t).filter fun pq => inside pq.1)
theorem noReturnOfNoJets {s : Script} {t : ℕ} (empty : (run s t).live=∅)
    (stop : ∀ n, t<n → s.jetsAt n=∅) : ∀ n, t≤n → (run s n).live=∅ := by
  intro n ge
  induction n,ge using Nat.le_induction with
  | base => exact empty
  | succ n ge ih =>
    have beyond := stop (n+1) (by omega)
    simp [run,advance,accepted,free,offers,ih,beyond,arrivals,vertices]
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliquePropagationFacts
end ObliquePropagationFacts
open ObliquePropagationFacts
open RoomSource.Seed RoomSource.Frontier
structure ObFamily (H : ℕ) (s : Script) : Prop where
  blank : s.seeds=∅
  roof : obRoofs H⊆s.walls
  jet : ∀ t, s.jetsAt t⊆unoriented (obJets H t)
def within (t : ℕ) (p : Point) : Prop := min p.1 p.2≤(t:ℤ)
def colour (H t : ℕ) (p : Point) : Prop := (p.1+p.2)%2=((H:ℤ)+(t:ℤ)/2)%2
def phase (t : ℕ) (p q : Point) : Prop :=
  Adjacent p q ∧ p≠q ∧ ((p.1≠q.1 ∧ p.2≠q.2) ↔ t%2=1)
structure Tip (H t : ℕ) (z : State) (p q : Point) : Prop where
  reached : p∈vertices z.edges
  early : within t p
  timed : phase t p q
  parity : colour H t p
structure Invariant (H t : ℕ) (s : Script) (z : State) : Prop where
  walls : s.walls⊆z.edges
  history : ∀ e∈z.edges, e∈s.walls ∨ within t e.1 ∧ within t e.2
  active : ∀ p q, (p,q)∈z.live → Tip H t z p q
private theorem ObliquePropagationFacts.endpoints {A : Finset Edge} {p q : Point} (h : mkEdge p q∈A) :
    p∈vertices A ∧ q∈vertices A := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨_,h,?_⟩ <;>
    rcases mk_cases p q with e|e <;> rw [e] <;> simp
private theorem ObliquePropagationFacts.vertexMono {A B : Finset Edge} (sub : A⊆B) {p : Point} (hit : p∈vertices A) :
    p∈vertices B := by
  obtain ⟨e,old,which⟩:=Finset.mem_biUnion.mp hit
  exact Finset.mem_biUnion.mpr ⟨e,sub old,which⟩
private theorem ObliquePropagationFacts.forwardClock {t : ℕ} {p q : Point} (hp : within t p) (adj : Adjacent p q) :
    within (t+1) q := by unfold within at hp ⊢; unfold Adjacent at adj; omega
private theorem ObliquePropagationFacts.clockMono {t : ℕ} {p : Point} (h : within t p) : within (t+1) p := by
  unfold within at *; omega
private theorem ObliquePropagationFacts.turn {H t : ℕ} {p u b : Point}
    (prev : phase t p u) (par : colour H t p) (direction : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    let w : Point := (p.1+b.1,p.2+b.2)
    phase (t+1) w p ∧ colour H (t+1) w := by
  rcases p with ⟨x,y⟩; rcases u with ⟨i,j⟩
  simp only [phase,Adjacent,colour,Prod.mk.injEq] at prev par ⊢
  have apart : x≠i ∨ y≠j := by by_contra! eq; exact prev.2.1 (Prod.ext eq.1 eq.2)
  by_cases xx : x-i=0 <;> by_cases yy : y-j=0 <;>
    simp [branchDirs,xx,yy] at direction <;>
    rcases direction with rfl|rfl <;> dsimp <;> simp only [Prod.mk.injEq,Nat.cast_succ] at * <;>
    omega
private theorem ObliquePropagationFacts.jetData {H t : ℕ} {p q : Point} (hit : (p,q)∈obJets H (t+1)) :
    p∈vertices (obRoofs H) ∧ within t p ∧ phase (t+1) q p ∧ colour H (t+1) q := by
  unfold obJets at hit
  split at hit
  next valid =>
    simp only [Nat.add_sub_cancel,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit
    have old : t∈Finset.range (2*H) := Finset.mem_range.mpr (by omega)
    have direct : mkEdge (obLip H t) (obLip H (t+1))∈obRoofs H :=
      Finset.mem_biUnion.mpr ⟨t,old,by simp⟩
    have mirror : mkEdge (obLip H t).swap (obLip H (t+1)).swap∈obRoofs H :=
      Finset.mem_biUnion.mpr ⟨t,old,by simp⟩
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(endpoints direct).1,?_,?_⟩
      · simp [within,obLip]
      · simp only [phase,Adjacent,colour,obLip,Nat.cast_succ]; dsimp; simp only [Prod.mk.injEq]; omega
    · refine ⟨(endpoints mirror).1,?_,?_⟩
      · simp [within,obLip]
      · simp only [phase,Adjacent,colour,obLip,Prod.swap,Nat.cast_succ]; dsimp; simp only [Prod.mk.injEq]; omega
  next => simp at hit
theorem offeredSource {H t : ℕ} {s : Script} (fam : ObFamily H s) {z : State}
    (inv : Invariant H t s z) {e : Edge} (offer : e∈offers s (t+1) z) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices z.edges ∧ within t p ∧
      phase (t+1) q p ∧ colour H (t+1) q := by
  rcases Finset.mem_union.mp offer with moving|jet
  · obtain ⟨⟨p,u⟩,hot,br⟩ := Finset.mem_biUnion.mp moving
    obtain ⟨b,ok,atE⟩ := Finset.mem_image.mp br
    have prior := inv.active p u hot
    exact ⟨p,_,atE,prior.reached,prior.early,turn prior.timed prior.parity (List.mem_toFinset.mp ok)⟩
  · obtain ⟨⟨p,q⟩,hit,atE⟩ := Finset.mem_image.mp (fam.jet (t+1) jet)
    obtain ⟨wall,first,data⟩ := jetData hit
    exact ⟨p,q,atE,vertexMono (fun _ e => inv.walls (fam.roof e)) wall,first,data⟩
theorem acceptedSource {H t : ℕ} {s : Script} (fam : ObFamily H s) {z : State}
    (inv : Invariant H t s z) {e : Edge} (add : e∈accepted s (t+1) z) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices z.edges ∧ within t p ∧
      phase (t+1) q p ∧ colour H (t+1) q :=
  offeredSource fam inv (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
theorem runInvariant {H : ℕ} {s : Script} (fam : ObFamily H s) (t : ℕ) :
    Invariant H t s (run s t) := by
  induction t with
  | zero =>
    refine ⟨fun _ h=>h,fun _ h=>Or.inl h,?_⟩
    simp [run,initial,fam.blank]
  | succ t ih =>
    let z:=run s t
    let a:=accepted s (t+1) z
    have oldsub : z.edges⊆(run s (t+1)).edges := Finset.subset_union_left
    have newsub : a⊆(run s (t+1)).edges := Finset.subset_union_right
    refine ⟨fun _ e=>oldsub (ih.walls e),?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with old|new
      · rcases ih.history e old with static|⟨f,l⟩
        · exact Or.inl static
        · exact Or.inr ⟨clockMono f,clockMono l⟩
      · obtain ⟨p,q,rfl,_,fp,ph,_⟩:=acceptedSource fam ih new
        have fq := forwardClock fp (by unfold Adjacent at *; have a:=ph.1; unfold Adjacent at a; omega : Adjacent p q)
        rcases mk_cases p q with h|h <;> rw [h] <;> exact Or.inr (by first | exact ⟨clockMono fp,fq⟩ | exact ⟨fq,clockMono fp⟩)
    · intro p u hot
      obtain ⟨notOld,_,_,neighbor⟩ := memArrivals.mp hot
      obtain ⟨e,added,way⟩ := (neighbor_iff _ _ _).mp neighbor
      have es : mkEdge p u=e := by
        obtain ⟨b,c,address,_,_,_,_⟩:=acceptedSource fam ih added
        rcases mk_cases b c with h|h <;> rw [h] at address <;> subst e <;>
          rcases way with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact h | exact (mk_swap _ _).trans h
      obtain ⟨b,c,eq,old,early,ph,co⟩:=acceptedSource fam ih added
      rcases in_mk_edge (eq.trans es.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (notOld old).elim
      · refine ⟨(endpoints (es ▸ newsub added)).1,forwardClock early ?_,ph,co⟩
        have h:=ph.1; unfold Adjacent at *; omega
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
def limited (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : Script :=
  withCuts (rear ∪ obRoofs H) (obJets H) fun p=>A (p.1+p.2)
theorem limitedFamily (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : ObFamily H (limited H rear A) := by
  refine ⟨rfl,Finset.subset_union_right,?_⟩
  intro t e hit
  obtain ⟨q,a,eq⟩:=Finset.mem_image.mp hit
  exact Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp a).1,eq⟩
theorem noLimit (H : ℕ) : limited H (obRear H) (fun _=>true)=oblique H := by
  simp [limited,withCuts,oblique]
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFenceFacts
end ObliqueFenceFacts
open ObliqueFenceFacts
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
private theorem ObliqueFenceFacts.histories (s : Script) {n t : ℕ} (le : n≤t) : (run s n).edges⊆(run s t).edges := by
  induction t,le using Nat.le_induction with
  | base => exact fun _ h=>h
  | succ t _ ih => exact ih.trans Finset.subset_union_left
theorem noFuture {s : Script} {n k : ℕ} {p q : Point}
    (add : mkEdge p q∈accepted s (n+1) (run s n)) (diag : isDiag (mkEdge p q)=true) :
    oppDiag (mkEdge p q)∉(run s k).edges := by
  let e:=mkEdge p q
  have freeE:=Finset.mem_filter.mp add
  have reject:=Finset.mem_filter.mp freeE.1
  have prior : oppDiag e∉(run s n).edges := fun h=>reject.2.2.2 ⟨diag,h⟩
  have other : oppDiag e∉accepted s (n+1) (run s n) := by
    intro h;exact freeE.2 ⟨diag,(Finset.mem_filter.mp h).1⟩
  have invert : oppDiag (oppDiag e)=e := by dsimp [e];rw [opp_mk,opp_mk]
  have dg:=opposite_is_diagonal diag
  by_cases smaller : k≤n
  · exact fun h=>prior (ObliqueFenceFacts.histories s smaller h)
  have after : n+1≤k := by omega
  induction k,after using Nat.le_induction with
  | base => exact fun h=>(Finset.mem_union.mp h).elim prior other
  | succ t ge ih =>
    intro h
    rcases Finset.mem_union.mp h with old|fresh
    · exact ih (by omega) old
    · have stop:=(Finset.mem_filter.mp (Finset.mem_filter.mp fresh).1).2.2.2
      have p0 : e∈(run s (n+1)).edges := Finset.mem_union_right _ add
      exact stop ⟨dg,invert ▸ ObliqueFenceFacts.histories s ge p0⟩
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem northDiagonalBorn (s : Seed) {h : ℕ} {c : ℤ} {a b : Point}
    (base : 5<c) (age : 3 ≤ s.r) (wall : sideDiagonal (2*s.H) a b)
    (right : 1<(northPlace s a).1) (cap : (northPlace s a).1+(northPlace s a).2<c)
    (stop : (northPlace s b).2≤2*(h:ℤ)-1) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s b).2+2 ∧
      mkEdge (northPlace s a) (northPlace s b)∈(run (oneSide h c) t).edges := by
  obtain ⟨x,y⟩:=a
  obtain ⟨X,Y⟩:=b
  have make (r : ℕ) (clock : 2*(r:ℤ)=2*(s.r:ℤ)-2+x) (next : X=x+1)
      (minr : 2≤r) (lit : pascal r (s.y+y)≠0) (dy : Y=y-1 ∨ Y=y+1) :
      ∃ t : ℕ, (t:ℤ)=(northPlace s (X,Y)).2+2 ∧
        mkEdge (northPlace s (x,y)) (northPlace s (X,Y))∈(run (oneSide h c) t).edges := by
    let z:=(northPlace s (x,y)).1
    let d:=Y-y
    have sz : r≤h := by dsimp [northPlace] at stop; omega
    have clip : z+2*(r:ℤ)-2<c := by dsimp [z,northPlace] at cap ⊢; omega
    have nz : pascal r (z-1)≠0 := by rwa [show z-1=s.y+y by dsimp [z,northPlace]; omega]
    have add:=northAtRow (h:=h) base minr sz right clip nz (d:=d) (by dsimp [d]; omega)
    refine ⟨2*r+1,by dsimp [northPlace]; omega,?_⟩
    convert add using 2 <;> apply Prod.ext <;> dsimp [z,d,northPlace] <;> omega
  rcases wall with ⟨x0,yl,yu,yodd,X1,dy⟩|⟨lo,hi,next,even,roof⟩
  · cases x0; cases X1
    exact make (s.r-1) (by dsimp; omega) (by rfl) (by omega) (rearLives s y yl yu yodd) dy
  · change 1≤x at lo; change x≤2*(s.H:ℤ) at hi
    change X=x+1 at next; change x%2=0 at even
    let d:=(x/2-1).toNat
    have di : (d:ℤ)=x/2-1 := Int.toNat_of_nonneg (by omega)
    have nz:=lipRows s d (by omega)
    apply make (s.r+d) (by omega) next (by omega)
    · rcases roof with ⟨l,_⟩|⟨u,_⟩
      · change y=(x-1)/2 at l
        rw [show y=(d:ℤ) by omega]; exact nz.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at u
        rw [show s.y+y=s.y+2*(s.H:ℤ)-d by omega]; exact nz.2
    · rcases roof with ⟨l,r⟩|⟨l,r⟩ <;> dsimp at l r <;> omega
theorem northEntryFromRim (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (base : 5<c) (age : 3 ≤ s.r) (inside : sideInside (2*s.H) q) (adj : Adjacent p q)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2<c)
    (qc : (northPlace s q).1+(northPlace s q).2<c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-1) (qs : (northPlace s q).2≤2*(h:ℤ)-1)
    (acceptedEdge : mkEdge (northPlace s p) (northPlace s q)∈
      accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    sideInside (2*s.H) p ∨ sideVertex (2*s.H) p := by
  by_cases ins : sideInside (2*s.H) p
  · exact Or.inl ins
  right
  by_contra outside
  obtain ⟨xx,yy,which⟩:=(sideBarrier (by omega) inside ins adj).resolve_left outside
  have diag : isDiag (mkEdge (northPlace s p) (northPlace s q))=true := by
    simp only [northPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) acceptedEdge diag
  have order {a b : Point} (wall : sideDiagonal (2*s.H) a b) : a.1≤b.1 := by
    unfold sideDiagonal at wall; omega
  rcases which with w|w
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w qr
      (by dsimp [northPlace] at pc qc o ⊢; omega) qs
    apply @ex n; rw [opp_mk,mk_swap]
    exact hit
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w pr
      (by dsimp [northPlace] at pc qc o ⊢; omega) ps
    apply @ex n; rw [opp_mk]
    exact hit
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem northVertexBorn (s : Seed) {h : ℕ} {c : ℤ} {w : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) w) (right : 1<(northPlace s w).1)
    (cap : (northPlace s w).1+(northPlace s w).2<c) (reach : (northPlace s w).2≤2*(h:ℤ)-2) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s w).2+2 ∧ northPlace s w∈vertices (run (oneSide h c) t).edges := by
  rcases wall with rear|roof
  · exact northRearSeen s base age big (by dsimp [northPlace] at reach; omega) rear right cap
  obtain ⟨x,y⟩:=w
  change 1≤x ∧ x≤2*(s.H:ℤ)+1 ∧ (y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2) at roof
  let i:=(x-1).toNat
  have ii : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
  by_cases far : i=2*s.H
  · have wy : y=s.H := by omega
    let j:=2*s.H-1
    have jv : (j:ℤ)=2*(s.H:ℤ)-1 := by dsimp [j]; omega
    have lip : sideLip s.H true (j+1)=(x,y) := by apply Prod.ext <;> dsimp [sideLip] <;> omega
    have oldr : 1<(northPlace s (sideLip s.H true j)).1 := by dsimp [northPlace,sideLip] at right ⊢; omega
    have oldc : (northPlace s (sideLip s.H true j)).1+(northPlace s (sideLip s.H true j)).2<c := by
      dsimp [northPlace,sideLip] at cap ⊢; omega
    have installed:=northRoofEdge (h:=h) (i:=j) s true base age
      (by dsimp [northPlace] at reach; omega) (by omega) oldr oldc
    refine ⟨2*s.r+j,by dsimp [northPlace]; omega,?_⟩
    rw [←lip]
    exact (bothVertices installed).2
  · have small : i<2*s.H := by omega
    have which : ∃ upper : Bool, sideLip s.H upper i=(x,y) := by
      rcases roof.2.2 with lower|upper
      · exact ⟨false,by apply Prod.ext <;> dsimp [sideLip] <;> omega⟩
      · exact ⟨true,by apply Prod.ext <;> dsimp [sideLip] <;> omega⟩
    obtain ⟨upper,loc⟩:=which
    have hot:=northRoofTip (h:=h) (i:=i) s upper base age
      (by dsimp [northPlace] at reach; omega) small (by rwa [loc]) (by rwa [loc])
    rw [loc] at hot
    obtain ⟨u,live⟩:=point_mem.mp hot
    exact ⟨2*s.r+i-1,by dsimp [northPlace]; omega,liveOld (s:=oneSide h c) rfl live⟩
theorem northKeepsDelayed (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (in0 : sideInside (2*s.H) p) (adj : Adjacent q p)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2<c) (qc : (northPlace s q).1+(northPlace s q).2<c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-2) (qs : (northPlace s q).2≤2*(h:ℤ)-2)
    (edge : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (tip : (northPlace s q,u)∈(run (oneSide h c) (t+1)).live)
    (lag : (northPlace s q).2<((t+1:ℕ):ℤ)-2) : sideInside (2*s.H) q := by
  rcases northEntryFromRim s base age in0 adj qr pr qc pc (by omega) (by omega)
      (mk_swap _ _ ▸ edge) with done|wall
  · exact done
  obtain ⟨n,y,seen⟩:=northVertexBorn s base age big wall qr qc qs
  have eq:=northWallClock (a:=n) (by omega) seen tip
  omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem liveInsideCap {h t : ℕ} {c : ℤ} {p u : Point}
    (live : (p,u)∈(run (oneSide h c) t).live) : p.1+p.2<c := by
  cases t with
  | zero => simp [run,initial,oneSide] at live
  | succ t => simpa only [oneSide,insideCap,decide_eq_true_eq] using (memArrivals.mp live).2.1
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
def NorthPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ q, sideInside (2*s.H) q ∧ northPlace s q=p
theorem northPocketJet {k t : ℕ} {x : ℤ} {q : Point}
    (early : (t+1)/2<2^k) (jet : columnJet t (x-1) (q.2+3,q.1-1))
    (right : 1<q.1) (width : q.1≤(t:ℤ)+1) (behind : q.1+q.2<level (t+1)) :
    NorthPocket k q := by
  have form:=jet.2.2
  obtain ⟨d,_,_,eq⟩:=form
  have xx:=congrArg Prod.fst eq
  have oct : Oct (q.2+3,q.1-1) := by dsimp [Oct] at xx ⊢; omega
  have lag : (q.2+3,q.1-1).1+(q.2+3,q.1-1).2<height (t+2) := by
    dsimp [height,level] at behind ⊢; omega
  obtain ⟨s,sz,done,v,inside,place⟩:=axialDepartureRoom early oct lag jet
  refine ⟨s,sz,done,v,inside,?_⟩
  have a:=congrArg Prod.fst place; have b:=congrArg Prod.snd place
  apply Prod.ext <;> dsimp [northPlace,Seed.translate] at a b ⊢ <;> omega
theorem northLeavesIntoRoom {h n k : ℕ} {c : ℤ} {p u q : Point}
    (base : 5<c) (size : n+2≤h) (early : n+3<2^k)
    (live : (p,u)∈(run (oneSide h c) (4+2*n+1)).live)
    (top : p.2=3+2*(n:ℤ)) (right : 1<p.1) (inside : 1<q.1)
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2))
    (northLag : q.2<4+2*(n:ℤ)) (slantLag : q.1+q.2<level (4+2*n+1+1)) :
    NorthPocket k q := by
  let t:=4+2*n
  have cap:=liveInsideCap live
  have bound:=(allTips _ _ _ _ _ live).1.1
  have hy:=topDirection live (by omega)
  have hd:=(allTips _ _ _ _ _ live).2
  rw [heading,if_neg (by omega)] at hd
  let d:=p.1-u.1
  have unit : d= -1 ∨ d=1 := by dsimp [d]; omega
  have nz : p.1-u.1≠0 := by omega
  have flight : q.1=p.1+d ∧ q.2=p.2 := by
    simp [branchDirs,hy,nz,Prod.ext_iff] at br
    dsimp [d] at *; omega
  have nbr:=(memArrivals.mp live).2.2.2
  have old:=((northNeighbor (h:=h) (c:=c) (t:=t) (q:=p) (u:=u) (by dsimp [t]; omega)
      (by dsimp [t]; omega) right (by dsimp [t]; omega)).mp nbr).1
  obtain ⟨v,prior⟩:=point_mem.mp old
  have clip:=liveInsideCap prior
  have ur : 1<u.1 := by
    by_contra off
    have ue : u=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [d] at unit ⊢ <;> omega
    exact oldWallQuiet (t:=t) (rearEven (h:=h) (c:=c) (n:=n) (by omega)) (ue ▸ old)
  have spot : northSite (4+2*n+1) p.1=p := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have occ : northSite (4+2*n+1) p.1∈points (run (oneSide h c) (4+2*n+1)) := by
    rw [spot]; exact point_mem.mpr ⟨u,live⟩
  have now:=northOddSigned (h:=h) (by omega) base n size p.1 right (by omega)
  rw [northBit,if_pos occ] at now
  have prevPt : northSite (4+2*n) u.1=u := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have prevMem : northSite (4+2*n) u.1∈points (run (oneSide h c) (4+2*n)) := by rw [prevPt]; exact old
  have prev:=northSigned (h:=h) (by omega) base n size u.1 ur (by omega)
  rw [northBit,if_pos prevMem] at prev
  apply northPocketJet (t:=t+1) (x:=p.1) (by dsimp [t]; omega) _ inside
    (by dsimp [t,d] at *; omega) slantLag
  refine ⟨by dsimp [t]; omega,?_,d,unit,?_,?_⟩
  · rw [show (t+1+1)/2=n+3 by dsimp [t]; omega,←now]; exact one_ne_zero
  · rw [show (t+1)/2=n+2 by dsimp [t]; omega,show p.1-1-d=u.1-1 by dsimp [d]; omega,←prev]
    exact one_ne_zero
  · apply Prod.ext <;> dsimp [d,t] at * <;> omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem slantOddRecord {h i j : ℕ} {c : ℤ} (jp : 0<j) (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0) :
    (pupil i j+(1,1),pupil i j)∈(run (oneSide h c) (nodeClock i j+1)).live := by
  let p:=pupil i j
  let t:=nodeClock i j
  have even : t%2=0 := by dsimp [t,nodeClock]; omega
  have high : p.1+p.2=level t := by dsimp [p,pupil,slantNode,t,nodeClock,level]; omega
  have high' : (p+(1,1)).1+(p+(1,1)).2=level (t+1) := by
    dsimp; unfold level at high ⊢; omega
  have cell:=slantCell h c i j size (by omega)
  rw [nodeValue,if_neg (by omega)] at cell
  have shifted:=slantAdvance (h:=h) even high (by dsimp [p,pupil,slantNode]; omega)
    (by dsimp [p,pupil,slantNode]; omega) cap
  have active : p+(1,1)∈points (run (oneSide h c) (t+1)) := by
    by_contra absent
    exact on (cell.symm.trans (shifted.symm.trans (if_neg absent)))
  obtain ⟨u,hl⟩:=point_mem.mp active
  have inc:=(maximalHeading (allTips _ _ _ _ _ hl).2 (oldEnd hl).2 high').2
  simp only [slantSteps,if_pos even,Finset.mem_singleton] at inc
  have ux:=congrArg Prod.fst inc
  have uy:=congrArg Prod.snd inc
  have eq : u=p := by apply Prod.ext <;> dsimp at ux uy ⊢ <;> omega
  simpa only [eq] using hl
theorem slantForwardLink {h i j : ℕ} {c : ℤ} (jp : 0<j) (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    mkEdge (pupil i j+(1,1)) (pupil i j+(1,1)+b)∈(run (oneSide h c) (nodeClock i j+1+1)).edges := by
  let p:=pupil i j
  let t:=nodeClock i j
  have hl:= slantOddRecord (h:=h) jp size cap on
  have br : b∈branchDirs ((p+(1,1)).1-p.1,(p+(1,1)).2-p.2) := by
    rcases step with rfl|rfl <;> simp [branchDirs]
  have raw:=offeredTurn (s:=oneSide h c) (t:=t+1+1) hl br
  have high : (p+(1,1)+b).1+(p+(1,1)+b).2=level (t+1+1) := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode,t,nodeClock,level] <;> omega
  have right : 1<(p+(1,1)+b).1 := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode] <;> omega
  have above : ((p+(1,1)+b).1-1)/2<(p+(1,1)+b).2 := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode] <;> omega
  apply Finset.mem_union_right
  exact (slantAccepted high right above).mpr raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem slantNELink {h i j : ℕ} {c : ℤ} (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) (on : Primary.cell i j≠0) :
    mkEdge (pupil i j) (pupil i j+(1,1))∈(run (oneSide h c) (nodeClock i j+1)).edges := by
  let p:=pupil i j
  let T:=nodeClock i j
  by_cases zero : j=0
  · subst j
    let k:=2*i+1
    have a : sideLip h false k=p := by apply Prod.ext <;> dsimp [p,pupil,slantNode,sideLip,k] <;> omega
    have b : sideLip h false (k+1)=p+(1,1) := by apply Prod.ext <;> dsimp [p,pupil,slantNode,sideLip,k] <;> omega
    have wall : mkEdge p (p+(1,1))∈(oneSide h c).walls := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by dsimp [k,nodeClock] at size ⊢; omega),by rw [a,b]⟩
    exact wallsRemain _ _ wall
  · have jp : 0<j := by omega
    have cell:=slantCell h c i j size cap
    rw [nodeValue,if_neg zero] at cell
    have active : p∈points (run (oneSide h c) T) := by
      by_contra off; exact on (cell.symm.trans (if_neg off))
    obtain ⟨u,hl⟩:=point_mem.mp active
    have high : p.1+p.2=level T := by dsimp [p,T,pupil,slantNode,nodeClock,level]; omega
    have step : (1,1)∈slantSteps T := by simp [slantSteps,show T%2=0 by dsimp [T,nodeClock]; omega]
    have raw:=offeredTurn (s:=oneSide h c) (t:=T+1) hl (slantTurns hl high step)
    apply Finset.mem_union_right
    apply (slantAccepted (u:=p) (q:=p+(1,1)) (by dsimp [p,pupil,slantNode,T,nodeClock,level]; omega)
      (by dsimp [p,pupil,slantNode]; omega) (by dsimp [p,pupil,slantNode]; omega)).mpr raw
theorem slantVirtualNorth {h i : ℕ} {c : ℤ} (size : nodeClock i 0+2≤2*h)
    (cap : (pupil i 0).1+(pupil i 0).2+2<c) :
    mkEdge (pupil i 0+(1,1)) (pupil i 0+(1,1)+(0,1))∈(run (oneSide h c) (nodeClock i 0+1+1)).edges := by
  let p:=pupil i 0+(1,1)
  let T:=nodeClock i 0+1+1
  have src : ((T:ℤ)-1,(T:ℤ)/2-1)=p := by apply Prod.ext <;> dsimp [T,p,pupil,slantNode,nodeClock] <;> omega
  have dst : ((T:ℤ)-1,(T:ℤ)/2)=p+(0,1) := by apply Prod.ext <;> dsimp [T,p,pupil,slantNode,nodeClock] <;> omega
  have jet : mkEdge p (p+(0,1))∈oneJet h T c := by
    unfold oneJet
    rw [if_pos ⟨by dsimp [T,nodeClock]; omega,size,by dsimp [T,nodeClock]; omega,
      by dsimp [T,pupil,slantNode,nodeClock] at cap ⊢; omega⟩,src,dst]
    exact Finset.mem_singleton_self _
  have raw : mkEdge p (p+(0,1))∈offers (oneSide h c) T (run (oneSide h c) (nodeClock i 0+1)) :=
    Finset.mem_union_right _ jet
  apply Finset.mem_union_right
  apply (slantAccepted (u:=p) (q:=p+(0,1)) (by dsimp [p,pupil,slantNode,nodeClock,level]; omega)
    (by dsimp [p,pupil,slantNode]; omega) (by dsimp [p,pupil,slantNode]; omega)).mpr raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
def slantPlace (s : Seed) (p : Point) : Point :=
  (2*(s.U:ℤ)+s.V+s.H+2+p.1,(s.U:ℤ)+2*s.V+s.H+p.2)
theorem slantCardinalLink {h i j : ℕ} {c : ℤ} (size : nodeClock i j+2≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    mkEdge (pupil i j+(1,1)) (pupil i j+(1,1)+b)∈(run (oneSide h c) (nodeClock i j+1+1)).edges := by
  by_cases zero : j=0
  · subst j; rcases step with rfl|rfl
    · let k:=2*i+2
      have a : sideLip h false k=pupil i 0+(1,1) := by
        apply Prod.ext <;> dsimp [pupil,slantNode,sideLip,k] <;> omega
      have b : sideLip h false (k+1)=pupil i 0+(1,1)+(1,0) := by
        apply Prod.ext <;> dsimp [pupil,slantNode,sideLip,k] <;> omega
      apply wallsRemain
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by dsimp [k,nodeClock] at size ⊢; omega),by rw [a,b]⟩
    · exact slantVirtualNorth size cap
  · exact slantForwardLink (by omega) (by omega) cap on b step
theorem slantRearEdge (s : Seed) {h k : ℕ} {c : ℤ} (ik : k<s.H)
    (size : s.r+1≤h)
    (cap : (slantPlace s (k,(s.H:ℤ)-1-k)).1+(slantPlace s (k,(s.H:ℤ)-1-k)).2<c)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    let p:=slantPlace s (k,(s.H:ℤ)-1-k)
    mkEdge p (p+b)∈(run (oneSide h c) (2*(s.r+1))).edges := by
  dsimp only
  let I:=s.U+k
  let J:=s.V+(s.H-1-k)
  have low : k+(s.H-1-k)+1=s.H := by omega
  have nz:=Primary.rearRow s.h s.u s.v k (s.H-1-k) low
  change Primary.cell I J=Primary.cell s.u s.v at nz
  have eq : pupil I J+(1,1)=slantPlace s (k,(s.H:ℤ)-1-k) := by
    apply Prod.ext <;> dsimp [I,J,pupil,slantNode,slantPlace] <;> omega
  have clock : nodeClock I J+1+1=2*(s.r+1) := by dsimp [I,J,nodeClock,Seed.r]; omega
  have co : (pupil I J).1+(pupil I J).2+2<c := by rw [←eq] at cap; dsimp at cap; omega
  have got:=slantCardinalLink (h:=h) (i:=I) (j:=J) (by omega) co (nz ▸ s.alive) b step
  rw [eq,clock] at got; exact got
theorem slantRoofEdge (s : Seed) {h i : ℕ} {c : ℤ} (low : Bool) (range : i<2*s.H)
    (limit : 2*(s.r+1)+i+1≤2*h)
    (cap : let p:=obLip s.H i; let q:=slantPlace s (if low then p.swap else p); q.1+q.2<c) :
    let f : Point→Point := fun p => if low then p.swap else p
    mkEdge (slantPlace s (f (obLip s.H i))) (slantPlace s (f (obLip s.H (i+1))))∈
      (run (oneSide h c) (2*(s.r+1)+i+1)).edges := by
  let d:=i/2
  let I:=s.U+(if low then s.H else d)
  let J:=s.V+(if low then d else s.H)
  let f : Point→Point := fun p => if low then p.swap else p
  let p:=slantPlace s (f (obLip s.H i))
  let q:=slantPlace s (f (obLip s.H (i+1)))
  have lit:=Primary.lipRows s d (by dsimp [d]; omega)
  have nz : Primary.cell I J≠0 := by
    have row : I+J=s.r+d := by cases low <;> dsimp [I,J,Seed.r] <;> omega
    unfold Primary.cell
    rw [row]
    cases low
    · rw [show (I:ℤ)-J=s.y+d by dsimp [I,J,Seed.y]; omega]; exact lit.1
    · rw [show (I:ℤ)-J=s.y+2*s.H-d by dsimp [I,J,Seed.y]; omega]; exact lit.2
  have T : nodeClock I J=2*(s.r+d+1) := by cases low <;> dsimp [I,J,nodeClock,Seed.r] <;> omega
  change mkEdge p q∈_
  change p.1+p.2<c at cap
  by_cases even : i%2=0
  · have pe : pupil I J=p := by
      cases low <;> apply Prod.ext <;> dsimp [p,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have qe : pupil I J+(1,1)=q := by
      cases low <;> apply Prod.ext <;> dsimp [q,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have time : nodeClock I J+1=2*(s.r+1)+i+1 := by dsimp [d] at T; omega
    have got:=slantNELink (h:=h) (by omega : nodeClock I J≤2*h) (by rwa [pe]) nz
    rwa [qe,pe,time] at got
  · let b : Point := if low then (0,1) else (1,0)
    have pe : pupil I J+(1,1)=p := by
      cases low <;> apply Prod.ext <;> dsimp [p,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have qe : pupil I J+(1,1)+b=q := by
      cases low <;> apply Prod.ext <;> dsimp [q,f,d,b,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have time : nodeClock I J+1+1=2*(s.r+1)+i+1 := by dsimp [d] at T; omega
    have co : (pupil I J).1+(pupil I J).2+2<c := by rw [←pe] at cap; dsimp at cap; omega
    have got:=slantCardinalLink (h:=h) (by omega : nodeClock I J+2≤2*h) co nz b (by cases low <;> simp [b])
    rwa [qe,pe,time] at got
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantAddressesFacts
end SlantAddressesFacts
open SlantAddressesFacts
open RoomSource.Seed RoomSource.Frontier Primary
def SlantPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, obInside s.H w ∧ slantPlace s w=p
def SlantPocketOrRim (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, (obInside s.H w ∨ obVertex s.H w) ∧ slantPlace s w=p
private theorem SlantAddressesFacts.lipCoords {i j : ℕ} (lip : Lip i j) :
    i=lip.toSeed.U+lip.d ∧ j=lip.toSeed.V+lip.toSeed.H ∧ lip.toSeed.r=lip.start := by
  obtain ⟨n,u,v,d,b,ix,jy,seed⟩:=lip
  dsimp [Lip.toSeed,Seed.U,Seed.V,Seed.H,Seed.r,Lip.start,Lip.half] at *
  rw [pow_succ]
  constructor
  · rw [ix]; ring
  · constructor
    · rw [jy]; ring
    · ring
theorem slantInsideAddress {i j k : ℕ} (ip : 0 < i) (jp : 0<j) (live : Primary.cell i j≠0)
    (prior : Primary.cell (i-1) j≠0) (early : i+j<2^k) :
    SlantPocketOrRim k (pupil i j+(1,-1)) := by
  obtain ⟨l⟩:=locate ip jp live prior
  let s:=l.toSeed
  have args:=lipCoords l
  have place : i=s.U+l.d ∧ j=s.V+s.H := ⟨args.1,args.2.1⟩
  have small : 0<l.d ∧ l.d<s.H := l.inner
  refine ⟨s,by omega,by rw [show s.r=l.start from args.2.2]; exact finishesBy l early,
    (2*(l.d:ℤ)+1,(s.H:ℤ)+l.d-1),?_,?_⟩
  · change obInside (s.H:ℤ) _ ∨ obVertex (s.H:ℤ) _
    dsimp [obInside,obVertex,obRim]; omega
  · apply Prod.ext <;> dsimp [slantPlace,pupil,slantNode] <;> omega
theorem slantMirrorPocket {k : ℕ} {p : Point} (inside : SlantPocketOrRim k p) :
    SlantPocketOrRim k (p.2+2,p.1-2) := by
  obtain ⟨s,sz,ending,w,what,rfl⟩:=inside
  have clock : s.swap.r=s.r := by change s.V+s.U+s.H=s.U+s.V+s.H; omega
  refine ⟨s.swap,sz,by rwa [clock],w.swap,?_,?_⟩
  · change obInside (s.H:ℤ) w.swap ∨ obVertex (s.H:ℤ) w.swap
    rcases w with ⟨x,y⟩; dsimp [obInside,obVertex,obRim] at what ⊢; omega
  · change ((2*(s.V:ℤ)+s.U+s.H+2+w.2),(s.V:ℤ)+2*s.U+s.H+w.1)=_
    apply Prod.ext <;> dsimp [slantPlace] <;> omega
theorem slantInsideAddressMirror {i j k : ℕ} (ip : 0 < i) (jp : 0<j) (live : Primary.cell i j≠0)
    (prior : Primary.cell i (j-1)≠0) (early : i+j<2^k) :
    SlantPocketOrRim k (pupil i j+(-1,1)) := by
  have A:=slantInsideAddress jp ip (cellSwap _ _ ▸ live) (cellSwap _ _ ▸ prior) (by omega : j+i<2^k)
  have B:=slantMirrorPocket A
  convert B using 1
  apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem slantDiagonalBorn (s : Seed) {h : ℕ} {c : ℤ} {a b : Point}
    (wall : obDiagonal s.H a b) (range : c≤3*(h:ℤ))
    (cap : (slantPlace s a).1+(slantPlace s a).2<c) :
    ∃ t, mkEdge (slantPlace s a) (slantPlace s b)∈(run (oneSide h c) t).edges := by
  obtain ⟨x,y⟩:=a; obtain ⟨X,Y⟩:=b
  have use (i j : ℕ) (pe : pupil i j=slantPlace s (x,y)) (next : X=x+1 ∧ Y=y+1)
      (bit : Primary.cell i j≠0) :
      ∃ t, mkEdge (slantPlace s (x,y)) (slantPlace s (X,Y))∈(run (oneSide h c) t).edges := by
    have co : (pupil i j).1+(pupil i j).2<c := by rwa [pe]
    have stop : nodeClock i j≤2*h := by dsimp [pupil,slantNode,nodeClock] at co ⊢; omega
    have qe : pupil i j+(1,1)=slantPlace s (X,Y) := by
      rw [pe]; apply Prod.ext <;> dsimp [slantPlace] <;> omega
    refine ⟨nodeClock i j+1,?_⟩
    have edge:=slantNELink stop co bit
    rwa [qe,pe] at edge
  rcases wall with front|front
  · change 0≤x ∧ x<2*(s.H:ℤ) ∧ x%2=0 ∧ y=s.H+x/2 ∧ X=x+1 ∧ Y=y+1 at front
    let d:=(x/2).toNat
    have di : (d:ℤ)=x/2 := Int.toNat_of_nonneg (by omega)
    have row:=lipRows s d (by omega)
    apply use (s.U+d) (s.V+s.H) (by apply Prod.ext <;> dsimp [pupil,slantNode,slantPlace] <;> omega) (by omega)
    unfold Primary.cell
    rw [show s.U+d+(s.V+s.H)=s.r+d by dsimp [Seed.r]; omega,
      show ((s.U+d:ℕ):ℤ)-((s.V+s.H:ℕ):ℤ)=s.y+d by dsimp [Seed.y]; omega]; exact row.1
  · change 0≤y ∧ y<2*(s.H:ℤ) ∧ y%2=0 ∧ x=s.H+y/2 ∧ Y=y+1 ∧ X=x+1 at front
    let d:=(y/2).toNat
    have di : (d:ℤ)=y/2 := Int.toNat_of_nonneg (by omega)
    have row:=lipRows s d (by omega)
    apply use (s.U+s.H) (s.V+d) (by apply Prod.ext <;> dsimp [pupil,slantNode,slantPlace] <;> omega) (by omega)
    unfold Primary.cell
    rw [show s.U+s.H+(s.V+d)=s.r+d by dsimp [Seed.r]; omega,
      show ((s.U+s.H:ℕ):ℤ)-((s.V+d:ℕ):ℤ)=s.y+2*s.H-d by dsimp [Seed.y]; omega]; exact row.2
theorem slantEntryFromRim (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (range : c≤3*(h:ℤ)) (inside : obInside s.H q) (adj : Adjacent p q)
    (pc : (slantPlace s p).1+(slantPlace s p).2<c)
    (qc : (slantPlace s q).1+(slantPlace s q).2<c)
    (acceptedEdge : mkEdge (slantPlace s p) (slantPlace s q)∈
      accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    obInside s.H p ∨ obVertex s.H p := by
  by_cases inner : obInside s.H p
  · exact Or.inl inner
  right
  by_contra outside
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  obtain ⟨xx,yy,which⟩:=(obBarrier (by omega) inside inner adj).resolve_left outside
  have diag : isDiag (mkEdge (slantPlace s p) (slantPlace s q))=true := by
    simp only [slantPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) acceptedEdge diag
  have order {a b : Point} (wall : obDiagonal s.H a b) : a.1≤b.1 ∧ a.2≤b.2 := by
    rcases wall with w|w <;> dsimp [roofDiagonal] at w <;> omega
  rcases which with w|w
  · have o:=order w
    obtain ⟨n,edge⟩:=slantDiagonalBorn s w range (by dsimp [slantPlace] at pc qc o ⊢; omega)
    apply @ex n; rw [opp_mk]; exact edge
  · have o:=order w
    obtain ⟨n,edge⟩:=slantDiagonalBorn s w range (by dsimp [slantPlace] at pc qc o ⊢; omega)
    apply @ex n; rw [opp_mk,mk_swap]; exact edge
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem slantVertexBorn (s : Seed) {h : ℕ} {c : ℤ} {w : Point}
    (range : c≤3*(h:ℤ)) (cap : (slantPlace s w).1+(slantPlace s w).2<c)
    (wall : obVertex s.H w) : ∃ t, (slantPlace s w).1+(slantPlace s w).2=level t ∧
      slantPlace s w∈vertices (run (oneSide h c) t).edges := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  let S:=2*(s.r+1)
  have top (t : ℕ) (a : level t<c) : t≤2*h := by unfold level at a; omega
  have lowerRear (z : Point) (z0 : 0≤z.1 ∧ 0≤z.2) (sum : z.1+z.2=s.H-1)
      (cut : (slantPlace s z).1+(slantPlace s z).2<c) :
      slantPlace s z∈vertices (run (oneSide h c) (S-1)).edges := by
    let k:=z.1.toNat
    have kk : (k:ℤ)=z.1 := Int.toNat_of_nonneg z0.1
    let I:=s.U+k
    let J:=s.V+(s.H-1-k)
    have ik : k+(s.H-1-k)+1=s.H := by omega
    have coeff:=rearRow s.h s.u s.v k (s.H-1-k) ik
    change Primary.cell I J=Primary.cell s.u s.v at coeff
    have pe : pupil I J+(1,1)=slantPlace s z := by
      apply Prod.ext <;> dsimp [I,J,pupil,slantNode,slantPlace] <;> omega
    have time : nodeClock I J+1=S-1 := by dsimp [I,J,nodeClock,S,Seed.r]; omega
    have low : (pupil I J).1+(pupil I J).2<c := by rw [←pe] at cut; dsimp at cut; omega
    have stop : nodeClock I J≤2*h := by dsimp [pupil,slantNode,nodeClock] at low ⊢; omega
    have seen:=(bothVertices (slantNELink stop low (coeff ▸ s.alive))).2
    rwa [pe,time] at seen
  have upperRear (z : Point) (z0 : 0≤z.1 ∧ 0≤z.2) (sum : z.1+z.2=s.H)
      (cut : (slantPlace s z).1+(slantPlace s z).2<c) :
      slantPlace s z∈vertices (run (oneSide h c) S).edges := by
    have height : (slantPlace s z).1+(slantPlace s z).2=level S := by dsimp [S,slantPlace,level,Seed.r]; omega
    have stop : s.r+1≤h := by have lim:=top S (height ▸ cut); dsimp [S] at lim; omega
    have pred : ∃ k : ℕ, ∃ b : Point, k<s.H ∧ (b=(1,0) ∨ b=(0,1)) ∧
        ((k:ℤ),(s.H:ℤ)-1-k)+b=z := by
      by_cases zero : z.1=0
      · exact ⟨0,(0,1),hp,Or.inr rfl,by apply Prod.ext <;> dsimp <;> omega⟩
      · let k:=(z.1-1).toNat
        have kv : (k:ℤ)=z.1-1 := Int.toNat_of_nonneg (by omega)
        exact ⟨k,(1,0),by omega,Or.inl rfl,by apply Prod.ext <;> dsimp <;> omega⟩
    obtain ⟨k,b,small,dir,eq⟩:=pred
    let p : Point := (k,(s.H:ℤ)-1-k)
    have shifted : slantPlace s p+b=slantPlace s z := by
      rw [←eq]; apply Prod.ext <;> dsimp [slantPlace,p] <;> ring
    have sub : (slantPlace s p).1+(slantPlace s p).2<c := by
      rw [←shifted] at cut; rcases dir with rfl|rfl <;> dsimp at cut <;> omega
    have edge:=slantRearEdge (h:=h) s small stop sub b dir
    exact shifted ▸ (bothVertices edge).2
  rcases wall with ⟨x,y,row|row⟩|roof|roof
  · exact ⟨S-1,by dsimp [S,slantPlace,level,Seed.r]; omega,lowerRear w ⟨x,y⟩ row cap⟩
  · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r]; omega,upperRear w ⟨x,y⟩ row cap⟩
  case inr.inl =>
    let i:=w.1.toNat
    have ii : (i:ℤ)=w.1 := Int.toNat_of_nonneg roof.1
    have wh : obLip s.H i=w := by apply Prod.ext <;> dsimp [obLip,obRim] at roof ⊢ <;> omega
    by_cases zero : i=0
    · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega,
        upperRear w (by dsimp [obRim] at roof; omega) (by dsimp [obRim] at roof; omega) cap⟩
    · have hh : (slantPlace s w).1+(slantPlace s w).2=level (S+i) := by
        dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega
      have bound : S+i≤2*h := top _ (hh ▸ cap)
      have cur : i-1+1=i := by omega
      have co : (slantPlace s (obLip s.H (i-1))).1+(slantPlace s (obLip s.H (i-1))).2<c := by
        dsimp [slantPlace,obLip,obRim] at cap roof ⊢; omega
      have e:=slantRoofEdge (h:=h) (i:=i-1) (c:=c) s false (by dsimp [obRim] at roof; omega)
        (by dsimp [S] at bound; omega) co
      dsimp only [Bool.false_eq_true,if_false] at e
      rw [cur,wh,show 2*(s.r+1)+(i-1)+1=S+i by dsimp [S]; omega] at e
      exact ⟨S+i,hh,(bothVertices e).2⟩
  case inr.inr =>
    let i:=w.2.toNat
    have ii : (i:ℤ)=w.2 := Int.toNat_of_nonneg roof.1
    have wh : (obLip s.H i).swap=w := by apply Prod.ext <;> dsimp [obLip,obRim] at roof ⊢ <;> omega
    by_cases zero : i=0
    · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega,
        upperRear w (by dsimp [obRim] at roof; omega) (by dsimp [obRim] at roof; omega) cap⟩
    · have hh : (slantPlace s w).1+(slantPlace s w).2=level (S+i) := by
        dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega
      have bound : S+i≤2*h := top _ (hh ▸ cap)
      have cur : i-1+1=i := by omega
      have co : (slantPlace s (obLip s.H (i-1)).swap).1+(slantPlace s (obLip s.H (i-1)).swap).2<c := by
        dsimp [slantPlace,obLip,obRim] at cap roof ⊢; omega
      have e:=slantRoofEdge (h:=h) (i:=i-1) (c:=c) s true (by dsimp [obRim] at roof; omega)
        (by dsimp [S] at bound; omega) co
      dsimp only [if_true] at e
      rw [cur,wh,show 2*(s.r+1)+(i-1)+1=S+i by dsimp [S]; omega] at e
      exact ⟨S+i,hh,(bothVertices e).2⟩
theorem slantKeepsDelayed (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (in0 : obInside s.H p) (adj : Adjacent q p)
    (pc : (slantPlace s p).1+(slantPlace s p).2<c) (qc : (slantPlace s q).1+(slantPlace s q).2<c)
    (edge : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (tip : (slantPlace s q,u)∈(run (oneSide h c) (t+1)).live)
    (lag : (slantPlace s q).1+(slantPlace s q).2<level (t+1)) : obInside s.H q := by
  rcases slantEntryFromRim s range in0 adj qc pc (mk_swap _ _ ▸ edge) with done|wall
  · exact done
  obtain ⟨n,l,seen⟩:=slantVertexBorn s range qc wall
  have eq:=slantWallClock (a:=n) l seen tip
  rw [eq] at lag; omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem replaceArrival {s : Script} {earlier added : Finset Edge} {p u w : Point}
    (some : (p,w)∈arrivals s earlier added) (neighbor : u∈neighbors added p) :
    (p,u)∈arrivals s earlier added := by
  obtain ⟨old,ok,one,_⟩:=memArrivals.mp some
  exact memArrivals.mpr ⟨old,ok,one,neighbor⟩
theorem northOddFrom {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x d : ℤ) (unit : d=1 ∨ d= -1) (right : 1<x)
    (source : 1<x-d) (cap : x+3+2*(n:ℤ)<c)
    (now : pascal (n+3) (x-1)≠0) (before : pascal (n+2) (x-d-1)≠0) :
    ((x,3+2*(n:ℤ)),(x-d,2+2*(n:ℤ)))∈(run (oneSide h c) (4+2*n+1)).live := by
  let t:=4+2*n
  let q:=northSite (t+1) x
  let p:=northSite t (x-d)
  have cap' : x-d+2+2*(n:ℤ)<c := by omega
  have earlier:=northEvenRecord size start n stop (x-d) source cap' before
  have pe : p=(x-d,2+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have qe : q=(x,3+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [q,northSite,t] <;> omega
  have active : q∈points (run (oneSide h c) (t+1)) := by
    by_contra off
    exact now ((northOddSigned size start n stop x right cap).symm.trans (if_neg off))
  have step : q-p∈northSteps t := by
    have ev : t%2=0 := by dsimp [t]; omega
    rcases unit with rfl|rfl <;> simp [northSteps,ev,Prod.ext_iff,q,p,northSite,t]
  obtain ⟨w,live⟩:=point_mem.mp active
  have bound:=(allTips _ _ _ _ _ live).1.1
  have nbr:= (northNeighbor (h:=h) (c:=c) (t:=t) (q:=q) (u:=p) (by dsimp [t]; omega)
    (by dsimp [q,northSite]; omega) right (by dsimp [q,northSite] at bound ⊢; omega)).mpr
      ⟨pe ▸ point_mem.mpr ⟨_,earlier⟩,step⟩
  have result : (q,p)∈(run (oneSide h c) (t+1)).live := replaceArrival live nbr
  simpa only [qe,pe] using result
theorem lastEdgeBehind {h t : ℕ} {c : ℤ} {p q : Point}
    (edge : mkEdge p q∈(run (oneSide h c) (t+1)).edges) :
    (p.1≤1 ∧ q.1≤1) ∨ (onLip p ∧ onLip q) ∨
    (p.2≤(t:ℤ)-2 ∧ p.1+p.2≤level t) ∨ (q.2≤(t:ℤ)-2 ∧ q.1+q.2≤level t) := by
  rcases Finset.mem_union.mp edge with old|added
  · rcases oldSegment old with rear|roof|both
    · exact Or.inl rear
    · exact Or.inr (Or.inl roof)
    · exact Or.inr (Or.inr (Or.inl both.1.2))
  · obtain ⟨hf,_⟩:=Finset.mem_filter.mp added
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    obtain ⟨a,b,eq,_,bound,_⟩:=offerOrigin (liveColor h c t) raw
    rcases in_mk_edge eq with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact Or.inr (Or.inr (Or.inl bound))
    · exact Or.inr (Or.inr (Or.inr bound))
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem slantEvenFrom {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (size : nodeClock i j≤2*h) (cap : (pupil i j).1+(pupil i j).2<c)
    (on : Primary.cell i j≠0) (d : Point)
    (parent : (d=(1,0) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ Primary.cell i (j-1)≠0)) :
    (pupil i j,pupil i j-d)∈(run (oneSide h c) (nodeClock i j)).live := by
  let p:=pupil i j
  let T:=nodeClock i j
  let t:=T-1
  have back : t+1=T := by dsimp [t,T,nodeClock]; omega
  have odd : t%2≠0 := by dsimp [t,T,nodeClock]; omega
  have sz : 4≤T := by dsimp [T,nodeClock]; omega
  have high : p.1+p.2=level (t+1) := by rw [back]; dsimp [p,T,pupil,slantNode,nodeClock,level]; omega
  have right : 1<p.1 := by dsimp [p,pupil,slantNode]; omega
  have above : (p.1-1)/2<p.2 := by dsimp [p,pupil,slantNode]; omega
  have active : p∈points (run (oneSide h c) (t+1)) := by
    rw [back]
    by_contra off
    have cell:= slantCell h c i j size cap
    rw [nodeValue,if_neg (by omega)] at cell
    exact on (cell.symm.trans (if_neg off))
  obtain ⟨v,live⟩:=point_mem.mp active
  have nbr : p-d∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) p := by
    apply (slantNeighbor high right above).mpr
    rcases parent with ⟨rfl,ip,lit⟩|⟨rfl,lit⟩
    · left
      have old:=slantOddRecord (h:=h) (i:=i-1) (j:=j) (c:=c) jp
        (by dsimp [nodeClock] at size ⊢; omega)
        (by dsimp [pupil,slantNode] at cap ⊢; omega) lit
      have tm : nodeClock (i-1) j+1=t := by dsimp [nodeClock,t,T]; omega
      have pe : pupil (i-1) j+(1,1)=p-(1,0) := by
        apply Prod.ext <;> dsimp [p,pupil,slantNode] <;> omega
      rw [tm,pe] at old
      exact ⟨point_mem.mpr ⟨_,old⟩,by simp [slantSteps,odd]⟩
    · by_cases first : j=1
      · right
        subst j
        have je : oneJet h (t+1) c={mkEdge ((T:ℤ)-1,(T:ℤ)/2-1) ((T:ℤ)-1,(T:ℤ)/2)} := by
          rw [back]; unfold oneJet
          rw [if_pos ⟨sz,size,by dsimp [T,nodeClock]; omega,by dsimp [T,nodeClock,pupil,slantNode] at cap ⊢; omega⟩]
        have a : p-(0,1)=((T:ℤ)-1,(T:ℤ)/2-1) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode,T,nodeClock] <;> omega
        have b : p=((T:ℤ)-1,(T:ℤ)/2) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode,T,nodeClock] <;> omega
        rw [je,Finset.mem_singleton,a,b]
      · left
        have old:=slantOddRecord (h:=h) (i:=i) (j:=j-1) (c:=c) (by omega)
          (by dsimp [nodeClock] at size ⊢; omega)
          (by dsimp [pupil,slantNode] at cap ⊢; omega) lit
        have tm : nodeClock i (j-1)+1=t := by dsimp [nodeClock,t,T]; omega
        have pe : pupil i (j-1)+(1,1)=p-(0,1) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode] <;> omega
        rw [tm,pe] at old
        exact ⟨point_mem.mpr ⟨_,old⟩,by simp [slantSteps,odd]⟩
  have hl : (p,p-d)∈(run (oneSide h c) (t+1)).live := replaceArrival live nbr
  simpa only [back] using hl
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCoverageFacts
end SlantCoverageFacts
open SlantCoverageFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem SlantCoverageFacts.axisBit (j : ℕ) : Primary.cell j 0=1 := by
  induction j using Nat.strong_induction_on with
  | h j old =>
    by_cases zero : j=0
    · subst j; rfl
    · have step : Primary.cell j 0=Primary.cell (j/2) 0 := stripEven j 0
      exact step.trans (old (j/2) (by omega))
private theorem SlantCoverageFacts.cellParents {i j : ℕ} (ip : 0 < i) (jp : 0 < j) (on : Primary.cell i j≠0) :
    Primary.cell (i-1) j≠0 ∨ Primary.cell i (j-1)≠0 := by
  have recu : Primary.cell i j=Primary.cell (i-1) j+Primary.cell i (j-1) := by
    unfold Primary.cell
    rw [show i+j=(i+j-1)+1 by omega]
    change pascal (i+j-1) (_-1)+pascal (i+j-1) (_+1)=_
    congr 1 <;> congr 1 <;> omega
  by_contra! both
  exact on (by rw [recu,both.1,both.2,add_zero])
private theorem SlantCoverageFacts.sameIncoming {s : Script} {T : ℕ} {p u v : Point} (pos : 0<T)
    (a : (p,u)∈(run s T).live) (b : (p,v)∈(run s T).live) : u=v := by
  cases T with
  | zero => omega
  | succ t =>
    obtain ⟨_,_,one,m⟩:=memArrivals.mp a
    obtain ⟨_,_,_,m'⟩:=memArrivals.mp b
    obtain ⟨w,eq⟩:=Finset.card_eq_one.mp one
    rw [eq,Finset.mem_singleton] at m m'; exact m.trans m'.symm
theorem removeSlantRim {h k t : ℕ} {c : ℤ} {p v : Point} (range : c≤3*(h:ℤ))
    (cap : p.1+p.2<c) (live : (p,v)∈(run (oneSide h c) t).live) (lag : p.1+p.2<level t)
    (whereAt : SlantPocketOrRim k p) : SlantPocket k p := by
  obtain ⟨s,big,done,w,inw|rim,rfl⟩:=whereAt
  · exact ⟨s,big,done,w,inw,rfl⟩
  · obtain ⟨n,lev,seen⟩:=slantVertexBorn s range cap rim
    have eq:=slantWallClock (a:=n) lev seen live
    rw [eq] at lag; exact False.elim (by omega)
theorem slantLeavesIntoRoom {h r k : ℕ} {c : ℤ} {p u q v : Point}
    (size : r≤h) (early : r≤2^k) (range : c≤3*(h:ℤ))
    (live : (p,u)∈(run (oneSide h c) (2*r)).live) (high : p.1+p.2=level (2*r))
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2)) (next : (q,v)∈(run (oneSide h c) (2*r+1)).live)
    (northLag : q.2<((2*r+1:ℕ):ℤ)-2) (slantLag : q.1+q.2<level (2*r+1)) :
    SlantPocket k q := by
  obtain ⟨i,j,jp,T,loc,on⟩:=slantAddress size high live
  have cap : p.1+p.2<c := by
    cases n : 2*r with
    | zero => rw [n] at live; simp [run,initial,oneSide] at live
    | succ a => rw [n] at live; simpa [oneSide,insideCap] using (memArrivals.mp live).2.1
  have qc : q.1+q.2<c := by simpa [oneSide,insideCap] using (memArrivals.mp next).2.1
  have er : i+j<2^k := by dsimp [nodeClock] at T; omega
  have parent (d : Point) (pr : (d=(1,0) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ Primary.cell i (j-1)≠0)) : u=p-d := by
    have recd:=slantEvenFrom (h:=h) jp (by omega) (by rwa [loc]) on d pr
    rw [loc,T] at recd
    exact sameIncoming (by dsimp [nodeClock] at T; omega) live recd
  have horizontal (ip : 0 < i) (pr : Primary.cell (i-1) j≠0) : SlantPocketOrRim k q := by
    have inc:=parent (1,0) (Or.inl ⟨rfl,ip,pr⟩)
    rw [inc] at br
    have head : q=p+(1,-1) := by
      simp [branchDirs,Prod.ext_iff] at br
      apply Prod.ext <;> dsimp <;> unfold level at high slantLag <;> omega
    rw [head,←loc]; exact slantInsideAddress ip jp on pr er
  have vertical (pr : Primary.cell i (j-1)≠0) : SlantPocketOrRim k q := by
    have inc:=parent (0,1) (Or.inr ⟨rfl,pr⟩)
    rw [inc] at br
    have head : q=p+(-1,1) := by
      simp [branchDirs,Prod.ext_iff] at br
      apply Prod.ext <;> dsimp <;> unfold level at high slantLag <;> omega
    by_cases ip : 0 < i
    · rw [head,←loc]; exact slantInsideAddressMirror ip jp on pr er
    · have byy:=congrArg Prod.snd loc
      have qy:=congrArg Prod.snd head
      dsimp [pupil,slantNode] at byy qy
      dsimp [nodeClock] at T
      exact False.elim (by omega)
  apply removeSlantRim range qc next slantLag
  by_cases ip : 0 < i
  · rcases cellParents ip jp on with west|south
    · exact horizontal ip west
    · exact vertical south
  · have z : i=0 := by omega
    apply vertical
    rw [z,cellSwap,axisBit]; exact one_ne_zero
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem parentOfDelayed {h t : ℕ} {c : ℤ} {q p : Point}
    (live : (q,p)∈(run (oneSide h c) (t+1)).live) (lag : q.1+q.2<level (t+1)) :
    ∃ u, (p,u)∈(run (oneSide h c) t).live ∧ q-p∈branchDirs (p.1-u.1,p.2-u.2) ∧
      mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ∧ Adjacent q p := by
  obtain ⟨absent,_,_,neighbor⟩:=memArrivals.mp live
  obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp neighbor
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp hit
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  have canon : mkEdge e.1 e.2=e := by
    obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
    exact canon_mk _ _
  have edge : mkEdge p q=e := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [←a,←b,mk_swap]; exact canon
    · rw [←a,←b]; exact canon
  rw [←edge] at hit raw
  rcases Finset.mem_union.mp raw with launch|jet
  · obtain ⟨⟨v,u⟩,active,br⟩:=Finset.mem_biUnion.mp launch
    obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp br
    change mkEdge v (v+b)=mkEdge p q at eq
    have pv:=liveOld (s:=oneSide h c) rfl active
    rcases in_mk_edge eq with ⟨rfl,child⟩|⟨rfl,_⟩
    · have diff : q-v=b := by rw [←child]; abel
      rw [←diff] at dir
      have hd:= (allTips _ _ _ _ _ live).2
      refine ⟨u,active,List.mem_toFinset.mp dir,hit,?_⟩
      unfold heading at hd; unfold Adjacent; split at hd <;> omega
    · exact False.elim (absent pv)
  · change mkEdge p q∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    next active =>
      have eq:=Finset.mem_singleton.mp jet
      rcases in_mk_edge eq with ⟨_,qr⟩|⟨_,qr⟩
      · rw [qr] at lag; dsimp [level] at lag; omega
      · apply False.elim; apply absent
        rw [qr]
        obtain ⟨e,m,v⟩:=Finset.mem_biUnion.mp (jetSource (c:=c) active.1 active.2.1)
        exact Finset.mem_biUnion.mpr ⟨e,wallsRemain _ _ m,v⟩
    next => simp at jet
theorem northEvenCannotLag {h t : ℕ} {c : ℤ} {p u q : Point} (ev : t%2=0)
    (live : (p,u)∈(run (oneSide h c) t).live) (top : p.2=(t:ℤ)-2)
    (turn : q-p∈branchDirs (p.1-u.1,p.2-u.2)) : q.2=(t:ℤ)-1 := by
  have dy:=topDirection live top
  have hd:=(allTips _ _ _ _ _ live).2
  rw [heading,if_pos ev] at hd
  have dx : p.1-u.1=0 := by omega
  simp [branchDirs,dx,dy,Prod.ext_iff] at turn; omega
theorem slantOddCannotLag {h t : ℕ} {c : ℤ} {p u q : Point} (odd : t%2≠0)
    (live : (p,u)∈(run (oneSide h c) t).live) (high : p.1+p.2=level t)
    (turn : q-p∈branchDirs (p.1-u.1,p.2-u.2)) : q.1+q.2=level (t+1) := by
  cases t with
  | zero => contradiction
  | succ t =>
    have dir:=(maximalHeading (allTips _ _ _ _ _ live).2 (oldEnd live).2 high).2
    have ev : t%2=0 := by omega
    simp only [slantSteps,if_pos ev,Finset.mem_singleton] at dir
    have dx:=congrArg Prod.fst dir; have dy:=congrArg Prod.snd dir
    change p.1-u.1=1 at dx; change p.2-u.2=1 at dy
    simp [branchDirs,dx,dy,Prod.ext_iff] at turn
    unfold level at high ⊢; omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalFacts
end HorizontalFacts
open HorizontalFacts
open RoomSource.Seed RoomSource.Frontier
def point (H : ℤ) (p : Point) : Point := (p.1,2*H-p.2)
def refl (H : ℤ) (e : Edge) : Edge :=
  if e.1.1=e.2.1 then (point H e.2,point H e.1) else (point H e.1,point H e.2)
@[simp] theorem point2 (H : ℤ) (p : Point) : point H (point H p)=p := by
  apply Prod.ext <;> dsimp [point] <;> omega
@[simp] theorem pointInj {H : ℤ} {p q : Point} : point H p=point H q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (point H) h,congrArg _⟩
@[simp] theorem refl2 (H : ℤ) (e : Edge) : refl H (refl H e)=e := by
  obtain ⟨p,q⟩ := e
  by_cases h : p.1=q.1
  · rw [show refl H (p,q)=(point H q,point H p) from if_pos h]
    rw [show refl H (point H q,point H p)=(point H (point H p),point H (point H q)) from if_pos h.symm]
    rw [point2,point2]
  · rw [show refl H (p,q)=(point H p,point H q) from if_neg h]
    rw [show refl H (point H p,point H q)=(point H (point H p),point H (point H q)) from if_neg h]
    rw [point2,point2]
@[simp] theorem reflInj {H : ℤ} {e f : Edge} : refl H e=refl H f ↔ e=f :=
  ⟨fun h => by simpa using congrArg (refl H) h,congrArg _⟩
@[simp] theorem reflMk (H : ℤ) (p q : Point) : refl H (mkEdge p q)=mkEdge (point H p) (point H q) := by
  obtain ⟨x,y⟩ := p; obtain ⟨X,Y⟩ := q
  by_cases same : x=X
  · subst X
    by_cases ord : y≤Y <;> by_cases equal : y=Y <;>
      simp [mkEdge,ptLe,refl,point,ord,equal] <;> omega
  · by_cases ord : x<X <;> simp [mkEdge,ptLe,refl,point,same,Ne.symm same,ord]
@[simp] theorem reflDiag (H : ℤ) (e : Edge) : isDiag (refl H e)=isDiag e := by
  rcases e with ⟨⟨x,y⟩,⟨X,Y⟩⟩
  by_cases h : x=X <;> apply Bool.eq_iff_iff.mpr <;> simp [isDiag,refl,point,h]
@[simp] theorem reflOpp (H : ℤ) (e : Edge) : refl H (oppDiag e)=oppDiag (refl H e) := by
  change refl H (mkEdge _ _)=_
  rw [reflMk]
  rcases e with ⟨⟨x,y⟩,⟨X,Y⟩⟩
  by_cases h : x=X
  · simp only [refl,if_pos h,oppDiag,point]; exact mk_swap _ _
  · simp only [refl,if_neg h,oppDiag,point]
def Edges (H : ℤ) (S : Finset Edge) : Prop := ∀ e, refl H e∈S ↔ e∈S
def Records (H : ℤ) (L : Finset (Point×Point)) : Prop := ∀ p u, (point H p,point H u)∈L ↔ (p,u)∈L
theorem incident {H : ℤ} {e : Edge} {p q : Point} :
    ((refl H e).1=point H p ∧ (refl H e).2=point H q ∨
    (refl H e).1=point H q ∧ (refl H e).2=point H p) ↔
    (e.1=p ∧ e.2=q ∨ e.1=q ∧ e.2=p) := by
  unfold refl
  split <;> simp only [pointInj] <;> tauto
theorem star {H : ℤ} {S : Finset Edge} (es : Edges H S) (p q : Point) :
    point H q∈neighbors S (point H p) ↔ q∈neighbors S p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,member,ends⟩
    exact ⟨refl H f,(es f).mpr member,(incident (H:=H)).mp (by simpa using ends)⟩
  · rintro ⟨e,member,ends⟩
    exact ⟨refl H e,(es e).mpr member,incident.mpr ends⟩
theorem degree {H : ℤ} {S : Finset Edge} (es : Edges H S) (p : Point) :
    (neighbors S (point H p)).card=(neighbors S p).card := by
  have image : neighbors S (point H p)=(neighbors S p).image (point H) := by
    ext u
    obtain ⟨u,rfl⟩ : ∃q,point H q=u := ⟨point H u,point2 _ _⟩
    simp [star es,Finset.mem_image]
  rw [image,Finset.card_image_of_injective]; exact fun _ _ h => pointInj.mp h
theorem vertex {H : ℤ} {S : Finset Edge} (es : Edges H S) (p : Point) :
    point H p∈vertices S ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff]
  exact ⟨fun ⟨u,mem⟩ => ⟨point H u,(star es p _).mp (by simpa using mem)⟩,
    fun ⟨u,mem⟩ => ⟨point H u,(star es p u).mpr mem⟩⟩
private theorem HorizontalFacts.direction {x y : ℤ} {b : Point} (h : b∈branchDirs (x,y)) :
    (b.1,-b.2)∈branchDirs (x,-y) := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [branchDirs,hx,hy] at h ⊢ <;>
    rcases h with rfl|rfl <;> simp
theorem branchForward (H : ℤ) {p u : Point} {e : Edge} (h : e∈branches p u) :
    refl H e∈branches (point H p) (point H u) := by
  obtain ⟨b,turn,rfl⟩ := Finset.mem_image.mp h
  rw [reflMk]
  apply Finset.mem_image.mpr
  refine ⟨(b.1,-b.2),List.mem_toFinset.mpr ?_,?_⟩
  · have dy : (point H p).2-(point H u).2= -(p.2-u.2) := by dsimp [point]; omega
    rw [dy]; exact direction (List.mem_toFinset.mp turn)
  · congr 1; apply Prod.ext <;> dsimp [point] <;> omega
structure Symmetric (H : ℤ) (s : Script) : Prop where
  walls : Edges H s.walls
  jets (t) : Edges H (s.jetsAt t)
  seeds : Records H s.seeds
  allowed (p) : s.allowed (point H p)=s.allowed p
  allowsEdge (e) : s.allowsEdge (refl H e)=s.allowsEdge e
theorem rawSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) {z : State}
    (live : Records H z.live) : Edges H (offers s t z) := by
  have keep {e : Edge} (h : e∈offers s t z) : refl H e∈offers s t z := by
    rcases Finset.mem_union.mp h with dyn|jet
    · obtain ⟨⟨p,u⟩,pair,branch⟩ := Finset.mem_biUnion.mp dyn
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(point H p,point H u),(live p u).mpr pair,branchForward H branch⟩)
    · exact Finset.mem_union_right _ ((g.jets t e).mpr jet)
  exact fun e => ⟨fun h => by simpa using keep h,keep⟩
theorem addSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) {z : State}
    (history : Edges H z.edges) (live : Records H z.live) : Edges H (accepted s t z) := by
  have raw := rawSym g t live
  have same : Edges H (free s t z) := by
    intro e; unfold free
    rw [Finset.mem_filter,Finset.mem_filter,raw,g.allowsEdge,history,reflDiag,←reflOpp,history]
  intro e; unfold accepted; rw [Finset.mem_filter,Finset.mem_filter,same,reflDiag,←reflOpp,same]
theorem runSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) :
    Edges H (run s t).edges ∧ Records H (run s t).live := by
  induction t with
  | zero => exact ⟨g.walls,g.seeds⟩
  | succ t ih =>
    let z := run s t
    let a := accepted s (t+1) z
    have added : Edges H a := addSym g (t+1) ih.1 ih.2
    constructor
    · intro e; change refl H e∈z.edges∪a ↔ e∈z.edges∪a
      rw [Finset.mem_union,Finset.mem_union,ih.1,added]
    · intro p u
      change (point H p,point H u)∈arrivals s z.edges a ↔ (p,u)∈arrivals s z.edges a
      rw [memArrivals,memArrivals,vertex ih.1,g.allowed,degree added,star added]
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Mirror
open RoomSource.Seed RoomSource.Frontier
theorem acceptedOffer {s : Script} {t : ℕ} {z : State} {e : Edge} (m : e∈accepted s t z) :
    e∈offers s t z := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
end ToothpickGrowth.Room.Frozen.Mirror
end
section
namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorHalfFacts
end MirrorHalfFacts
open MirrorHalfFacts
open RoomSource.Seed RoomSource.Frontier
def Short (A : Finset Edge) : Prop := ∀ e∈A, Adjacent e.1 e.2
def ShortLive (R : Finset (Point × Point)) : Prop :=
  ∀ p u, (p,u)∈R → Adjacent p u
private theorem MirrorHalfFacts.adjSym {p q : Point} (h : Adjacent p q) : Adjacent q p := by
  unfold Adjacent at *; omega
private theorem MirrorHalfFacts.shortBranch {p u : Point} (adj : Adjacent p u) {e : Edge} (m : e∈branches p u) :
    Adjacent e.1 e.2 := by
  obtain ⟨b,mem,eq⟩:=Finset.mem_image.mp m
  have walk:=List.mem_toFinset.mp mem
  have drop : Adjacent p (p.1+b.1,p.2+b.2) := by
    obtain ⟨x,y⟩:=p
    obtain ⟨a,c⟩:=u
    obtain ⟨v,w⟩:=b
    by_cases hx : x-a=0 <;> by_cases hy : y-c=0 <;>
      simp [branchDirs,hx,hy] at walk <;> unfold Adjacent at * <;> dsimp at * <;> omega
  rw [←eq]
  rcases mk_cases p (p.1+b.1,p.2+b.2) with h|h <;> rw [h]
  · exact drop
  · exact adjSym drop
theorem shortRun {s : Script} (init : ShortLive s.seeds) (jets : ∀ t, Short (s.jetsAt t)) (t : ℕ) :
    ShortLive (run s t).live := by
  induction t with
  | zero => exact init
  | succ t ih =>
    intro p u tip
    let z:=run s t
    let add:=accepted s (t+1) z
    have mem : u∈neighbors add p := (memArrivals.mp tip).2.2.2
    obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp mem
    have short : Adjacent e.1 e.2 := by
      rcases Finset.mem_union.mp (acceptedOffer hit) with raw|jet
      · obtain ⟨⟨p,u⟩,tip,br⟩:=Finset.mem_biUnion.mp raw
        exact shortBranch (ih _ _ tip) br
      · exact jets _ _ jet
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short
    · exact adjSym short
end ToothpickGrowth.Room.Frozen.Mirror
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalHalfFacts
end HorizontalHalfFacts
open HorizontalHalfFacts
open RoomSource.Seed RoomSource.Frontier
def NoAxis (H : ℤ) (S : Finset (Point×Point)) : Prop := ∀ p u, (p,u)∈S → p.2≠H
def NoAlong (H : ℤ) (S : Finset Edge) : Prop := ∀ e∈S, ¬(e.1.2=H ∧ e.2.2=H)
theorem noAxis {s : Script} {H : ℤ} (symm : Symmetric H s) (seed : NoAxis H s.seeds)
    (jets : ∀ t, NoAlong H (s.jetsAt t)) (t : ℕ) : NoAxis H (run s t).live := by
  induction t with
  | zero => exact seed
  | succ t ih =>
    intro p u rec on
    let z := run s t
    let A := accepted s (t+1) z
    have live := memArrivals.mp rec
    have pair : u∈neighbors A p := live.2.2.2
    have one : (neighbors A p).card=1 := live.2.2.1
    have sym : Edges H A := addSym symm _ (runSym symm t).1 (runSym symm t).2
    have self : point H p=p := by apply Prod.ext <;> dsimp [point] <;> omega
    have mirror := (star sym p u).mpr pair
    rw [self] at mirror
    obtain ⟨v,only⟩ := Finset.card_eq_one.mp one
    have same : point H u=u := by
      rw [only,Finset.mem_singleton] at pair mirror; exact mirror.trans pair.symm
    have uy : u.2=H := by have h:=congrArg Prod.snd same; dsimp [point] at h; omega
    obtain ⟨e,hit,ends⟩ := (neighbor_iff _ _ _).mp pair
    have line : e.1.2=H ∧ e.2.2=H := by
      rcases ends with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
    have free := (Finset.mem_filter.mp hit).1
    have offer := (Finset.mem_filter.mp free).1
    rcases Finset.mem_union.mp offer with dyn|jet
    · obtain ⟨⟨w,r⟩,prev,branch⟩ := Finset.mem_biUnion.mp dyn
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp branch
      rcases mk_cases w (w.1+b.1,w.2+b.2) with m|m <;> rw [m] at line
      · exact ih w r prev line.1
      · exact ih w r prev line.2
    · exact jets _ _ jet line
def visible (H : ℤ) (e : Edge) : Prop := e.1.2<H ∨ e.2.2<H
instance (H : ℤ) (e : Edge) : Decidable (visible H e) := by unfold visible; infer_instance
@[simp] theorem visibleMk {H : ℤ} {p q : Point} :
    visible H (mkEdge p q) ↔ p.2<H ∨ q.2<H := by
  rcases mk_cases p q with h|h <;> rw [h] <;> dsimp [visible] <;> tauto
@[simp] theorem visibleOpp (H : ℤ) (e : Edge) : visible H (oppDiag e) ↔ visible H e := by
  unfold oppDiag; rw [visibleMk]; exact or_comm
def half (H : ℤ) (s : Script) : Script where
  walls := s.walls
  jetsAt t := (s.jetsAt t).filter (visible H)
  seeds := s.seeds.filter fun z => z.1.2<H
  allowed p := s.allowed p && decide (p.2<H)
  allowsEdge := s.allowsEdge
structure Fits (H : ℤ) (full lower : State) : Prop where
  edges (e) : visible H e → (e∈lower.edges ↔ e∈full.edges)
  live (p u) : ((p,u)∈lower.live ↔ p.2<H ∧ (p,u)∈full.live)
private theorem HorizontalHalfFacts.branchDrop {p u : Point} {e : Edge} {H : ℤ} (m : e∈branches p u)
    (look : visible H e) (shape : Adjacent p u) (off : p.2≠H) : p.2<H := by
  obtain ⟨b,mem,rfl⟩ := Finset.mem_image.mp m
  rw [visibleMk] at look
  have bd := direction_bounds shape (List.mem_toFinset.mp mem)
  dsimp at look; omega
private theorem HorizontalHalfFacts.offersFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈offers (half H s) t l ↔ e∈offers s t g := by
  simp only [offers,Finset.mem_union,Finset.mem_biUnion,half,Finset.mem_filter,vis,and_true]
  apply or_congr_left
  constructor
  · rintro ⟨⟨p,u⟩,tip,branch⟩; exact ⟨(p,u),((f.live p u).mp tip).2,branch⟩
  · rintro ⟨⟨p,u⟩,tip,branch⟩
    exact ⟨(p,u),(f.live p u).mpr ⟨branchDrop branch vis (short p u tip) (off p u tip),tip⟩,branch⟩
private theorem HorizontalHalfFacts.acceptFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈accepted (half H s) t l ↔ e∈accepted s t g := by
  have free' {q : Edge} (look : visible H q) : q∈free (half H s) t l ↔ q∈free s t g := by
    unfold free; rw [Finset.mem_filter,Finset.mem_filter,offersFit f off short t look,f.edges _ look,
      f.edges _ ((visibleOpp H q).mpr look)]; rfl
  unfold accepted; rw [Finset.mem_filter,Finset.mem_filter,free' vis,free' ((visibleOpp H e).mpr vis)]
private theorem HorizontalHalfFacts.stars {H : ℤ} {A B : Finset Edge} (f : ∀ e, visible H e → (e∈A ↔ e∈B))
    {p} (inside : p.2<H) : neighbors A p=neighbors B p := by
  ext u; rw [neighbor_iff,neighbor_iff]
  have choose {e : Edge} (atP : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) := f e
    (atP.elim (fun h => Or.inl (h.1 ▸ inside)) (fun h => Or.inr (h.2 ▸ inside)))
  exact ⟨fun ⟨e,m,h⟩ => ⟨e,(choose h).mp m,h⟩,fun ⟨e,m,h⟩ => ⟨e,(choose h).mpr m,h⟩⟩
theorem exactHalf {H : ℤ} {s : Script} (symm : Symmetric H s) (seed : NoAxis H s.seeds)
    (jets : ∀ t, NoAlong H (s.jetsAt t)) (unitSeed : Mirror.ShortLive s.seeds)
    (unitJet : ∀ t, Mirror.Short (s.jetsAt t)) (t : ℕ) : Fits H (run s t) (run (half H s) t) := by
  induction t with
  | zero =>
    exact ⟨fun _ _ => Iff.rfl,fun p u => by change _∈s.seeds.filter _ ↔ _; rw [Finset.mem_filter]; exact and_comm⟩
  | succ t ih =>
    let g := run s t
    let l := run (half H s) t
    have A (e : Edge) (look : visible H e) := acceptFit (s:=s) ih (noAxis symm seed jets t)
      (Mirror.shortRun unitSeed unitJet t) (t+1) look
    constructor
    · intro e look
      change e∈l.edges∪accepted _ _ _ ↔ e∈g.edges∪accepted _ _ _
      rw [Finset.mem_union,Finset.mem_union,ih.edges _ look,A _ look]
    · intro p u
      change (p,u)∈arrivals (half H s) l.edges _ ↔ _ ∧ (p,u)∈arrivals s g.edges _
      rw [memArrivals,memArrivals]; by_cases pos : p.2<H
      · have old := stars ih.edges pos; have new' := stars A pos
        rw [vertex_iff,vertex_iff,old,new']; simp [half,pos,g]
      · simp [half,pos]
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalOrdinaryFacts
end HorizontalOrdinaryFacts
open HorizontalOrdinaryFacts
open RoomSource.Seed RoomSource.Frontier
private theorem HorizontalOrdinaryFacts.closed {H : ℤ} {S : Finset Edge} (f : ∀ e∈S, refl H e∈S) : Edges H S :=
  fun _ => ⟨fun h => by simpa using f _ h,f _⟩
theorem rearSym (H : ℕ) : Edges H (axialRear H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := Finset.mem_biUnion.mp m
  have lt := Finset.mem_range.mp idx
  let j := H-1-i
  have back : (j:ℤ)=(H:ℤ)-1-i := by dsimp [j]; omega
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
  rcases mem with rfl|rfl
  · right; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
  · left; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
@[simp] theorem lipLo (H i : ℕ) : point H (sideLip H false i)=sideLip H true i := rfl
@[simp] theorem lipHi (H i : ℕ) : point H (sideLip H true i)=sideLip H false i := by
  rw [←lipLo,point2]
theorem roofsSym (H : ℕ) : Edges H (axialRoofs H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := Finset.mem_biUnion.mp m
  apply Finset.mem_biUnion.mpr
  refine ⟨i,idx,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
  rcases mem with rfl|rfl <;> simp
def lowEdge (t : ℕ) : Edge :=
  mkEdge ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)
theorem jetsPair (H t : ℕ) :
    unoriented (axialJets H t) = if 4≤t ∧ t≤2*H ∧ t%2=0 then
      {lowEdge t,refl H (lowEdge t)} else ∅ := by
  unfold axialJets
  split
  · have hi : 2*(H:ℤ)-((t:ℤ)/2-1)-1=2*(H:ℤ)-(t:ℤ)/2 := by omega
    simp [unoriented,lowEdge,point,hi]
  · simp [unoriented, *]
theorem lowVertical (t : ℕ) :
    (lowEdge t).1=((t:ℤ)-1,(t:ℤ)/2-1) ∧ (lowEdge t).2=((t:ℤ)-1,(t:ℤ)/2) := by
  have ord : ptLe ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)=true := by simp [ptLe]
  simp [lowEdge,mkEdge,ord]
def standard (H : ℕ) (rear : Finset Edge) : Script where
  walls := rear∪axialRoofs H
  jetsAt t := unoriented (axialJets H t)
theorem standardSym (H : ℕ) {rear : Finset Edge} (back : Edges H rear) :
    Symmetric H (standard H rear) where
  walls := by intro e; simp only [standard,Finset.mem_union,back e,roofsSym H e]
  jets t := by
    change Edges H (unoriented (axialJets H t))
    rw [jetsPair]; split
    · apply closed; intro e m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
      rcases m with rfl|rfl <;> simp
    · simp [Edges]
  seeds := by simp [Records,standard]
  allowed _ := rfl
  allowsEdge _ := rfl
theorem jetFacts (H t : ℕ) :
    NoAlong H (unoriented (axialJets H t)) ∧ Mirror.Short (unoriented (axialJets H t)) := by
  rw [jetsPair]
  split
  · obtain ⟨a,b⟩ := lowVertical t
    have flip : refl H (lowEdge t)=(point H (lowEdge t).2,point H (lowEdge t).1) :=
      if_pos (by rw [a,b])
    constructor <;> intro e m <;> rcases Finset.mem_insert.mp m with rfl|m
    · rw [a,b]; dsimp; omega
    · obtain rfl := Finset.mem_singleton.mp m
      rw [flip,a,b]; dsimp [point]; omega
    · rw [a,b]; dsimp [Adjacent]; omega
    · obtain rfl := Finset.mem_singleton.mp m
      rw [flip,a,b]; dsimp [point,Adjacent]; omega
  · simp [NoAlong,Mirror.Short]
def lowJets (H t : ℕ) : Finset Edge :=
  if 4≤t ∧ t≤2*H ∧ t%2=0 then {lowEdge t} else ∅
theorem halfJets (H t : ℕ) (rear : Finset Edge) :
    ((half H (standard H rear)).jetsAt t)=lowJets H t := by
  change (unoriented (axialJets H t)).filter _=_
  rw [jetsPair]; unfold lowJets
  split
  · rename_i h
    obtain ⟨a,b⟩ := lowVertical t
    have lo : visible H (lowEdge t) := Or.inl (by rw [a]; dsimp; omega)
    have hi : ¬visible H (refl H (lowEdge t)) := by
      rw [lowEdge,reflMk,visibleMk]; dsimp [point]; omega
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨eq|eq,vis⟩
      · exact eq
      · exact (hi (eq ▸ vis)).elim
    · rintro rfl; exact ⟨Or.inl rfl,lo⟩
  · simp
theorem standardFits (H t : ℕ) {rear : Finset Edge} (back : Edges H rear) :
    Fits H (run (standard H rear) t) (run (half H (standard H rear)) t) :=
  exactHalf (standardSym H back) (by simp [NoAxis,standard]) (fun k => (jetFacts H k).1)
    (by simp [Mirror.ShortLive,standard]) (fun k => (jetFacts H k).2) t
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace LowerPhaseFacts
end LowerPhaseFacts
open LowerPhaseFacts
open RoomSource.Seed RoomSource.Frontier AxialChamber
def looseCap (H : ℕ) : ℤ := 8*(H:ℤ)+20
def lower (H : ℕ) (rear : Finset Edge) : Script :=
  {oneSide H (looseCap H) with walls := rear∪oneRoof H}
theorem lowerStraight (H : ℕ) : lower H (axialRear H)=oneSide H (looseCap H) := rfl
theorem lowerJets (H t : ℕ) (rear : Finset Edge) :
    (lower H rear).jetsAt t=lowJets H t := by
  change oneJet H t (looseCap H)=_
  unfold oneJet lowJets looseCap; split_ifs <;> first | rfl | omega
theorem lowerTips (H : ℕ) (rear : Finset Edge) (t : ℕ) :
    ∀ p u, (p,u)∈(run (lower H rear) t).live → TipBound t p u := by
  induction t with
  | zero => simp [run,initial,lower,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨_,_,_,nbr⟩ := memArrivals.mp rec
    obtain ⟨e,mem,h⟩ := (neighbor_iff _ _ _).mp nbr
    have edge := currentEdges (h:=H) (c:=looseCap H) ih (e:=e) mem
    obtain ⟨a,b,d⟩ := edge
    rcases h with ⟨x,y⟩|⟨y,x⟩
    · exact ⟨x ▸ a,by simpa [x,y] using d⟩
    · exact ⟨x ▸ b,by simpa [x,y,neg_sub] using reverseHeading d⟩
theorem oldRoofs {H : ℕ} {e : Edge} (vis : visible H e) :
    e∈axialRoofs H ↔ e∈oneRoof H := by
  constructor
  · intro roof
    obtain ⟨i,lt,mem⟩ := Finset.mem_biUnion.mp roof
    rcases Finset.mem_insert.mp mem with eq|eq
    · exact Finset.mem_image.mpr ⟨i,lt,eq.symm⟩
    · obtain rfl := Finset.mem_singleton.mp eq
      rw [visibleMk] at vis
      have idx := Finset.mem_range.mp lt
      dsimp [sideLip] at vis; omega
  · intro roof
    obtain ⟨i,lt,rfl⟩ := Finset.mem_image.mp roof
    exact Finset.mem_biUnion.mpr ⟨i,lt,Finset.mem_insert_self ..⟩
private theorem LowerPhaseFacts.visibleVertex {H : ℤ} {A B : Finset Edge}
    (same : ∀ e, visible H e → (e∈A ↔ e∈B)) {p : Point} (inside : p.2<H) :
    p∈vertices A ↔ p∈vertices B := by
  simp only [vertices,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  have vis {e : Edge} (endp : p=e.1 ∨ p=e.2) : visible H e :=
    endp.elim (fun h => Or.inl (h ▸ inside)) (fun h => Or.inr (h ▸ inside))
  exact ⟨fun ⟨e,h,k⟩ => ⟨e,(same e (vis k)).mp h,k⟩,fun ⟨e,h,k⟩ => ⟨e,(same e (vis k)).mpr h,k⟩⟩
theorem lowerPhase (H : ℕ) (rear : Finset Edge) (t : ℕ) (time : t≤H+2) :
    Fits H (run (lower H rear) t) (run (half H (standard H rear)) t) := by
  induction t with
  | zero =>
    constructor
    · intro e vis
      change e∈rear∪axialRoofs H ↔ e∈rear∪oneRoof H
      simp only [Finset.mem_union,oldRoofs vis]
    · intro p u; simp [run,initial,lower,half,standard,oneSide]
  | succ t ih =>
    let a := lower H rear
    let b := half H (standard H rear)
    let g := run a t
    let l := run b t
    have f : Fits H g l := ih (by omega)
    have all := lowerTips H rear t
    have inside {p u : Point} (mem : (p,u)∈g.live) : p.2<(H:ℤ) := by
      have y := (all p u mem).1.2.1; omega
    have live : l.live=g.live := by
      ext z
      obtain ⟨p,u⟩ := z
      rw [f.live]; exact ⟨And.right,fun m => ⟨inside m,m⟩⟩
    have jets : b.jetsAt (t+1)=a.jetsAt (t+1) := (halfJets _ _ _).trans (lowerJets _ _ _).symm
    have raws : offers b (t+1) l=offers a (t+1) g := by unfold offers; rw [live,jets]
    have seen {e : Edge} (offer : e∈offers a (t+1) g) : visible H e := by
      rcases Finset.mem_union.mp offer with d|j
      · obtain ⟨⟨p,u⟩,mem,branch⟩ := Finset.mem_biUnion.mp d
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp branch
        exact visibleMk.mpr (Or.inl (inside mem))
      · change e∈(lower H rear).jetsAt (t+1) at j
        rw [lowerJets] at j; unfold lowJets at j; split at j
        · obtain rfl := Finset.mem_singleton.mp j
          rw [lowEdge,visibleMk]; dsimp; omega
        · simp at j
    have freeEq : free b (t+1) l=free a (t+1) g := by
      ext e
      by_cases h : e∈offers a (t+1) g
      · have v := seen h
        simp only [free,Finset.mem_filter,raws,f.edges _ v,f.edges _ ((visibleOpp _ _).mpr v)]
        rfl
      · simp [free,raws,h]
    have adds : accepted b (t+1) l=accepted a (t+1) g := by unfold accepted; rw [freeEq]
    constructor
    · intro e v
      change e∈l.edges∪accepted b (t+1) l ↔ e∈g.edges∪accepted a (t+1) g
      rw [Finset.mem_union,Finset.mem_union,f.edges _ v,adds]
    · intro p u
      change (p,u)∈arrivals b l.edges _ ↔ p.2<(H:ℤ) ∧ (p,u)∈arrivals a g.edges _
      rw [adds,memArrivals,memArrivals]
      by_cases side : p.2<(H:ℤ)
      · rw [visibleVertex f.edges side]
        have ok (m : u∈neighbors (accepted a (t+1) g) p) : a.allowed p=true := by
          obtain ⟨e,mem,ends⟩ := (neighbor_iff _ _ _).mp m
          obtain ⟨lft,rgt,_⟩ := currentEdges (h:=H) (c:=looseCap H) all mem
          have bd : siteBound (t+1) p := ends.elim (fun h => h.1 ▸ lft) (fun h => h.2 ▸ rgt)
          dsimp [a,lower,oneSide,insideCap,looseCap] at *
          simp only [decide_eq_true_eq]; obtain ⟨x,y,_⟩ := bd; omega
        have allow : b.allowed p=true := by simp [b,half,standard,side]
        rw [allow]; tauto
      · simp [b,half,standard,side]
theorem ordinaryLower {H t : ℕ} {rear : Finset Edge} (sym : Edges H rear) (time : t≤H+2)
    {p u : Point} (side : p.2<(H:ℤ)) :
    (p,u)∈(run (standard H rear) t).live ↔ (p,u)∈(run (lower H rear) t).live := by
  have f := (standardFits H t sym).live p u
  have g := (lowerPhase H rear t time).live p u
  rw [and_iff_right side] at f g
  exact f.symm.trans g
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
open RoomSource.Seed RoomSource.Frontier AxialChamber
theorem rearLinks (H i : ℕ) (idx : i<H) :
    let y := 2*(i:ℤ)+1
    mkEdge (0,y) (1,y-1)∈axialRear H ∧ mkEdge (0,y) (1,y+1)∈axialRear H := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨i,Finset.mem_range.mpr idx,?_⟩ <;> simp
theorem terminal (H i : ℕ) (idx : i<H) (z : ℤ) (unit : -1≤z ∧ z≤1) {b : Point}
    (turn : b∈branchDirs (-1,z)) :
    let y := 2*(i:ℤ)+1
    let p : Point := (1,y)
    p+b∈vertices (axialRear H) ∨
      (isDiag (mkEdge p (p+b))=true ∧ oppDiag (mkEdge p (p+b))∈axialRear H) := by
  let y := 2*(i:ℤ)+1
  obtain ⟨lo,hi⟩ := rearLinks H i idx
  change mkEdge (0,y) (1,y-1)∈axialRear H at lo
  change mkEdge (0,y) (1,y+1)∈axialRear H at hi
  by_cases straight : z=0
  · subst z
    simp [branchDirs] at turn
    rcases turn with rfl|rfl
    · right; change isDiag (mkEdge (1,y) (0,y+1))=true ∧ _
      constructor
      · simp [diag_mk] <;> omega
      · rw [opp_mk]; exact mk_swap (0,y) (1,y+1) ▸ hi
    · right; change isDiag (mkEdge (1,y) (0,y-1))=true ∧ _
      constructor
      · simp [diag_mk] <;> omega
      · rw [opp_mk]; exact mk_swap (0,y) (1,y-1) ▸ lo
  · simp [branchDirs,straight] at turn
    rcases turn with rfl|rfl
    · left; change ((1:ℤ)+ -1,y+0)∈vertices (axialRear H); simpa using (bothVertices lo).1
    · left
      have dir : z= -1 ∨ z=1 := by omega
      rcases dir with rfl|rfl
      · simpa [y] using (bothVertices lo).2
      · simpa [y] using (bothVertices hi).2
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace TwoGasketCoverageFacts
end TwoGasketCoverageFacts
open TwoGasketCoverageFacts
open RoomSource.Seed RoomSource.Frontier Primary
def OldNorthPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 3 ≤ s.r ∧ 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ v, sideInside (2*s.H) v ∧ northPlace s v=p
def Terminal (h : ℕ) (p u : Point) : Prop :=
  ∃ i<h, p=(1,2*(i:ℤ)+1) ∧ u.1=2
def GasketCensus (h k t : ℕ) (p u : Point) : Prop :=
  Terminal h p u ∨ (1<p.1 ∧ 2≤p.2 ∧
    (p.2=(t:ℤ)-2 ∨ p.1+p.2=level t ∨ OldNorthPocket k p ∨ SlantPocket k p))
private theorem TwoGasketCoverageFacts.oldEnough {k : ℕ} {q : Point} (room : NorthPocket k q)
    (right : 1<q.1) (high : 3≤q.2) : OldNorthPocket k q := by
  obtain ⟨s,big,fin,v,inside,rfl⟩:=room
  refine ⟨s,?_,big,fin,v,inside,rfl⟩
  dsimp [northPlace,Seed.y,Seed.r,sideInside] at right high inside ⊢
  omega
private theorem TwoGasketCoverageFacts.northMin {k : ℕ} {q : Point} (room : OldNorthPocket k q) : 2≤q.2 := by
  obtain ⟨s,age,_,_,v,inside,rfl⟩:=room
  dsimp [sideInside,northPlace] at inside ⊢; omega
private theorem TwoGasketCoverageFacts.slantMin {k : ℕ} {q : Point} (room : SlantPocket k q) : 2≤q.2 := by
  obtain ⟨s,big,_,v,inside,rfl⟩:=room
  dsimp [obInside,slantPlace] at inside ⊢; omega
private theorem TwoGasketCoverageFacts.fromTerminal {h t : ℕ} {c : ℤ} {p u q : Point} (terminal : Terminal h p u)
    (hl : (p,u)∈(run (oneSide h c) t).live)
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2))
    (edge : mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (new : (q,p)∈(run (oneSide h c) (t+1)).live) : False := by
  obtain ⟨i,ih,rfl,x⟩:=terminal
  let y:=2*(i:ℤ)+1
  let z:=y-u.2
  have head:=(allTips _ _ _ _ _ hl).2
  have unit : -1≤z ∧ z≤1 := by dsimp [z,y] at *; unfold heading at head; split at head <;> omega
  change q-(1,y)∈branchDirs (1-u.1,z) at br
  rw [show 1-u.1= -1 by omega] at br
  have turn := br
  have no:=Horizontal.terminal h i ih z unit turn
  have eq : (1,y)+(q-(1,y))=q := by abel
  change (1,y)+(q-(1,y))∈vertices (axialRear h) ∨
    (isDiag (mkEdge (1,y) ((1,y)+(q-(1,y))))=true ∧ oppDiag (mkEdge (1,y) ((1,y)+(q-(1,y))))∈axialRear h) at no
  have test : q∈vertices (axialRear h) ∨
      (isDiag (mkEdge (1,y) q)=true ∧ oppDiag (mkEdge (1,y) q)∈axialRear h) := by simpa only [eq] using no
  rcases test with old|⟨diag,wall⟩
  · have absent:=(memArrivals.mp new).1
    obtain ⟨e,mem,site⟩:=Finset.mem_biUnion.mp old
    exact absent (Finset.mem_biUnion.mpr ⟨e,wallsRemain (oneSide h c) t (Finset.mem_union_left _ mem),site⟩)
  · have rejected:=(Finset.mem_filter.mp (Finset.mem_filter.mp edge).1).2.2.2
    exact rejected ⟨diag,wallsRemain (oneSide h c) t (Finset.mem_union_left _ wall)⟩
private theorem TwoGasketCoverageFacts.rearAtLeft {h t : ℕ} {c : ℤ} {p q : Point}
    (past : 1<p.1 ∧ 2≤p.2) (left : q.1≤1) (age : t+1≤2*h) (adj : Adjacent q p)
    (child : (q,p)∈(run (oneSide h c) (t+1)).live) : Terminal h q p := by
  have top:=(allTips _ _ _ _ _ child).1.2.1
  dsimp [Adjacent] at adj
  have xx : q.1=1 := by omega
  have up : q.2≤2*(h:ℤ)-2 := by omega
  have lo : 1≤q.2 := by omega
  have odd : q.2%2=1 := by
    by_contra off
    let a:=(q.2/2-1).toNat
    have av : (a:ℤ)=q.2/2-1 := Int.toNat_of_nonneg (by omega)
    have eq : q=(1,2*(a:ℤ)+2) := by apply Prod.ext <;> dsimp <;> omega
    have old:=@oldWallQuiet h (t+1) c q (by rw [eq]; exact rearEven (by omega))
    exact old (point_mem.mpr ⟨p,child⟩)
  let i:=(q.2/2).toNat
  have ii : (i:ℤ)=q.2/2 := Int.toNat_of_nonneg (by omega)
  exact ⟨i,by omega,by apply Prod.ext <;> dsimp <;> omega,by omega⟩
set_option maxHeartbeats 1400000 in
theorem twoGasketCensus (h k : ℕ) (c : ℤ) (base : 5<c) (range : c≤3*(h:ℤ))
    (t : ℕ) (early : t<2*2^k) (stop : t≤2*h) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  induction t generalizing p u with
  | zero => simp [run,initial,oneSide] at live
  | succ t old =>
    have cap:=liveInsideCap live
    have all:=(allTips _ _ _ _ _ live).1
    have xmin:=all.1; have yn:=all.2.1
    have sum : p.1+p.2≤level (t+1) := all.2.2
    have active : 4≤t+1 := by
      by_contra lt
      have empty:=(quietBeforeFour h c (t+1) (by omega)).2
      rw [empty] at live; simp at live
    by_cases lead : p.1+p.2=level (t+1)
    · right; refine ⟨?_,?_,Or.inr (Or.inl lead)⟩ <;> unfold level at lead <;> omega
    have lag : p.1+p.2<level (t+1) := by omega
    obtain ⟨v,parent,br,edge,adj⟩:=parentOfDelayed live lag
    have came:=old (by omega) (by omega) u v parent
    rcases came with terminal|⟨east,above,whereFrom⟩
    · exact False.elim (fromTerminal terminal parent br edge live)
    by_cases left : p.1≤1
    · exact Or.inl (rearAtLeft ⟨east,above⟩ left stop adj live)
    right
    have inner : 1<p.1 := by omega
    by_cases north : p.2=((t+1:ℕ):ℤ)-2
    · exact ⟨inner,by omega,Or.inl north⟩
    have buried : p.2<((t+1:ℕ):ℤ)-2 := by omega
    have rooms : OldNorthPocket k p ∨ SlantPocket k p := by
      rcases whereFrom with top|slant|northOld|slantOld
      · left
        by_cases ev : t%2=0
        · have high:=northEvenCannotLag ev parent top br; omega
        let n:=(t-5)/2
        have age : 4≤t := by
          by_contra no; rw [(quietBeforeFour h c t (by omega)).2] at parent; simp at parent
        have tc : t=4+2*n+1 := by dsimp [n]; omega
        have qh : p.2=u.2 := by
          have dy:=topDirection parent top
          have dir:=(allTips _ _ _ _ _ parent).2
          rw [heading,if_neg ev] at dir
          have nz : u.1-v.1≠0 := by omega
          simp [branchDirs,dy,nz,Prod.ext_iff] at br; omega
        rw [tc] at parent lag
        exact oldEnough (northLeavesIntoRoom base (by omega) (by omega) parent (by omega) east inner br (by omega) lag)
          inner (by omega)
      · right
        by_cases odd : t%2≠0
        · have other:=slantOddCannotLag odd parent slant br; omega
        let r:=t/2
        have tm : t=2*r := by dsimp [r]; omega
        rw [tm] at parent slant live buried lag
        exact slantLeavesIntoRoom (by omega) (by omega) range parent slant br live buried lag
      · left
        obtain ⟨s,age,big,done,w,inw,wp⟩:=northOld
        let q:Point:=(p.2-(2*(s.r:ℤ)-4),p.1-(1+s.y))
        have pq : northPlace s q=p := by apply Prod.ext <;> dsimp [q,northPlace] <;> omega
        have ap:=liveInsideCap parent
        have yp:=(allTips _ _ _ _ _ parent).1.2.1
        refine ⟨s,age,big,done,q,?_,pq⟩
        have ad : Adjacent q w := by
          rw [←wp,←pq] at adj; dsimp [Adjacent,northPlace] at adj ⊢; omega
        apply northKeepsDelayed (h:=h) (t:=t) (u:=u) s base age big inw ad (wp ▸ east) (pq ▸ inner)
          (wp ▸ ap) (pq ▸ cap) (by rw [wp]; omega) (by rw [pq]; omega)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      · right
        obtain ⟨s,big,done,w,inw,wp⟩:=slantOld
        let q : Point := (p.1-(2*(s.U:ℤ)+s.V+s.H+2),p.2-((s.U:ℤ)+2*s.V+s.H))
        have pq : slantPlace s q=p := by apply Prod.ext <;> dsimp [q,slantPlace] <;> omega
        have ap:=liveInsideCap parent
        refine ⟨s,big,done,q,?_,pq⟩
        have ad : Adjacent q w := by
          rw [←wp,←pq] at adj; dsimp [Adjacent,slantPlace] at adj ⊢; omega
        exact slantKeepsDelayed (h:=h) (t:=t) (u:=u) s range inw ad (wp ▸ ap) (pq ▸ cap)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
    exact ⟨inner,rooms.elim northMin slantMin,Or.inr (Or.inr rooms)⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem sameJets (h t : ℕ) (c : ℤ) : oneJet h t (min c (3*(h:ℤ)))=oneJet h t c := by
  unfold oneJet; simp only [lt_min_iff]
  split_ifs <;> first | rfl | omega
theorem capAtWidth (h : ℕ) (c : ℤ) (t : ℕ) (early : t≤2*h) :
    run (oneSide h (min c (3*(h:ℤ)))) t=run (oneSide h c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let a:=oneSide h (min c (3*(h:ℤ)))
    let b:=oneSide h c
    let z:=run b t
    have offersEq : offers a (t+1) z=offers b (t+1) z := by
      unfold offers; rw [show a.jetsAt (t+1)=b.jetsAt (t+1) from sameJets h (t+1) c]
    have batch : accepted a (t+1) z=accepted b (t+1) z := by
      have stage : free a (t+1) z=free b (t+1) z := by unfold free; rw [offersEq]; rfl
      unfold accepted; rw [stage]
    rw [run,run,ih (by omega)]
    change advance a (t+1) z=advance b (t+1) z
    unfold advance; dsimp only; rw [batch]; congr 1
    ext pair
    obtain ⟨p,u⟩:=pair
    rw [memArrivals,memArrivals]
    by_cases nb : u∈neighbors (accepted b (t+1) z) p
    · obtain ⟨e,added,eps⟩:=(neighbor_iff _ _ _).mp nb
      have ⟨bd,bd',_⟩:=currentEdges (h:=h) (c:=c) (allTips h c t) added
      have point : siteBound (t+1) p := eps.elim (fun x => x.1 ▸ bd) (fun x => x.2 ▸ bd')
      have lim : p.1+p.2<3*(h:ℤ) := by dsimp [siteBound] at point; omega
      have allow : a.allowed p=b.allowed p := by simp [a,b,oneSide,insideCap,lim]
      rw [allow]
    · simp [nb]
theorem twoGasketCensusLoose (h k : ℕ) (c : ℤ) (size : 2≤h) (base : 5<c)
    (t : ℕ) (early : t<2*2^k) (stop : t≤2*h) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  apply twoGasketCensus h k (min c (3*(h:ℤ))) (by simp; omega) (min_le_right ..) t early stop
  rwa [capAtWidth h c t stop]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
def Seed.start (s : Seed) := 2*s.r-1
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace NativeDynamicsFacts
end NativeDynamicsFacts
open NativeDynamicsFacts
open RoomSource.Seed RoomSource.Frontier Frozen
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed RoomSource.Frontier
structure Frame where
  swap : Bool
  offset : Point
namespace Frame
def linear (g : Frame) (p : Point) : Point := if g.swap then p.swap else p
def point (g : Frame) (p : Point) : Point := g.offset + g.linear p
def inverse (g : Frame) (p : Point) : Point := g.linear (p-g.offset)
def edge (g : Frame) (e : Edge) : Edge := mkEdge (g.point e.1) (g.point e.2)
def record (g : Frame) (r : Point×Point) : Point×Point := (g.point r.1,g.point r.2)
def edges (g : Frame) (s : Finset Edge) := s.image g.edge
def records (g : Frame) (s : Finset (Point×Point)) := s.image g.record
@[simp] theorem inverse_point (g : Frame) (p : Point) : g.inverse (g.point p)=p := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases p with ⟨a,c⟩
  cases b <;> simp [inverse,point,linear]
@[simp] theorem point_inverse (g : Frame) (p : Point) : g.point (g.inverse p)=p := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases p with ⟨a,c⟩
  cases b <;> simp [inverse,point,linear]
theorem point_injective (g : Frame) : Function.Injective g.point :=
  fun p q h => by simpa using congrArg g.inverse h
@[simp] theorem pt_inj {g : Frame} {p q : Point} : g.point p=g.point q ↔ p=q :=
  g.point_injective.eq_iff
@[simp] theorem edge_mk (g : Frame) (p q : Point) :
    g.edge (mkEdge p q) = mkEdge (g.point p) (g.point q) := by
  rcases mk_cases p q with h|h <;> rw [h] <;> dsimp [edge]
  exact mk_swap _ _
@[simp] theorem edge_diag (g : Frame) (e : Edge) : isDiag (g.edge e)=isDiag e := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases e with ⟨⟨a,c⟩,⟨r,s⟩⟩
  unfold edge
  rw [diag_mk]
  cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [point,linear,isDiag,and_comm]
@[simp] theorem edge_opp (g : Frame) (e : Edge) :
    g.edge (oppDiag e) = oppDiag (g.edge e) := by
  change g.edge (mkEdge _ _)=oppDiag (mkEdge _ _)
  rw [edge_mk,opp_mk]
  rcases g with ⟨b,⟨x,y⟩⟩; rcases e with ⟨⟨a,c⟩,⟨r,s⟩⟩
  cases b <;> simp [point,linear] <;> exact mk_swap _ _
theorem edge_inj_iff (g : Frame) (e f : Edge) : g.edge e=g.edge f ↔
    mkEdge e.1 e.2=mkEdge f.1 f.2 := by
  constructor
  · intro eq
    rcases in_mk_edge eq with ⟨a,b⟩|⟨a,b⟩
    · rw [g.point_injective a,g.point_injective b]
    · rw [g.point_injective a,g.point_injective b,mk_swap]
  · intro eq
    change mkEdge _ _ = mkEdge _ _
    simpa using congrArg g.edge eq
theorem ends (g : Frame) (e : Edge) (p q : Point) :
    ((g.edge e).1=g.point p ∧ (g.edge e).2=g.point q ∨
      (g.edge e).1=g.point q ∧ (g.edge e).2=g.point p) ↔
    (e.1=p ∧ e.2=q ∨ e.1=q ∧ e.2=p) := by
  rcases mk_cases (g.point e.1) (g.point e.2) with h|h <;>
    simp only [edge,h,pt_inj] <;> tauto
theorem neighbor (g : Frame) (S : Finset Edge) (p q : Point) :
    g.point q∈neighbors (g.edges S) (g.point p) ↔ q∈neighbors S p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,hf,link⟩
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hf
    exact ⟨e,he,(g.ends e p q).mp link⟩
  · rintro ⟨e,he,link⟩
    exact ⟨g.edge e,Finset.mem_image_of_mem _ he,(g.ends e p q).mpr link⟩
theorem neighbors_image (g : Frame) (S : Finset Edge) (p : Point) :
    neighbors (g.edges S) (g.point p)=(neighbors S p).image g.point := by
  ext x
  obtain ⟨q,rfl⟩ : ∃q,g.point q=x := ⟨g.inverse x,g.point_inverse x⟩
  simp [g.neighbor,Finset.mem_image]
theorem vertex (g : Frame) (S : Finset Edge) (p : Point) :
    g.point p∈vertices (g.edges S) ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨g.inverse q,(g.neighbor S p _).mp (by simpa using hq)⟩
  · rintro ⟨q,hq⟩
    exact ⟨g.point q,(g.neighbor S p _).mpr hq⟩
@[simp] theorem mem_records (g : Frame) (A : Finset (Point×Point)) (p q : Point) :
    (g.point p,g.point q)∈g.records A ↔ (p,q)∈A := by
  simp only [records,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hm,h⟩
    have hp := g.point_injective (congrArg Prod.fst h)
    have hq := g.point_injective (congrArg Prod.snd h)
    change a=p at hp
    change b=q at hq
    simpa [hp,hq] using hm
  · intro hm
    exact ⟨(p,q),hm,rfl⟩
theorem direction (g : Frame) (p b : Point) (nz : p≠0) :
    g.linear b∈branchDirs (g.linear p) ↔ b∈branchDirs p := by
  rcases g with ⟨s,o⟩; rcases p with ⟨x,y⟩; rcases b with ⟨u,v⟩
  cases s
  · rfl
  · have nn : ¬(x=0 ∧ y=0) := by simpa [Prod.mk.injEq] using nz
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp [linear,branchDirs,hx,hy,Prod.mk.injEq] <;> tauto
theorem point_add (g : Frame) (p b : Point) :
    g.point (p+b)=g.point p+g.linear b := by
  rcases g with ⟨s,⟨i,j⟩⟩; rcases p with ⟨x,y⟩; rcases b with ⟨u,v⟩
  cases s <;> apply Prod.ext <;> dsimp [point,linear] <;> omega
theorem point_sub (g : Frame) (p q : Point) :
    g.point p-g.point q=g.linear (p-q) := by
  rcases g with ⟨s,⟨i,j⟩⟩; rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  cases s <;> apply Prod.ext <;> dsimp [point,linear] <;> omega
theorem branches_image {g : Frame} {p u : Point} (hd : p≠u) :
    g.edges (branches p u)=branches (g.point p) (g.point u) := by
  ext e
  change e∈(branches p u).image g.edge ↔
    e∈(branchDirs (g.point p-g.point u)).toFinset.image (fun b => mkEdge (g.point p) (g.point p+b))
  rw [point_sub]
  constructor
  · rintro he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨g.linear b,List.mem_toFinset.mpr ((g.direction _ _ (sub_ne_zero.mpr hd)).mpr (List.mem_toFinset.mp hb)),?_⟩
    change mkEdge _ _=g.edge (mkEdge p (p+b))
    rw [edge_mk,point_add]
  · intro he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    have inv (x : Point) : g.linear (g.linear x)=x := by rcases g with ⟨s,o⟩; cases s <;> simp [linear]
    have mem : g.linear b∈branchDirs (p-u) := (g.direction _ _ (sub_ne_zero.mpr hd)).mp (by simpa [inv] using List.mem_toFinset.mp hb)
    apply Finset.mem_image.mpr
    refine ⟨mkEdge p (p+g.linear b),Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr mem,rfl⟩,?_⟩
    rw [edge_mk,point_add,inv]
end Frame
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed RoomSource.Frontier
def Canonical (S : Finset Edge) : Prop := ∀ e∈S, mkEdge e.1 e.2=e
def Nonloops (S : Finset Edge) : Prop := ∀ e∈S, e.1≠e.2
structure ScriptOK (s : Script) : Prop where
  walls : Canonical s.walls
  jets : ∀ t, Canonical (s.jetsAt t)
  jetEnds : ∀ t, Nonloops (s.jetsAt t)
  seeds : ∀ r∈s.seeds, r.1≠r.2
namespace Frame
namespace TransportRoomFacts
end TransportRoomFacts
open TransportRoomFacts
def inverseEdge (g : Frame) (e : Edge) := mkEdge (g.inverse e.1) (g.inverse e.2)
def state (g : Frame) (z : State) : State := ⟨g.edges z.edges,g.records z.live⟩
def script (g : Frame) (s : Script) : Script where
  walls := g.edges s.walls
  jetsAt t := g.edges (s.jetsAt t)
  seeds := g.records s.seeds
  allowed p := s.allowed (g.inverse p)
  allowsEdge e := s.allowsEdge (g.inverseEdge e)
theorem inverseEdge_edge (g : Frame) (e : Edge) : g.inverseEdge (g.edge e)=mkEdge e.1 e.2 := by
  rcases mk_cases (g.point e.1) (g.point e.2) with eq|eq <;>
    simp only [inverseEdge,edge,eq,inverse_point]
  exact mk_swap _ _
theorem mem_edges {g : Frame} {S : Finset Edge} {e} (hc : Canonical S)
    (ce : mkEdge e.1 e.2=e) : g.edge e∈g.edges S ↔ e∈S := by
  constructor
  · intro hit
    obtain ⟨f,hf,eq⟩:=Finset.mem_image.mp hit
    have same := (g.edge_inj_iff f e).mp eq
    rw [hc f hf,ce] at same
    exact same ▸ hf
  · exact fun h => Finset.mem_image_of_mem _ h
theorem filter_edges {g : Frame} {S : Finset Edge} {p q : Edge → Prop}
    [DecidablePred p] [DecidablePred q] (same : ∀ e∈S, q (g.edge e) ↔ p e) :
    (g.edges S).filter q = g.edges (S.filter p) := by
  ext e
  constructor
  · intro he
    obtain ⟨im,keep⟩:=Finset.mem_filter.mp he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp im
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,(same _ hx).mp keep⟩,rfl⟩
  · intro he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨hs,keep⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs,(same _ hs).mpr keep⟩
theorem offers_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) :
    offers (g.script s) t (g.state z) = g.edges (offers s t z) := by
  ext e
  constructor
  · intro sup
    rcases Finset.mem_union.mp sup with ours|jet
    · obtain ⟨r,mem,br⟩:=Finset.mem_biUnion.mp ours
      obtain ⟨⟨p,u⟩,live,rfl⟩:=Finset.mem_image.mp mem
      change e∈branches (g.point p) (g.point u) at br
      rw [←g.branches_image (ok _ live)] at br
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp br
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),live,hx⟩),rfl⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp jet
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_right _ hx,rfl⟩
  · intro hit
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hit
    rcases Finset.mem_union.mp hx with ours|jet
    · obtain ⟨⟨p,u⟩,live,br⟩:=Finset.mem_biUnion.mp ours
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨g.record (p,u),Finset.mem_image_of_mem _ live,?_⟩
      change g.edge x∈branches (g.point p) (g.point u)
      rw [←g.branches_image (ok _ live)]
      exact Finset.mem_image_of_mem _ br
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ jet)
theorem rawCanonical {s : Script} {t : ℕ} {z : State} (jets : Canonical (s.jetsAt t)) :
    Canonical (offers s t z) := by
  intro e he
  rcases Finset.mem_union.mp he with ours|jet
  · obtain ⟨_,_,hit⟩:=Finset.mem_biUnion.mp ours
    obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hit
    exact canon_mk _ _
  · exact jets e jet
theorem free_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    free (g.script s) t (g.state z)=g.edges (free s t z) := by
  unfold free
  rw [g.offers_image s t z ok]
  apply filter_edges
  intro e he
  have canon := rawCanonical jets e he
  have cross := @mem_edges g z.edges (oppDiag e) hist (canon_mk _ _)
  simp only [state,script,inverseEdge_edge,canon,mem_edges hist canon,edge_diag,←edge_opp,cross]
theorem accepted_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    accepted (g.script s) t (g.state z)=g.edges (accepted s t z) := by
  have freeCanon : Canonical (free s t z) :=
    fun e he => rawCanonical jets e (Finset.mem_filter.mp he).1
  unfold accepted
  rw [g.free_image _ _ _ ok hist jets]
  apply filter_edges
  intro e _
  have cross := @mem_edges g _ (oppDiag e) freeCanon (canon_mk _ _)
  simp only [edge_diag,←edge_opp,cross]
theorem arrivals_image (g : Frame) (s : Script) (old new : Finset Edge) :
    arrivals (g.script s) (g.edges old) (g.edges new)=g.records (arrivals s old new) := by
  ext r
  rcases r with ⟨p,u⟩
  obtain ⟨v,rfl⟩ : ∃v,g.point v=p := ⟨g.inverse p,g.point_inverse p⟩
  obtain ⟨w,rfl⟩ : ∃w,g.point w=u := ⟨g.inverse u,g.point_inverse u⟩
  rw [mem_records,memArrivals,memArrivals,g.vertex,g.neighbor,g.neighbors_image,Finset.card_image_of_injective _ g.point_injective]
  simp [script]
theorem advance_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    advance (g.script s) t (g.state z)=g.state (advance s t z) := by
  unfold advance
  rw [g.accepted_image s t z ok hist jets]
  change State.mk (g.edges z.edges ∪ g.edges (accepted s t z))
      (arrivals (g.script s) (g.edges z.edges) (g.edges (accepted s t z))) = _
  rw [arrivals_image]
  simp only [state,edges,Finset.image_union]
private theorem TransportRoomFacts.branch_nonloop {p u b : Point} (hb : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    p≠(p.1+b.1,p.2+b.2) := by
  rcases b with ⟨a,d⟩; by_cases x : p.1-u.1=0 <;> by_cases y : p.2-u.2=0 <;>
    simp [branchDirs,x,y] at hb <;> rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    intro same <;> have x':=congrArg Prod.fst same <;> have y':=congrArg Prod.snd same <;>
    dsimp at x' y' <;> omega
private theorem TransportRoomFacts.goodRun (s : Script) (fine : ScriptOK s) (t : ℕ) :
    Canonical (run s t).edges ∧ ∀ r∈(run s t).live, r.1≠r.2 := by
  induction t with
  | zero => exact ⟨fine.walls,fine.seeds⟩
  | succ t ih =>
    have rc := @rawCanonical s (t+1) (run s t) (fine.jets _)
    have raw {e} (he : e∈accepted s (t+1) (run s t)) : e∈offers s (t+1) (run s t) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with old|new
      · exact ih.1 e old
      · exact rc e (raw new)
    · rintro ⟨p,u⟩ hr
      obtain ⟨_,_,_,hn⟩:=memArrivals.mp hr
      obtain ⟨e,he,ends⟩:=(neighbor_iff _ _ _).mp hn
      have nl : e.1≠e.2 := by
        rcases Finset.mem_union.mp (raw he) with internal|jet
        · obtain ⟨⟨v,w⟩,_,br⟩:=Finset.mem_biUnion.mp internal
          obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp br
          have diff:=branch_nonloop (List.mem_toFinset.mp hb)
          rcases mk_cases v (v.1+b.1,v.2+b.2) with eq|eq <;> rw [eq]
          · exact diff
          · exact Ne.symm diff
        · exact fine.jetEnds _ _ jet
      rcases ends with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq'] at nl
      · exact nl
      · exact Ne.symm nl
theorem run_image (g : Frame) (s : Script) (fine : ScriptOK s) (t : ℕ) :
    run (g.script s) t = g.state (run s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance _ (t+1) _=g.state (advance s (t+1) (run s t))
    rw [ih]
    obtain ⟨canon,live⟩:=goodRun s fine t
    exact g.advance_image _ _ _ live canon (fine.jets _)
end Frame
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
theorem obRearNative (s : Seed) (size : 2 ≤ s.H) {p : Point}
    (lo : 0≤p.1 ∧ 0≤p.2) (sum : p.1+p.2=(s.H:ℤ)-1) :
    let P := s.obTranslate p
    mkEdge P (P.1+1,P.2)∈structureAt s.start ∧
      mkEdge P (P.1,P.2+1)∈structureAt s.start := by
  let n := 2*s.r-2
  have rp : 2 ≤ s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n]; omega
  have even : n%2=0 := by dsimp [n]; omega
  have endT : s.start=n+1 := by dsimp [n,Seed.start]; omega
  let i := (s.U:ℤ)+p.1
  have cell := rearLives s (2*p.1+1) (by omega) (by omega) (by omega)
  have bit : slantBit n i := by
    unfold slantBit
    rw [show (n+1)/2=s.r-1 by dsimp [n]; omega]
    convert cell using 2 <;> dsimp [i,Seed.r,Seed.y] <;> omega
  have hot := (slantLeaf_iff_bit (fun _ h => slant_neighbors h) pos i).mpr bit
  have east := slant_added (n:=n) (i:=i) (j:=i+1) hot (by simp [even])
  have north := slant_added (n:=n) (i:=i) (j:=i) hot (by simp [even])
  let P := s.obTranslate p
  have a : alongSlant n i=P := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  have e : alongSlant (n+1) (i+1)=(P.1+1,P.2) := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  have f : alongSlant (n+1) i=(P.1,P.2+1) := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  change mkEdge (alongSlant n i) (alongSlant (n+1) (i+1))∈_ at east
  change mkEdge (alongSlant n i) (alongSlant (n+1) i)∈_ at north
  rw [a,e] at east; rw [a,f] at north
  rw [endT,structure_next pos]
  exact ⟨Finset.mem_union_right _ east,Finset.mem_union_right _ north⟩
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.Compact
namespace NativeFrontChartsFacts
end NativeFrontChartsFacts
open NativeFrontChartsFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Compact
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber Compact
open ToothpickGrowth.Room.Frozen.AxialChamber.SlantPascalFacts (extremes)
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
namespace AcceptedReplayFacts
end AcceptedReplayFacts
open AcceptedReplayFacts
open RoomSource.Seed RoomSource.Frontier
structure Fits (I : Point → Prop) (T : Edge → Prop) (g l : State) : Prop where
  history {e : Edge} : T e → (e∈g.edges ↔ e∈l.edges)
  seen {p : Point} : I p → (p∈vertices g.edges ↔ p∈vertices l.edges)
  tips {p u : Point} : I p → ((p,u)∈g.live ↔ (p,u)∈l.live)
def fromInside (I : Point → Prop) (z : State) (e : Edge) : Prop :=
  ∃ p u, I p ∧ (p,u)∈z.live ∧ e∈branches p u
def touches (e : Edge) (p : Point) : Prop := e.1=p ∨ e.2=p
structure Evidence (I : Point → Prop) (T : Edge → Prop) (a b : Script)
    (ta tb : ℕ) (g l : State) : Prop where
  allow {p} : I p → a.allowed p=b.allowed p
  allowEdge {e} : T e → a.allowsEdge e=b.allowsEdge e
  shadow {e} : T e → isDiag e=true → T (oppDiag e) ∨ oppDiag e∈b.walls
  barriers : b.walls⊆l.edges
  noWallCross {e} : T e → e∈accepted a ta g → isDiag e=true → oppDiag e∉b.walls
  parentAccepts {e} : T e → e∈free a ta g → e∈accepted a ta g
  emit {e} : T e → e∈b.jetsAt tb → e∈offers a ta g
  enter {e} : T e → e∈accepted a ta g → e∈b.jetsAt tb ∨ fromInside I g e
  localize {e} : T e → e∈offers b tb l → e∈b.jetsAt tb ∨ fromInside I l e
  watchedOuter {e p} : I p → p∉vertices g.edges → e∈accepted a ta g → touches e p → T e
  watchedLocal {e p} : I p → p∉vertices l.edges → e∈accepted b tb l → touches e p → T e
private theorem AcceptedReplayFacts.emitted {I s t z e} (h : fromInside I z e) : e∈offers s t z := by
  obtain ⟨p,u,_,pair,branch⟩:=h
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),pair,branch⟩)
private theorem AcceptedReplayFacts.flipInside {I T g l} (fit : Fits I T g l) (e : Edge) :
    fromInside I g e ↔ fromInside I l e := by
  constructor <;> rintro ⟨p,u,h,m,branch⟩
  · exact ⟨p,u,h,(fit.tips h).mp m,branch⟩
  · exact ⟨p,u,h,(fit.tips h).mpr m,branch⟩
theorem outerIffFree {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {e : Edge} (watched : T e) :
    e∈accepted a ta g ↔ e∈free b tb l := by
  constructor
  · intro add
    have dat:=Finset.mem_filter.mp (Finset.mem_filter.mp add).1
    apply Finset.mem_filter.mpr
    refine ⟨?_,(d.allowEdge watched) ▸ dat.2.1,fun old=>dat.2.2.1 ((fit.history watched).mpr old),?_⟩
    · rcases d.enter watched add with jet|inside
      · exact Finset.mem_union_right _ jet
      · exact emitted ((flipInside fit e).mp inside)
    · rintro ⟨dg,cross⟩
      rcases d.shadow watched dg with track|wall
      · exact dat.2.2.2 ⟨dg,(fit.history track).mpr cross⟩
      · exact d.noWallCross watched add dg wall
  · intro freeB
    obtain ⟨raw,allowed,absent,openCell⟩:=Finset.mem_filter.mp freeB
    apply d.parentAccepts watched
    apply Finset.mem_filter.mpr
    refine ⟨?_,(d.allowEdge watched) ▸ allowed,fun old=>absent ((fit.history watched).mp old),?_⟩
    · rcases d.localize watched raw with jet|inside
      · exact d.emit watched jet
      · exact emitted ((flipInside fit e).mpr inside)
    · rintro ⟨dg,cross⟩
      rcases d.shadow watched dg with tr|wall
      · exact openCell ⟨dg,(fit.history tr).mp cross⟩
      · exact openCell ⟨dg,d.barriers wall⟩
theorem sameAdds {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {e : Edge} (watched : T e) :
    e∈accepted a ta g ↔ e∈accepted b tb l := by
  have real:=outerIffFree fit d watched
  constructor
  · intro add
    apply Finset.mem_filter.mpr
    refine ⟨real.mp add,?_⟩
    rintro ⟨dg,opp⟩
    rcases d.shadow watched dg with track|wall
    · have both := (outerIffFree fit d track).mpr opp
      exact (Finset.mem_filter.mp add).2 ⟨dg,(Finset.mem_filter.mp both).1⟩
    · exact (Finset.mem_filter.mp opp).2.2.1 (d.barriers wall)
  · intro add; exact real.mpr (Finset.mem_filter.mp add).1
private theorem AcceptedReplayFacts.vacantStar {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {p} (withinRegion : I p) (empty : p∉vertices g.edges) :
    neighbors (accepted a ta g) p=neighbors (accepted b tb l) p := by
  have absent : p∉vertices l.edges := fun h=>empty ((fit.seen withinRegion).mpr h)
  ext u
  constructor <;> intro h <;> obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp h
  · have tracked := d.watchedOuter withinRegion empty added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(sameAdds fit d tracked).mp added,ends⟩
  · have tracked := d.watchedLocal withinRegion absent added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(sameAdds fit d tracked).mpr added,ends⟩
private theorem AcceptedReplayFacts.vertexUnion (A B : Finset Edge) (p : Point) :
    p∈vertices (A∪B) ↔ p∈vertices A ∨ p∈vertices B := by simp [vertices,Finset.union_biUnion]
theorem step {I T a b ta tb g l} (fit : Fits I T g l) (d : Evidence I T a b ta tb g l) :
    Fits I T (advance a ta g) (advance b tb l) := by
  constructor
  · intro e track
    change e∈g.edges∪accepted a ta g ↔ e∈l.edges∪accepted b tb l
    simp only [Finset.mem_union,fit.history track,sameAdds fit d track]
  · intro p inside
    change p∈vertices (g.edges∪accepted a ta g) ↔ p∈vertices (l.edges∪accepted b tb l)
    rw [vertexUnion,vertexUnion]
    by_cases old : p∈vertices g.edges
    · exact ⟨fun _=>Or.inl ((fit.seen inside).mp old),fun _=>Or.inl old⟩
    · have fresh : p∉vertices l.edges := fun h=>old ((fit.seen inside).mpr h)
      simp only [old,fresh,false_or,vertex_iff,vacantStar fit d inside old]
  · intro p u inside
    change (p,u)∈arrivals a g.edges _ ↔ (p,u)∈arrivals b l.edges _
    rw [memArrivals,memArrivals]
    by_cases old : p∈vertices g.edges
    · simp only [old,(fit.seen inside).mp old,not_true_eq_false,false_and]
    · rw [fit.seen inside,d.allow inside,vacantStar fit d inside old]
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end
section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
namespace MatchedReplayFacts
end MatchedReplayFacts
open MatchedReplayFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeLocalBoundsFacts
end WedgeLocalBoundsFacts
open WedgeLocalBoundsFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeShadowsFacts
end WedgeShadowsFacts
open WedgeShadowsFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NativeWedgeBaseFacts
end NativeWedgeBaseFacts
open NativeWedgeBaseFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier Frozen
theorem sideRoofNative (s : Seed) (i : ℕ) (hi : i<2*s.H) (upper : Bool) :
    mkEdge (s.translate (sideLip s.H upper i)) (s.translate (sideLip s.H upper (i+1)))∈
      structureAt (2*s.r+i+1) := by
  let n := 2*s.r+i
  let d := i/2
  let y := (s.translate (sideLip s.H upper i)).2
  let w := (s.translate (sideLip s.H upper (i+1))).2
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have rp : 0<s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n]; omega
  have ends := lipRows s d (by dsimp [d]; omega)
  have ny : pascal (n/2) y≠0 := by
    rw [show n/2=s.r+d by dsimp [n,d]; omega]
    cases upper
    · convert ends.1 using 2 <;> dsimp [y,Seed.translate,sideLip,d] <;> omega
    · convert ends.2 using 2 <;> dsimp [y,Seed.translate,sideLip,d] <;> omega
  have hot := (columnLeaf_iff_bit (fun _ h => column_neighbors h) pos y).mpr ny
  have added := outgoing_column_added (n:=n) (z:=y) (y:=w) hot (by
    cases upper <;> dsimp [n,y,w,Seed.translate,sideLip] <;> split <;> omega)
  have src : s.translate (sideLip s.H upper i)=((n:ℤ),y) := by
    apply Prod.ext <;> dsimp [Seed.translate,sideLip,n,y,w] <;> omega
  have dst : s.translate (sideLip s.H upper (i+1))=((n:ℤ)+1,w) := by
    apply Prod.ext <;> dsimp [Seed.translate,sideLip,n,y,w] <;> omega
  rw [src,dst,structure_next pos]; exact Finset.mem_union_right _ added
theorem obRoofNative (s : Seed) (i : ℕ) (hi : i<2*s.H) (lower : Bool) :
    let f : Point→Point := fun p => if lower then p.swap else p
    mkEdge (s.obTranslate (f (obLip s.H i))) (s.obTranslate (f (obLip s.H (i+1))))∈
      structureAt (s.start+i+1) := by
  let n := s.start+i
  let d := i/2
  let j := if lower then (s.U:ℤ)+s.H else (s.U:ℤ)+d
  let next := if lower then (s.U:ℤ)+s.H else (s.U:ℤ)+(i+1:ℕ)/2
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have rp : 0<s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n,Seed.start]; omega
  have ends := lipRows s d (by dsimp [d]; omega)
  have lit : slantBit n j := by
    unfold slantBit
    rw [show (n+1)/2=s.r+d by dsimp [n,d,Seed.start]; omega]
    cases lower
    · convert ends.1 using 2 <;> dsimp [j,Seed.r,Seed.y] <;> omega
    · convert ends.2 using 2 <;> dsimp [j,Seed.r,Seed.y] <;> omega
  have hot := (slantLeaf_iff_bit (fun _ h => slant_neighbors h) pos j).mpr lit
  have ed := slant_added (n:=n) (i:=j) (j:=next) hot (by
    by_cases parity : n%2=0 <;> simp only [parity,if_true,if_false] <;> cases lower <;> dsimp [j,next,d,n,Seed.start] at * <;> omega)
  let f : Point→Point := fun p => if lower then p.swap else p
  have start : s.obTranslate (f (obLip s.H i))=alongSlant n j := by
    cases lower <;> apply Prod.ext <;> dsimp [Seed.obTranslate,f,obLip,alongSlant,n,j,d,Seed.start,Seed.r] <;> omega
  have finish : s.obTranslate (f (obLip s.H (i+1)))=alongSlant (n+1) next := by
    cases lower <;> apply Prod.ext <;> dsimp [Seed.obTranslate,f,obLip,alongSlant,n,next,Seed.start,Seed.r] <;> omega
  change mkEdge (s.obTranslate (f _)) (s.obTranslate (f _))∈structureAt (n+1)
  rw [start,finish,structure_next pos]; exact Finset.mem_union_right _ ed
theorem sideWallDiag {H : ℕ} {p q : Point} (h : sideDiagonal (2*H) p q) :
    mkEdge p q∈(Frozen.axial H).walls := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  rcases h with rear|roof
  · apply Finset.mem_union_left _
    rcases rear with ⟨xz,low,high,odd,Xz,ys⟩
    let i := (y/2).toNat
    have ic : (i:ℤ)=y/2 := Int.toNat_of_nonneg (by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases ys with l|r
    · left; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
  · apply Finset.mem_union_right _
    obtain ⟨lo,hi,step,even,l|u⟩ := roof
    all_goals
      let i := (x-1).toNat
      have ic : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
    · left; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega
theorem obWallDiag {H : ℕ} {p q : Point} (h : obDiagonal H p q) :
    mkEdge p q∈(oblique H).walls := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  apply Finset.mem_union_right _
  apply Finset.mem_biUnion.mpr
  rcases h with d|d
  · dsimp [roofDiagonal] at d
    exact ⟨x.toNat,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl (by
      congr 1 <;> apply Prod.ext <;> dsimp [obLip] <;> omega))⟩
  · dsimp [roofDiagonal,Prod.swap] at d
    exact ⟨y.toNat,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr (by congr 1 <;> apply Prod.ext <;> dsimp [obLip,Prod.swap] <;> omega)))⟩
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace WallEvidenceFacts
end WallEvidenceFacts
open WallEvidenceFacts
open RoomSource.Seed RoomSource.Frontier Frozen
private theorem WallEvidenceFacts.sideLipSite {H i : ℕ} (size : i≤2*H) (up : Bool) :
    sideVertex (2*H) (sideLip H up i) := by
  right; cases up <;> dsimp [sideLip] <;> omega
private theorem WallEvidenceFacts.obLipSite {H i : ℕ} (size : i≤2*H) :
    obVertex H (obLip H i) ∧ obVertex H (obLip H i).swap := by
  constructor
  · right; left; dsimp [obLip,obRim]; omega
  · right; right; dsimp [obLip,obRim,Prod.swap]; omega
def WallEvidence (W : Point→Prop) (place : Point→Point) (e : Edge) : Prop :=
  ∃ a b, mkEdge a b=e ∧ W a ∧ W b ∧ ∃ n, mkEdge (place a) (place b)∈structureAt n
theorem sideWallEvidence (s : Seed) {e : Edge} (hit : e∈(Frozen.axial s.H).walls) :
    WallEvidence (sideVertex (2*s.H)) s.translate e := by
  rcases Finset.mem_union.mp hit with back|roof
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp back
    have hi : i<s.H := Finset.mem_range.mp ih
    let j : ℤ := 2*(i:ℤ)+1
    let a : Point := (0,j)
    have lo : 0<j := by dsimp [j]; omega
    have top : j<2*s.H := by dsimp [j]; omega
    have odd : j%2=1 := by dsimp [j]; omega
    have one (b : ℤ) (step : b=j-1 ∨ b=j+1) : WallEvidence (sideVertex (2*s.H)) s.translate (mkEdge a (1,b)) := by
      have diag : sideDiagonal (2*s.H) a (1,b) := Or.inl ⟨rfl,lo,top,odd,rfl,step⟩
      obtain ⟨n,_,found⟩ := sideDiagonalPlaced s diag
      exact ⟨a,(1,b),rfl,Or.inl (by dsimp [a]; omega),Or.inl (by dsimp; omega),n,found⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · exact one _ (Or.inl rfl)
    · rw [Finset.mem_singleton] at last; subst e; exact one _ (Or.inr rfl)
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp roof
    have hi : i<2*s.H := Finset.mem_range.mp ih
    have one (up : Bool) : WallEvidence (sideVertex (2*s.H)) s.translate
        (mkEdge (sideLip s.H up i) (sideLip s.H up (i+1))) :=
      ⟨_,_,rfl,sideLipSite (by omega) up,sideLipSite (by omega) up,_,sideRoofNative s i hi up⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · exact one false
    · rw [Finset.mem_singleton] at last; subst e; exact one true
theorem obWallEvidence (s : Seed) (size : 2 ≤ s.H) {e : Edge} (hit : e∈(oblique s.H).walls) :
    WallEvidence (obVertex s.H) s.obTranslate e := by
  rcases Finset.mem_union.mp hit with back|roof
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp back
    have hi : i<s.H := Finset.mem_range.mp ih
    let p : Point := (i,(s.H:ℤ)-1-i)
    have low : 0≤p.1 ∧ 0≤p.2 := by dsimp [p]; omega
    have sum : p.1+p.2=s.H-1 := by dsimp [p]; omega
    have old := obRearNative s size low sum
    have w : obVertex s.H p := Or.inl ⟨low.1,low.2,Or.inl sum⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · refine ⟨p,(p.1+1,p.2),rfl,w,Or.inl (by dsimp; omega),s.start,?_⟩
      convert old.1 using 2 <;> dsimp [Seed.obTranslate] <;> congr 1 <;> omega
    · rw [Finset.mem_singleton] at last; subst e
      refine ⟨p,(p.1,p.2+1),rfl,w,Or.inl (by dsimp; omega),s.start,?_⟩
      convert old.2 using 2 <;> dsimp [Seed.obTranslate] <;> congr 1 <;> omega
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp roof
    have hi : i<2*s.H := Finset.mem_range.mp ih
    rcases Finset.mem_insert.mp link with rfl|last
    · exact ⟨_,_,rfl,(obLipSite (by omega : i≤2*s.H)).1,(obLipSite (by omega : i+1≤2*s.H)).1,
        _,obRoofNative s i hi false⟩
    · rw [Finset.mem_singleton] at last; subst e
      exact ⟨_,_,rfl,(obLipSite (by omega : i≤2*s.H)).2,(obLipSite (by omega : i+1≤2*s.H)).2,
        _,obRoofNative s i hi true⟩
private theorem WallEvidenceFacts.eitherEndpoint {S : Finset Edge} {a b p : Point} (installed : mkEdge a b∈S)
    (endpt : p=a ∨ p=b) : p∈vertices S := by
  apply Finset.mem_biUnion.mpr
  refine ⟨_,installed,?_⟩
  rcases mk_cases a b with m|m <;> rw [m] <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
theorem sideStaticSite {H : ℕ} (hp : 0<H) {p : Point} (on : sideVertex (2*H) p) :
    p∈vertices (Frozen.axial H).walls := by
  rcases p with ⟨x,y⟩
  rcases on with rear|roof
  · dsimp at rear
    let i := (min (y/2) ((H:ℤ)-1)).toNat
    have index : (i:ℤ)=min (y/2) ((H:ℤ)-1) := Int.toNat_of_nonneg (by omega)
    let j : ℤ := 2*(i:ℤ)+1
    have pair (b : ℤ) (h : b=j-1 ∨ b=j+1) : mkEdge (0,j) (1,b)∈(Frozen.axial H).walls := by
      apply Finset.mem_union_left _
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_range.mpr (by omega),by
        rcases h with rfl|rfl <;> simp [j]⟩
    by_cases odd : y%2=1
    · apply eitherEndpoint (pair (j-1) (Or.inl rfl)); left
      apply Prod.ext <;> dsimp [j] <;> omega
    · apply eitherEndpoint (pair y (by dsimp [j]; omega)); right
      apply Prod.ext <;> dsimp <;> omega
  · dsimp at roof
    let i := ((x-1).toNat)
    have ic : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
    have hold (up : Bool) : sideLip H up i∈vertices (Frozen.axial H).walls := by
      let k := min i (2*H-1)
      have installed : mkEdge (sideLip H up k) (sideLip H up (k+1))∈(Frozen.axial H).walls := by
        apply Finset.mem_union_right _
        apply Finset.mem_biUnion.mpr
        refine ⟨k,Finset.mem_range.mpr (by dsimp [k]; omega),?_⟩
        cases up <;> simp
      apply eitherEndpoint installed
      by_cases top : i=2*H
      · right; congr 1; dsimp [k]; omega
      · left; congr 1; dsimp [k]; omega
    rcases roof.2.2 with low|hi
    · convert hold false using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega
    · convert hold true using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega
theorem obStaticSite {H : ℕ} (hp : 0<H) {p : Point} (on : obVertex H p) :
    p∈vertices (oblique H).walls := by
  rcases p with ⟨x,y⟩
  rcases on with rear|roof|roof
  · dsimp at rear
    let i := (min x ((H:ℤ)-1)).toNat
    have ic : (i:ℤ)=min x ((H:ℤ)-1) := Int.toNat_of_nonneg (by omega)
    let a : Point := (i,(H:ℤ)-1-i)
    have pair (b : Point) (h : b=(a.1+1,a.2) ∨ b=(a.1,a.2+1)) : mkEdge a b∈(oblique H).walls := by
      apply Finset.mem_union_left _
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_range.mpr (by omega),by rcases h with rfl|rfl <;> simp [a]⟩
    by_cases last : x=H
    · apply eitherEndpoint (pair _ (Or.inl rfl)); right; apply Prod.ext <;> dsimp [a] <;> omega
    · apply eitherEndpoint (pair _ (Or.inr rfl))
      rcases rear.2.2 with old|new
      · left; apply Prod.ext <;> dsimp [a] <;> omega
      · right; apply Prod.ext <;> dsimp [a] <;> omega
  all_goals
    let i := (min x y).toNat
    have ic : (i:ℤ)=min x y := Int.toNat_of_nonneg (by dsimp [obRim,Prod.swap] at *; omega)
    let k := min i (2*H-1)
    have hold (swap : Bool) :
        (if swap then (obLip H i).swap else obLip H i)∈vertices (oblique H).walls := by
      let f : Point→Point := fun p => if swap then p.swap else p
      have installed : mkEdge (f (obLip H k)) (f (obLip H (k+1)))∈(oblique H).walls := by
        apply Finset.mem_union_right _
        apply Finset.mem_biUnion.mpr
        refine ⟨k,Finset.mem_range.mpr (by dsimp [k]; omega),?_⟩
        cases swap <;> simp [f]
      apply eitherEndpoint installed
      change f (obLip H i)=f (obLip H k) ∨ f (obLip H i)=f (obLip H (k+1))
      by_cases top : i=2*H
      · right; congr 2; dsimp [k]; omega
      · left; congr 2; dsimp [k,obRim,Prod.swap] at *; omega
    first
    | convert hold false using 1; apply Prod.ext <;> dsimp [obLip,obRim,Prod.swap] at * <;> omega
    | convert hold true using 1; apply Prod.ext <;> dsimp [obLip,obRim,Prod.swap] at * <;> omega
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace AxialCageFacts
end AxialCageFacts
open AxialCageFacts
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
private theorem AxialCageFacts.unitTurn {p u : Point} (adj : Adjacent p u) (neq : p≠u) {b}
    (turn : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    Adjacent p (p.1+b.1,p.2+b.2) ∧ p≠(p.1+b.1,p.2+b.2) := by
  have nz : p.1≠u.1 ∨ p.2≠u.2 := by
    by_contra! no;exact neq (Prod.ext no.1 no.2)
  rcases p with ⟨x,y⟩
  dsimp [Adjacent] at adj ⊢
  dsimp [branchDirs] at turn
  split at turn <;> (try split at turn)
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at turn
    rcases turn with rfl|rfl <;> simp only [Prod.mk.injEq] <;> dsimp at * <;> omega
private theorem AxialCageFacts.wallIncluded (s : Script) (n : ℕ) : s.walls⊆(run s n).edges := by
  induction n with
  | zero=>exact fun _ h=>h
  | succ n ih=>exact ih.trans Finset.subset_union_left
private theorem AxialCageFacts.oldPt {h : ℕ} {M : Point→Bool} {t : ℕ} {p u}
    (hot : (p,u)∈(run (withCuts (axial h).walls (axialJets h) M) t).live) :
    p∈vertices (run (withCuts (axial h).walls (axialJets h) M) t).edges := by
  cases t with
  | zero=>simp [run,initial,withCuts] at hot
  | succ _ =>
    obtain ⟨e,a,pair⟩:=(neighbor_iff _ _ _).mp (memArrivals.mp hot).2.2.2
    apply Finset.mem_biUnion.mpr;refine ⟨e,Finset.mem_union_right _ a,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton];tauto
private theorem AxialCageFacts.jetData {h t : ℕ} {p q : Point} (hit : (p,q)∈axialJets h t) :
    sideVertex (2*h) p ∧ sideInside (2*h) q ∧ Adjacent p q ∧ p≠q := by
  unfold axialJets at hit
  split at hit
  next cond =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideInside,sideVertex,Adjacent] <;> simp only [Prod.mk.injEq] <;> omega
  next=>simp at hit
theorem capturedAxial (h : ℕ) (hp : 0<h) (M : Point→Bool) (t : ℕ) :
    ∀ p u, (p,u)∈(run (withCuts (axial h).walls (axialJets h) M) t).live →
      sideInside (2*h) p ∧ M p=true ∧ Adjacent p u ∧ p≠u := by
  let sc:=withCuts (axial h).walls (axialJets h) M
  induction t with
  | zero=>simp [run,initial,withCuts]
  | succ t ih=>
    intro p u hot
    obtain ⟨new,allowed,_,neigh⟩:=memArrivals.mp hot
    obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp neigh
    have walls := wallIncluded sc t
    have old (p : Point) (rim : sideVertex (2*h) p) : p∈vertices (run sc t).edges := by
      obtain ⟨e,mem,site⟩:=Finset.mem_biUnion.mp (sideStaticSite hp rim)
      exact Finset.mem_biUnion.mpr ⟨e,walls mem,site⟩
    have endpoints {a b : Point} (eq : mkEdge a b=e) (older : a∈vertices (run sc t).edges) :
        a=u ∧ b=p := by
      rcases mk_cases a b with m|m <;> rw [m] at eq <;> subst e <;> dsimp at ends <;>
        rcases ends with ⟨f,g⟩|⟨f,g⟩ <;> first | exact ⟨f,g⟩ | exact ⟨g,f⟩ |
          subst p;exact (new older).elim
    have freeE:=Finset.mem_filter.mp (Finset.mem_filter.mp added).1
    rcases Finset.mem_union.mp freeE.1 with branch|nozzle
    · obtain ⟨⟨a,v⟩,lit,hit⟩:=Finset.mem_biUnion.mp branch
      obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp hit
      obtain ⟨inner,_,same,nz⟩:=ih a v lit
      obtain ⟨step,moved⟩:=unitTurn same nz (List.mem_toFinset.mp dir)
      obtain ⟨rfl,whereAt⟩:=endpoints eq (oldPt lit)
      rw [whereAt] at step moved
      have adj : Adjacent p a := by dsimp [Adjacent] at step ⊢;omega
      refine ⟨?_,allowed,adj,moved.symm⟩
      by_contra out
      rcases sideBarrier (M:=2*(h:ℤ)) (by omega) inner out adj with rim|⟨xx,yy,cross⟩
      · exact new (old p rim)
      · have re : mkEdge a p=e := whereAt ▸ eq
        have dg : isDiag e=true := by rw [←re,diag_mk];simp [Ne.symm xx,Ne.symm yy]
        apply freeE.2.2.2
        refine ⟨dg,walls ?_⟩
        rw [←re,opp_mk]
        rcases cross with a|b
        · rw [mk_swap];exact sideWallDiag a
        · exact sideWallDiag b
    · obtain ⟨⟨a,b⟩,sel,eq⟩:=Finset.mem_image.mp nozzle
      obtain ⟨jet,_⟩:=Finset.mem_filter.mp sel
      obtain ⟨rim,inner,near,diff⟩:=jetData jet
      obtain ⟨rfl,rfl⟩:=endpoints eq (old a rim)
      exact ⟨inner,allowed,by dsimp [Adjacent] at near ⊢;omega,diff.symm⟩
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace PlacedChildrenFacts
end PlacedChildrenFacts
open PlacedChildrenFacts
open RoomSource.Seed RoomSource.Frontier Primary
def northFrame (s : Seed) : Frame := ⟨true,(1+s.y,2*(s.r:ℤ)-4)⟩
def slantFrame (s : Seed) : Frame := ⟨false,(2*(s.U:ℤ)+s.V+s.H+2,(s.U:ℤ)+2*s.V+s.H)⟩
@[simp] theorem northAt (s : Seed) (p : Point) : (northFrame s).point p=northPlace s p := rfl
@[simp] theorem slantAt (s : Seed) (p : Point) : (slantFrame s).point p=slantPlace s p := rfl
def northMask (s : Seed) (c : ℤ) (p : Point) : Bool :=
  decide (1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c)
def slantMask (s : Seed) (c : ℤ) (p : Point) : Bool := insideCap c (slantPlace s p)
def northChild (s : Seed) (c : ℤ) : Script :=
  withCuts (axial s.H).walls (axialJets s.H) (northMask s c)
def slantChild (s : Seed) (c : ℤ) : Script :=
  withCuts (oblique s.H).walls (obJets s.H) (slantMask s c)
private theorem PlacedChildrenFacts.withCutsOK {wall : Finset Edge} {jets : ℕ→Finset (Point×Point)} (M : Point→Bool)
    (canon : Canonical wall) (sep : ∀ t r, r∈jets t → r.1≠r.2) :
    ScriptOK (withCuts wall jets M) := by
  refine ⟨canon,?_,?_,?_⟩
  · intro t e m
    obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp m; exact canon_mk _ _
  · intro t e m
    obtain ⟨r,yes,rfl⟩:=Finset.mem_image.mp m
    have ne:=sep t r (Finset.mem_filter.mp yes).1
    change (mkEdge r.1 r.2).1≠(mkEdge r.1 r.2).2
    rcases mk_cases r.1 r.2 with ord|ord <;> rw [ord] <;> first | exact ne | exact Ne.symm ne
  · simp [withCuts]
theorem northOK (s : Seed) (c : ℤ) : ScriptOK (northChild s c) := by
  apply withCutsOK
  · intro e m
    rcases Finset.mem_union.mp m with rear|roof
    all_goals obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp ‹_›
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at m
    all_goals rcases m with rfl|rfl <;> exact canon_mk _ _
  · intro t r m; unfold axialJets at m
    split at m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> simp <;> omega
    · simp at m
theorem slantOK (s : Seed) (c : ℤ) : ScriptOK (slantChild s c) := by
  apply withCutsOK
  · intro e m
    rcases Finset.mem_union.mp m with rear|roof
    all_goals obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp ‹_›
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at m
    all_goals rcases m with rfl|rfl <;> exact canon_mk _ _
  · intro t r m; unfold obJets at m
    split at m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> simp [obLip,Prod.ext_iff]
    · simp at m
theorem northPlacedTips (s : Seed) (c : ℤ) (t : ℕ) (p u : Point) :
    (northPlace s p,northPlace s u)∈(run ((northFrame s).script (northChild s c)) t).live ↔
    (p,u)∈(run (northChild s c) t).live := by
  rw [(northFrame s).run_image _ (northOK s c)]
  exact (northFrame s).mem_records _ _ _
theorem slantPlacedTips (s : Seed) (c : ℤ) (t : ℕ) (p u : Point) :
    (slantPlace s p,slantPlace s u)∈(run ((slantFrame s).script (slantChild s c)) t).live ↔
    (p,u)∈(run (slantChild s c) t).live := by
  rw [(slantFrame s).run_image _ (slantOK s c)]
  exact (slantFrame s).mem_records _ _ _
theorem northLocalSource (s : Seed) (c : ℤ) (t : ℕ) {p u : Point}
    (live : (northPlace s p,northPlace s u)∈(run ((northFrame s).script (northChild s c)) t).live) :
    sideInside (2*s.H) p ∧ northMask s c p=true :=
  ((Oblique.capturedAxial s.H (by dsimp [Seed.H]; positivity) (northMask s c) t p u
    ((northPlacedTips s c t p u).mp live)).imp_right And.left)
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
open RoomSource.Seed RoomSource.Frontier
def Direct (I admitted : Point → Prop) (e : Edge) : Prop :=
  admitted e.1 ∧ admitted e.2 ∧ (I e.1 ∨ I e.2)
def Watch (I admitted : Point → Prop) (walls : Finset Edge) (e : Edge) : Prop :=
  mkEdge e.1 e.2=e ∧ e∉walls ∧
    (Direct I admitted e ∨ isDiag e=true ∧ Direct I admitted (oppDiag e))
theorem watchShadow {I admitted W e} (h : Watch I admitted W e) (dg : isDiag e=true) :
    Watch I admitted W (oppDiag e) ∨ oppDiag e∈W := by
  by_cases fixed : oppDiag e∈W
  · exact Or.inr fixed
  left
  have canon : mkEdge (oppDiag e).1 (oppDiag e).2=oppDiag e := canon_mk _ _
  refine ⟨canon,fixed,?_⟩
  rcases h.2.2 with direct|mirror
  · right; refine ⟨opposite_is_diagonal dg,?_⟩
    have inv : oppDiag (oppDiag e)=e := by
      calc
        oppDiag (oppDiag e)=oppDiag (oppDiag (mkEdge e.1 e.2)) := congrArg (fun f=>oppDiag (oppDiag f)) h.1.symm
        _ = mkEdge e.1 e.2 := by rw [opp_mk,opp_mk]
        _ = e := h.1
    rwa [inv]
  · exact Or.inl mirror.2
theorem watchArrival {I admitted W e p} (inside : I p)
    (whereAt : touches e p) (canon : mkEdge e.1 e.2=e) (off : e∉W)
    (allowed : admitted e.1 ∧ admitted e.2) : Watch I admitted W e := by
  refine ⟨canon,off,Or.inl ⟨allowed.1,allowed.2,?_⟩⟩
  rcases whereAt with e|e
  · exact Or.inl (e ▸ inside)
  · exact Or.inr (e ▸ inside)
theorem runFitsUntil {I T} (a b : Script) (start lim : ℕ)
    (initial : Fits I T (run a start) (run b 0))
    (data : ∀ t, t<lim → Evidence I T a b (start+t+1) (t+1) (run a (start+t)) (run b t)) :
    ∀ t, t≤lim → Fits I T (run a (start+t)) (run b t) := by
  intro t
  induction t with
  | zero => intro _;simpa using initial
  | succ t ih => intro h;exact step (ih (by omega)) (data t (by omega))
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace InitialNorthFacts
end InitialNorthFacts
open InitialNorthFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
private theorem InitialNorthFacts.adjMk {p q : Point} (near : Adjacent p q) :
    Adjacent (mkEdge p q).1 (mkEdge p q).2 := by
  rcases mk_cases p q with ab|ab <;> rw [ab] <;> dsimp [Adjacent] at near ⊢ <;> omega
theorem historyUnit {h t : ℕ} {c : ℤ} {e : Edge} (he : e∈(run (oneSide h c) t).edges) :
    Adjacent e.1 e.2 := by
  induction t with
  | zero =>
    rcases Finset.mem_union.mp he with back|roof
    · obtain ⟨_,_,b⟩:=Finset.mem_biUnion.mp back
      simp only [Finset.mem_insert,Finset.mem_singleton] at b
      rcases b with rfl|rfl <;> apply adjMk <;> dsimp [Adjacent] <;> omega
    · obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp roof
      apply adjMk; dsimp [Adjacent,sideLip]; omega
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|add
    · exact ih old
    · obtain ⟨hf,_⟩:=Finset.mem_filter.mp add
      obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
      obtain ⟨p,q,rfl,_,_,_,_,dir⟩:=offerOrigin (liveColor h c t) raw
      apply adjMk; unfold heading at dir; unfold Adjacent; split at dir <;> omega
def northInterior (s : Seed) (c : ℤ) (p : Point) : Prop :=
  sideInside (2*s.H) ((northFrame s).inverse p) ∧ 1<p.1 ∧ p.1+p.2<c
theorem insideAt {s : Seed} {c : ℤ} {p : Point} :
    northInterior s c (northPlace s p) ↔ sideInside (2*s.H) p ∧ 1<(northPlace s p).1 ∧
      (northPlace s p).1+(northPlace s p).2<c := by
  unfold northInterior; rw [←northAt,Frame.inverse_point,northAt]
def admittedNorth (c : ℤ) (p : Point) : Prop := 1<p.1 ∧ p.1+p.2<c
def northWatched (s : Seed) (c : ℤ) : Edge→Prop :=
  Watch (northInterior s c) (admittedNorth c) ((northFrame s).script (northChild s c)).walls
theorem northInteriorBounds {s : Seed} {c : ℤ} {q : Point} (inn : northInterior s c q) :
    q.1≤(s.r:ℤ) ∧ 2*(s.r:ℤ)-3≤q.2 := by
  let v:=(northFrame s).inverse q
  have eq : northPlace s v=q := (northFrame s).point_inverse _
  have iv : sideInside (2*s.H) v := inn.1
  rw [←eq]; dsimp [sideInside,northPlace,Seed.r,Seed.y] at iv ⊢; omega
private theorem InitialNorthFacts.northInitiallyClear {s : Seed} {h : ℕ} {c : ℤ} {p q v : Point}
    (age : 3 ≤ s.r) (inside : northInterior s c v)
    (x : v.1=p.1 ∨ v.1=q.1) (y : v.2=p.2 ∨ v.2=q.2)
    (old : mkEdge p q∈(run (oneSide h c) (2*s.r-2)).edges) : False := by
  have east:=inside.2.1
  have xy:=northInteriorBounds inside
  have dist:=historyUnit old
  rcases mk_cases p q with ab|ab <;> rw [ab] at dist <;> dsimp [Adjacent] at dist
  all_goals
    have alt:=oldSegment old
    unfold onLip siteBound at alt; omega
private theorem InitialNorthFacts.quietStart {s : Seed} {h : ℕ} {c : ℤ} {p : Point}
    (age : 3 ≤ s.r) (inside : northInterior s c p) :
    p∉vertices (run (oneSide h c) (2*s.r-2)).edges := by
  have bd:=northInteriorBounds inside
  exact topVacant (by omega) inside.2.1 (by omega)
private theorem InitialNorthFacts.localNotWall {s : Seed} {c : ℤ} {p : Point} (inside : northInterior s c p) :
    p∉vertices ((northFrame s).script (northChild s c)).walls := by
  let g:=northFrame s
  let a:=g.inverse p
  have round : g.point a=p := g.point_inverse _
  intro on
  change p∈vertices (g.edges (axial s.H).walls) at on
  rw [←round,g.vertex] at on
  obtain ⟨e,he,ends⟩:=Finset.mem_biUnion.mp on
  obtain ⟨v,w,eq,rv,rw',_⟩:=sideWallEvidence s he
  rw [←eq] at ends
  have iv : sideInside (2*s.H) a := inside.1
  rcases mk_cases v w with eq|eq <;> rw [eq] at ends <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends <;>
    rcases ends with rfl|rfl <;> dsimp [sideInside,sideVertex] at iv rv rw' <;> omega
theorem northInitial (s : Seed) (h : ℕ) (c : ℤ) (age : 3 ≤ s.r) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2)) (initial ((northFrame s).script (northChild s c))) := by
  constructor
  · intro e tr
    have new : e∉(run (oneSide h c) (2*s.r-2)).edges := by
      intro old
      have base : mkEdge e.1 e.2∈(run (oneSide h c) (2*s.r-2)).edges := by rw [tr.1]; exact old
      rcases tr.2.2 with direct|⟨_,shadow⟩
      · rcases direct.2.2 with l|r
        · exact northInitiallyClear (p:=e.1) (q:=e.2) age l (Or.inl rfl) (Or.inl rfl) base
        · exact northInitiallyClear (p:=e.1) (q:=e.2) age r (Or.inr rfl) (Or.inr rfl) base
      · rcases shadow.2.2 with v|v
        all_goals unfold oppDiag at v
        all_goals
          rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with sq|sq <;> rw [sq] at v <;>
            first | exact northInitiallyClear (p:=e.1) (q:=e.2) age v (Or.inl rfl) (Or.inr rfl) base
                  | exact northInitiallyClear (p:=e.1) (q:=e.2) age v (Or.inr rfl) (Or.inl rfl) base
    change _ ↔ e∈((northFrame s).script (northChild s c)).walls
    exact iff_of_false new tr.2.1
  · intro p inside
    exact iff_of_false (quietStart age inside) (localNotWall inside)
  · intro p u inside
    have clear := quietStart (h:=h) age inside
    have left : (p,u)∉(run (oneSide h c) (2*s.r-2)).live := fun hl=>clear (liveOld (s:=oneSide h c) rfl hl)
    have right : (p,u)∉(initial ((northFrame s).script (northChild s c))).live := by
      simp [initial,Frame.script,Frame.records,northChild,withCuts]
    exact iff_of_false left right
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
def northTravel (p q : Point) : Prop :=
  if p.1%2=0 then q.1=p.1+1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1)
  else (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1))
theorem northRimTravel (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) p) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) (reach : (northPlace s p).2≤2*(h:ℤ)-2)
    (hl : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (br : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    northTravel p q ∧ (t:ℤ)=2*(s.r:ℤ)-2+p.1 := by
  obtain ⟨n,y,seen⟩:=northVertexBorn s base age big wall right cap reach
  have tc:=northWallClock (a:=n) (by omega) seen hl
  have top : (northPlace s p).2=(t:ℤ)-2 := by omega
  have hy:=topDirection hl top
  have old:=(allTips _ _ _ _ _ hl).2
  have ts : (t:ℤ)=2*(s.r:ℤ)-2+p.1 := by dsimp [northPlace] at y; omega
  refine ⟨?_,ts⟩
  dsimp [northPlace] at hy old br
  by_cases ev : p.1%2=0
  · have even : t%2=0 := by omega
    rw [heading,if_pos even] at old
    have hz : 1+s.y+p.2-u.1=0 := by omega
    simp only [branchDirs,hz,hy,decide_true,if_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at br
    rw [northTravel,if_pos ev]; omega
  · have odd : t%2≠0 := by omega
    rw [heading,if_neg odd] at old
    have nz : 1+s.y+p.2-u.1≠0 := by omega
    simp only [branchDirs,nz,hy,if_false,one_ne_zero,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at br
    rw [northTravel,if_neg ev]; omega
theorem northGeometricInlet {H : ℕ} {p q : Point} (wall : sideVertex (2*H) p)
    (inside : sideInside (2*H) q) (move : northTravel p q) :
    p.1=1 ∨ (p,q)∈axialJets H (p.1+1).toNat := by
  by_cases one : p.1=1
  · exact Or.inl one
  right
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  dsimp only [sideVertex,sideInside,Prod.fst,Prod.snd] at wall inside
  have facts : 3≤x ∧ x+1≤2*(H:ℤ) ∧ x%2=1 ∧ X=x ∧
      ((y=(x-1)/2 ∧ Y=y+1) ∨ (y=2*(H:ℤ)-(x-1)/2 ∧ Y=y-1)) := by
    unfold northTravel at move; dsimp at move one
    split at move <;> omega
  have tx : (((x+1).toNat:ℕ):ℤ)=x+1 := Int.toNat_of_nonneg (by omega)
  unfold axialJets
  rw [if_pos ⟨by omega,by omega,by omega⟩]
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  rcases facts.2.2.2.2 with lower|upper
  · left; omega
  · right; omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem northRearQuiet (s : Seed) {h : ℕ} {c y : ℤ} (base : 5<c) (age : 3 ≤ s.r)
    (big : 2 ≤ s.H) (size : s.r-1≤h) (lo : 0<y) (hi : y<2*s.H) (even : y%2=0)
    (right : 1<(northPlace s (1,y)).1) (cap : (northPlace s (1,y)).1+(northPlace s (1,y)).2<c)
    (t : ℕ) (u : Point) : (northPlace s (1,y),u)∉(run (oneSide h c) t).live := by
  let p:=northPlace s (1,y)
  intro record
  obtain ⟨n,yn,seen⟩:=northRearSeen (h:=h) s base age big size (p:=(1,y))
    (by dsimp; omega) right cap
  have tclock:=northWallClock (p:=p) (a:=n) (by dsimp [p]; omega) seen record
  have tm : t=2*s.r-1 := by dsimp [northPlace] at yn; omega
  have row : pascal s.r (s.y+y)=0 := by
    have left:=rearLives s (y-1) (by omega) (by omega) (by omega)
    have right':=rearLives s (y+1) (by omega) (by omega) (by omega)
    have one : ∀ a : ZMod 2, a≠0 → a=1 := by decide
    have recurrence := congrFun (show pascal s.r=pascal ((s.r-1)+1) by congr 1; omega) (s.y+y)
    change pascal s.r (s.y+y)=pascal (s.r-1) (s.y+y-1)+pascal (s.r-1) (s.y+y+1) at recurrence
    rw [show s.y+y-1=s.y+(y-1) by omega,show s.y+y+1=s.y+(y+1) by omega,one _ left,one _ right'] at recurrence
    exact recurrence.trans (by decide)
  let n0:=s.r-3
  have ni : n0+3=s.r := by dsimp [n0]; omega
  have time : 4+2*n0+1=t := by omega
  have pos : 1<p.1 := right
  have clip : p.1+3+2*(n0:ℤ)<c := by dsimp [p,northPlace] at cap ⊢; omega
  have form:=northOddSigned (h:=h) (by omega) base n0 (by omega) p.1 pos clip
  rw [time,ni,show p.1-1=s.y+y by dsimp [p,northPlace]; omega,row] at form
  have pe : northSite t p.1=p := by
    apply Prod.ext <;> dsimp [northSite,p,northPlace] <;> omega
  have hit : northSite t p.1∈points (run (oneSide h c) t) := by rw [pe]; exact point_mem.mpr ⟨u,record⟩
  rw [northBit,if_pos hit] at form
  exact one_ne_zero form
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthNozzleOnlyFacts
end NorthNozzleOnlyFacts
open NorthNozzleOnlyFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem NorthNozzleOnlyFacts.centerZero (n : ℕ) : pascal (n+1) 0=0 := by
  have sym (r : ℕ) (z : ℤ) : pascal r (-z)=pascal r z := by
    induction r generalizing z with
    | zero => simp [pascal]
    | succ r ih =>
      change pascal r (-z-1)+pascal r (-z+1)=pascal r (z-1)+pascal r (z+1)
      rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
  change pascal n (-1)+pascal n 1=0
  rw [sym,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
theorem uniqueOrigin {s : Script} {earlier added : Finset Edge} {p u v : Point}
    (left : (p,u)∈arrivals s earlier added) (right : (p,v)∈arrivals s earlier added) : u=v := by
  obtain ⟨_,_,one,m⟩:=memArrivals.mp left
  obtain ⟨_,_,_,m'⟩:=memArrivals.mp right
  obtain ⟨w,eq⟩:=Finset.card_eq_one.mp one
  rw [eq,Finset.mem_singleton] at m m'; exact m.trans m'.symm
private theorem NorthNozzleOnlyFacts.noRearLaunch (s : Seed) {h t : ℕ} {c y : ℤ} {q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (lim : s.r-1≤h)
    (yl : 0≤y) (yu : y≤2*s.H) (even : y%2=0)
    (inside : sideInside (2*s.H) q)
    (right : 1<(northPlace s (1,y)).1) (cap : (northPlace s (1,y)).1+(northPlace s (1,y)).2<c)
    (hot : (northPlace s (1,y),u)∈(run (oneSide h c) t).live)
    (branch : northPlace s q-northPlace s (1,y)∈branchDirs ((northPlace s (1,y)).1-u.1,(northPlace s (1,y)).2-u.2)) : False := by
  by_cases mid : 0<y ∧ y<2*s.H
  · exact northRearQuiet s base age big lim mid.1 mid.2 even right cap t u hot
  have ends : y=0 ∨ y=2*s.H := by omega
  let dx : ℤ:=if y=0 then -1 else 1
  let x:=(northPlace s (1,y)).1
  let prior:=x-dx
  have unit : dx=1 ∨ dx= -1 := by dsimp [dx]; split <;> simp_all
  have now:=lipRows s 0 (by omega)
  have row := rearLives s (y-dx) (by dsimp [dx]; split <;> omega) (by dsimp [dx]; split <;> omega)
    (by dsimp [dx]; split <;> omega)
  have num : pascal s.r (x-1)≠0 := by
    rcases ends with v|v
    · convert now.1 using 2 <;> dsimp [x,northPlace] <;> omega
    · convert now.2 using 2 <;> dsimp [x,northPlace] <;> omega
  have previous : pascal (s.r-1) (x-dx-1)≠0 := by
    rwa [show x-dx-1=s.y+(y-dx) by dsimp [x,northPlace]; omega]
  have off : x-dx-1≠0 := by
    intro eq; rw [eq] at previous
    have z:=centerZero (s.r-2)
    rw [show s.r-2+1=s.r-1 by omega] at z
    exact previous z
  have rx : 1<x := right
  let n:=s.r-3
  have nr : n+3=s.r := by dsimp [n]; omega
  have nprev : n+2=s.r-1 := by omega
  have cut : x+3+2*(n:ℤ)<c := by dsimp [x,northPlace,n] at cap ⊢; omega
  have known:=northOddFrom (h:=h) (by omega) base n (by omega) x dx unit right (by omega)
    cut (by rwa [nr]) (by rwa [nprev])
  have seen:=northRearSeen (h:=h) s base age big lim (p:=(1,y)) (by dsimp; omega) right cap
  obtain ⟨j,jtime,jseen⟩:=seen
  have time:=northWallClock (a:=j) (by omega) jseen hot
  have time' : t=4+2*n+1 := by dsimp [northPlace] at jtime; omega
  have pe : (x,3+2*(n:ℤ))=northPlace s (1,y) := by apply Prod.ext <;> dsimp [x,northPlace] <;> omega
  rw [pe] at known
  rw [time'] at hot
  have orig:=uniqueOrigin hot known
  rw [orig] at branch
  have de : northPlace s q-northPlace s (1,y)=(q.2-y,q.1-1) := by
    apply Prod.ext <;> dsimp [northPlace] <;> omega
  have hx : (northPlace s (1,y)).1-(x-dx)=dx := by dsimp [x,northPlace]; omega
  have hy : (northPlace s (1,y)).2-(2+2*(n:ℤ))=1 := by dsimp [northPlace]; omega
  change northPlace s q-northPlace s (1,y)∈
    branchDirs ((northPlace s (1,y)).1-(x-dx),(northPlace s (1,y)).2-(2+2*(n:ℤ))) at branch
  rw [de,hx,hy] at branch
  dsimp [sideInside] at inside
  rcases ends with v|v
  · have mv : dx= -1 := by simp [dx,v]
    rw [mv] at branch; simp [branchDirs,Prod.ext_iff] at branch; omega
  · have non : y≠0 := by omega
    have mv : dx=1 := by simp [dx,non]
    rw [mv] at branch; simp [branchDirs,Prod.ext_iff] at branch; omega
theorem northOnlyScripted (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) p) (inside : sideInside (2*s.H) q) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) (reach : (northPlace s p).2≤2*(h:ℤ)-2)
    (hl : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (br : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    (p,q)∈axialJets s.H (t+1-(2*s.r-2)) := by
  obtain ⟨move,tm⟩:=northRimTravel s base age big wall right cap reach hl br
  have nonneg : 0≤p.1 := by dsimp [sideVertex] at wall; omega
  have step : t+1-(2*s.r-2)=(p.1+1).toNat := by omega
  rw [step]
  rcases northGeometricInlet wall inside move with back|done
  · obtain ⟨x,y⟩:=p; change x=1 at back; subst x
    have data : 0≤y ∧ y≤2*s.H ∧ y%2=0 := by dsimp [sideVertex] at wall; omega
    exact False.elim (noRearLaunch s base age big (by dsimp [northPlace] at reach; omega)
      data.1 data.2.1 data.2.2 inside right cap hl br)
  · exact done
theorem northJetMiss (s : Seed) {h t : ℕ} {c : ℤ} {p : Point} (age : 3 ≤ s.r)
    (inside : sideInside (2*s.H) p) : northPlace s p∉vertices (oneJet h t c) := by
  have bounds : (northPlace s p).1≤(s.r:ℤ) ∧ 2*(s.r:ℤ)-3≤(northPlace s p).2 := by
    dsimp [northPlace,Seed.r,Seed.y,sideInside] at inside ⊢; omega
  unfold oneJet
  split
  · intro seen
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp seen
    obtain rfl:=Finset.mem_singleton.mp old
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends
    rcases mk_cases ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2) with eq|eq <;>
      rw [eq] at ends <;> rcases ends with ep|ep <;> rw [ep] at bounds <;> dsimp at bounds <;> omega
  · simp [vertices]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
theorem northHorizontalOfferAt {h r : ℕ} {c x d : ℤ} (base : 5<c) (age : 3≤r)
    (size : r-1≤h) (unit : d=1 ∨ d= -1) (right : 1<x) (prior : 1<x-d)
    (cap : x+2*(r:ℤ)-3<c) (lit : pascal r (x-1)≠0) (neighbor : pascal (r-1) (x-d-1)≠0) :
    mkEdge (x,2*(r:ℤ)-3) (x+d,2*(r:ℤ)-3)∈
      offers (oneSide h c) (2*r) (run (oneSide h c) (2*r-1)) := by
  let n:=r-3
  have ne : n+3=r := by dsimp [n]; omega
  have nn : n+2=r-1 := by dsimp [n]; omega
  have old:=northOddFrom (h:=h) (by omega) base n (by omega) x d unit right prior
    (by omega) (by rwa [ne]) (by rwa [nn])
  have y1 : 3+2*(n:ℤ)=2*(r:ℤ)-3 := by omega
  have y0 : 2+2*(n:ℤ)=2*(r:ℤ)-4 := by omega
  have time : 4+2*n+1=2*r-1 := by omega
  rw [time,y1,y0] at old
  let p : Point := (x,2*(r:ℤ)-3)
  let u : Point := (x-d,2*(r:ℤ)-4)
  have turn : (d,0)∈branchDirs (p.1-u.1,p.2-u.2) := by
    have yy : p.2-u.2=1 := by dsimp [p,u]; omega
    rcases unit with rfl|rfl <;> simp [p,u,yy,branchDirs]
  have raw:=offeredTurn (s:=oneSide h c) (t:=2*r) old turn
  simpa [p] using raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRankFacts
end NorthRankFacts
open NorthRankFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem northEntryClosed (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (base : 5<c) (age : 3 ≤ s.r) (inside : sideInside (2*s.H) q) (adj : Adjacent p q)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2≤c)
    (qc : (northPlace s q).1+(northPlace s q).2≤c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-1) (qs : (northPlace s q).2≤2*(h:ℤ)-1)
    (edge : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    sideInside (2*s.H) p ∨ sideVertex (2*s.H) p := by
  by_cases inner : sideInside (2*s.H) p
  · exact Or.inl inner
  right; by_contra outside
  obtain ⟨xx,yy,seam⟩:=(sideBarrier (by omega) inside inner adj).resolve_left outside
  have diag : isDiag (mkEdge (northPlace s p) (northPlace s q))=true := by
    simp only [northPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) edge diag
  have order {a b : Point} (wall : sideDiagonal (2*s.H) a b) : a.1<b.1 := by
    unfold sideDiagonal at wall; omega
  rcases seam with w|w
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w qr
      (by dsimp [northPlace] at pc qc o ⊢; omega) qs
    apply @ex n; rw [opp_mk,mk_swap]; exact hit
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w pr
      (by dsimp [northPlace] at pc qc o ⊢; omega) ps
    apply @ex n; rw [opp_mk]; exact hit
private theorem NorthRankFacts.directMk {I M : Point→Prop} {p q : Point} :
    Direct I M (mkEdge p q) ↔ M p ∧ M q ∧ (I p ∨ I q) := by
  rcases mk_cases p q with o|o <;> rw [o] <;> dsimp [Direct] <;> tauto
theorem northWatchRange {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (watch : northWatched s c (mkEdge p q)) :
    1<p.1 ∧ 1<q.1 ∧ p.1+p.2≤c ∧ q.1+q.2≤c := by
  rcases watch.2.2 with direct|⟨_,opp⟩
  · obtain ⟨a,b,_⟩:=directMk.mp direct
    dsimp [admittedNorth] at a b
    omega
  · rw [opp_mk] at opp
    obtain ⟨a,b,_⟩:=directMk.mp opp
    dsimp [admittedNorth,Adjacent] at a b near
    omega
private theorem NorthRankFacts.northFixed {s : Seed} {c : ℤ} {a b : Point} (w : sideDiagonal (2*s.H) a b) :
    mkEdge (northPlace s a) (northPlace s b)∈((northFrame s).script (northChild s c)).walls := by
  change _∈(northFrame s).edges (axial s.H).walls
  rw [←northAt,←northAt,←Frame.edge_mk]
  exact Finset.mem_image_of_mem _ (sideWallDiag w)
theorem northWatchInside {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (watch : northWatched s c (mkEdge (northPlace s p) (northPlace s q))) :
    sideInside (2*s.H) p ∨ sideInside (2*s.H) q := by
  rcases watch.2.2 with direct|⟨diag,shadow⟩
  · rcases (directMk.mp direct).2.2 with left|right
    · exact Or.inl (insideAt.mp left).1
    · exact Or.inr (insideAt.mp right).1
  · rw [opp_mk] at shadow
    have ep : ((northPlace s p).1,(northPlace s q).2)=northPlace s (q.1,p.2) := rfl
    have eq : ((northPlace s q).1,(northPlace s p).2)=northPlace s (p.1,q.2) := rfl
    rw [ep,eq] at shadow
    have xx : p.1≠q.1 ∧ p.2≠q.2 := by
      simp [northPlace,diag_mk] at diag; omega
    rcases (directMk.mp shadow).2.2 with a|b
    · have do':=sideOtherCorners (M:=2*s.H) (by omega) (insideAt.mp a).1
        (show Adjacent (p.1,q.2) (q.1,p.2) by dsimp [Adjacent] at near ⊢; omega)
        (by dsimp; omega) (by dsimp; omega)
      change sideInside (2*s.H) p ∨ sideInside (2*s.H) q ∨
        sideDiagonal (2*s.H) p q ∨ sideDiagonal (2*s.H) q p at do'
      rcases do' with yes|yes|w|w
      · exact Or.inl yes
      · exact Or.inr yes
      · exact False.elim (watch.2.1 (northFixed w))
      · exact False.elim (watch.2.1 (mk_swap _ _ ▸ northFixed w))
    · have do':=sideOtherCorners (M:=2*s.H) (by omega) (insideAt.mp b).1
        (show Adjacent (q.1,p.2) (p.1,q.2) by dsimp [Adjacent] at near ⊢; omega)
        (by dsimp; omega) (by dsimp; omega)
      change sideInside (2*s.H) q ∨ sideInside (2*s.H) p ∨
        sideDiagonal (2*s.H) q p ∨ sideDiagonal (2*s.H) p q at do'
      rcases do' with yes|yes|w|w
      · exact Or.inr yes
      · exact Or.inl yes
      · exact False.elim (watch.2.1 (mk_swap _ _ ▸ northFixed w))
      · exact False.elim (watch.2.1 (northFixed w))
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthSourcesFacts
end NorthSourcesFacts
open NorthSourcesFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem northOffWall {s : Seed} {c : ℤ} {e : Edge} {p : Point} (inside : northInterior s c p)
    (tip : touches e p) : e∉((northFrame s).script (northChild s c)).walls := by
  intro wall
  obtain ⟨f,w,eq⟩:=Finset.mem_image.mp wall
  obtain ⟨a,b,repr,ra,rb,_⟩:=sideWallEvidence s w
  rw [←repr,Frame.edge_mk,northAt,northAt] at eq
  rw [←eq] at tip
  rcases mk_cases (northPlace s a) (northPlace s b) with v|v <;> rw [v] at tip <;>
    rcases tip with z|z
  all_goals
    rw [←z] at inside
    have v:=(insideAt.mp inside).1
    dsimp [sideInside,sideVertex] at v ra rb; omega
private theorem NorthSourcesFacts.mkTouches {a b p : Point} (v : touches (mkEdge a b) p) : a=p ∨ b=p := by
  rcases mk_cases a b with t|t <;> rw [t] at v <;> dsimp [touches] at v <;> tauto
theorem frameLocalPoint {s : Seed} {c : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run ((northFrame s).script (northChild s c)) t).live) : northInterior s c p := by
  let g:=northFrame s
  obtain ⟨a,pa⟩ : ∃a,northPlace s a=p := ⟨g.inverse p,g.point_inverse _⟩
  obtain ⟨b,ub⟩ : ∃b,northPlace s b=u := ⟨g.inverse u,g.point_inverse _⟩
  rw [←pa,←ub] at live
  obtain ⟨inn,mask⟩:=northLocalSource s c t live
  rw [←pa]; exact insideAt.mpr ⟨inn,of_decide_eq_true mask⟩
theorem northLocalize {s : Seed} {c : ℤ} {t : ℕ} {e : Edge}
    (raw : e∈offers ((northFrame s).script (northChild s c)) (t+1)
      (run ((northFrame s).script (northChild s c)) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1) ∨
    fromInside (northInterior s c) (run ((northFrame s).script (northChild s c)) t) e := by
  rcases Finset.mem_union.mp raw with br|jet
  · obtain ⟨⟨p,u⟩,hl,hb⟩:=Finset.mem_biUnion.mp br
    exact Or.inr ⟨p,u,frameLocalPoint hl,hl,hb⟩
  · exact Or.inl jet
theorem northLocalWatch {s : Seed} {c : ℤ} {t : ℕ} {e : Edge} {p : Point}
    (inside : northInterior s c p) (new : p∉vertices (run ((northFrame s).script (northChild s c)) t).edges)
    (add : e∈accepted ((northFrame s).script (northChild s c)) (t+1) (run ((northFrame s).script (northChild s c)) t))
    (whereAt : touches e p) : northWatched s c e := by
  let g:=northFrame s
  let sc:=northChild s c
  obtain ⟨a,b,repr,old,m⟩ : ∃a b,mkEdge a b=e ∧
      a∈vertices (run (g.script sc) t).edges ∧ admittedNorth c a := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with raw|jet
    · obtain ⟨⟨a,u⟩,hot,hb⟩:=Finset.mem_biUnion.mp raw
      obtain ⟨dir,_,eq⟩:=Finset.mem_image.mp hb
      refine ⟨_,_,eq,liveOld (s:=g.script sc) ?_ hot,(frameLocalPoint hot).2⟩
      simp [g,sc,Frame.script,Frame.records,northChild,withCuts]
    · obtain ⟨f,pre,eq⟩:=Finset.mem_image.mp jet
      obtain ⟨⟨a,b⟩,both,fe⟩:=Finset.mem_image.mp pre
      obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
      have rim : sideVertex (2*s.H) a := by
        change (a,b)∈axialJets s.H (t+1) at jet
        unfold axialJets at jet
        split at jet
        · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
          rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideVertex] <;> omega
        · simp at jet
      change mkEdge a b=f at fe
      rw [←fe,Frame.edge_mk] at eq
      refine ⟨_,_,eq,?_,?_⟩
      swap
      · change northMask s c a=true at mask
        exact (of_decide_eq_true mask : 1<(northPlace s a).1 ∧ (northPlace s a).1+(northPlace s a).2<c)
      have wall := (g.vertex (axial s.H).walls a).mpr (sideStaticSite (by dsimp [Seed.H]; positivity) rim)
      obtain ⟨ed,atW,site⟩:=Finset.mem_biUnion.mp wall
      exact Finset.mem_biUnion.mpr ⟨ed,wallsRemain (g.script sc) t atW,site⟩
  rw [←repr] at whereAt
  have atP : b=p := by
    rcases mkTouches whereAt with hit|hit
    · exact False.elim (new (hit ▸ old))
    · exact hit
  have source : admittedNorth c a := m
  have dest : admittedNorth c b := atP ▸ inside.2
  rw [←repr]
  apply watchArrival inside whereAt (canon_mk _ _) (northOffWall inside whereAt)
  rcases mk_cases a b with v|v <;> rw [v]
  · exact ⟨source,dest⟩
  · exact ⟨dest,source⟩
theorem northParentWatch {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (base : 5<c) (size : 2≤h) (stop : t≤2*h)
    (inside : northInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : northWatched s c e := by
  have make (a b : Point) (repr : mkEdge a b=e) (src : admittedNorth c a) (target : b=p) :
      northWatched s c e := by
    apply watchArrival inside whereAt (repr ▸ canon_mk _ _) (northOffWall inside whereAt)
    have dst : admittedNorth c b := target ▸ inside.2
    rw [←repr];rcases mk_cases a b with v|v <;> rw [v]
    · exact ⟨src,dst⟩
    · exact ⟨dst,src⟩
  have touch (a b : Point) (repr : mkEdge a b=e) (old : a∈vertices (run (oneSide h c) t).edges) : b=p := by
    rcases mkTouches (repr.symm ▸ whereAt) with rfl|hit
    · exact False.elim (new old)
    · exact hit
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    change mkEdge a (a+b)=e at repr
    have target:=touch a (a+b) repr (liveOld rfl live)
    have next : 1<a.1+b.1 := by have x:=inside.2.1; rw [←target] at x; exact x
    have span : t<2*2^(t+1) := by have u:=Nat.lt_two_pow_self (n:=t+1); omega
    have status:=twoGasketCensusLoose h (t+1) c size base t span stop a u live
    apply make a (a+b) repr ⟨?_,liveInsideCap live⟩ target
    rcases status with ⟨i,_,pos,fromR⟩|west
    · obtain ⟨bx,by'⟩:=b
      rw [pos] at dir next
      have d:=List.mem_toFinset.mp dir
      change (bx,by')∈branchDirs (1-u.1,2*(i:ℤ)+1-u.2) at d
      rw [show 1-u.1= -1 by omega] at d
      by_cases yy : 2*(i:ℤ)+1-u.2=0 <;> simp [branchDirs,yy] at d <;> dsimp at next <;> omega
    · exact west.1
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      have old : ((↑(t+1:ℕ):ℤ)-1,(↑(t+1:ℕ):ℤ)/2-1)∈vertices (run (oneSide h c) t).edges := Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
      apply make _ _ eq ⟨by dsimp; omega,test.2.2.2⟩ (touch _ _ eq old)
    · simp at jet
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
theorem axialWallShape {h : ℕ} {e : Edge}
    (wall : e∈(axial h).walls) (dg : isDiag e=true) :
    ∃ a b, mkEdge a b=e ∧ sideDiagonal (2*h) a b := by
  rcases Finset.mem_union.mp wall with back|roof
  · obtain ⟨i,lo,side⟩:=Finset.mem_biUnion.mp back
    have bound:=Finset.mem_range.mp lo
    rcases Finset.mem_insert.mp side with f|f
    · refine ⟨_,_,f.symm,Or.inl ?_⟩;dsimp;omega
    · replace f:=Finset.mem_singleton.mp f
      refine ⟨_,_,f.symm,Or.inl ?_⟩;dsimp;omega
  · obtain ⟨i,lo,side⟩:=Finset.mem_biUnion.mp roof
    have bound:=Finset.mem_range.mp lo
    have on (upper : Bool) (id : e=mkEdge (sideLip h upper i) (sideLip h upper (i+1))) :
        ∃ a b, mkEdge a b=e ∧ sideDiagonal (2*h) a b := by
      refine ⟨_,_,id.symm,Or.inr ?_⟩
      rw [id,diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg
      cases upper <;> dsimp [sideLip] at dg ⊢ <;> omega
    rcases Finset.mem_insert.mp side with first|last
    · exact on false first
    · exact on true (Finset.mem_singleton.mp last)
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem northNoWallCross (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (limit : t≤2*h)
    (watch : northWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((northFrame s).script (northChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by
    rw [←(northFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=Oblique.axialWallShape hf dg
  rw [←loc,Frame.edge_mk,northAt,northAt] at img
  let P:=northPlace s a
  let Q:=northPlace s b
  have oriented : P.2<Q.2 := by dsimp [P,Q,northPlace]; unfold sideDiagonal at se; omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=northWatchRange near (show northWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have h1:=(currentEdges (allTips h c t) add).1.2.1
  have h2:=(currentEdges (allTips h c t) add).2.1.2.1
  have whereAt : 1<P.1 ∧ P.1+P.2<c ∧ Q.2≤2*(h:ℤ)-1 := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented ⊢; dsimp at oriented ⊢; omega
  obtain ⟨n,_,wall⟩:=northDiagonalBorn s base age se whereAt.1 whereAt.2.1 whereAt.2.2
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEnterFacts
end NorthEnterFacts
open NorthEnterFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
private theorem NorthEnterFacts.toPlacedJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈axialJets s.H t) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt t := by
  have image0 : mkEdge p q∈(northChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true ⟨right,cap⟩⟩,rfl⟩
  change _∈((northChild s c).jetsAt t).image (northFrame s).edge
  simpa only [Frame.edge_mk,northAt] using Finset.mem_image_of_mem (northFrame s).edge image0
private theorem NorthEnterFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : t≤2*h)
    (w : northWatched s c (mkEdge (northPlace s p) (northPlace s q)))
    (hit : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (live : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (turn : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) (mkEdge (northPlace s p) (northPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have close : Adjacent (northPlace s p) (northPlace s q) := by
    change heading (t+1) ((northPlace s q).1-(northPlace s p).1) ((northPlace s q).2-(northPlace s p).2) at hd
    unfold heading at hd; unfold Adjacent; split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [Adjacent,northPlace] at close ⊢; omega
  obtain ⟨right,rightQ,pc,qc⟩:=northWatchRange close w
  have cap:=liveInsideCap live
  have ps:=(allTips _ _ _ _ _ live).1.2.1
  by_cases inn : sideInside (2*s.H) p
  · right
    refine ⟨northPlace s p,u,insideAt.mpr ⟨inn,right,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (northPlace s p+(northPlace s q-northPlace s p))=_
      congr 1; abel⟩
  · have inner := (northWatchInside lnear w).resolve_left inn
    have qw : (northPlace s q).2≤2*(h:ℤ)-1 := by dsimp [Adjacent] at close; omega
    have rim:=(northEntryClosed s base age inner lnear right rightQ pc qc (by omega) qw hit).resolve_left inn
    exact Or.inl (toPlacedJet (northOnlyScripted s base age big rim inner right cap (by omega) live turn) right cap)
theorem northEnter (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : t≤2*h)
    (w : northWatched s c e)
    (hit : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=northFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    change mkEdge a (a+d)=e at eq
    let p:=g.inverse a
    let q:=g.inverse (a+d)
    have pa : northPlace s p=a := g.point_inverse _
    have qb : northPlace s q=a+d := g.point_inverse _
    change mkEdge a (a+d)=e at eq
    have er : mkEdge (northPlace s p) (northPlace s q)=e := by rwa [pa,qb]
    rw [←er] at w hit ⊢
    apply turnEntry s base age big stop w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (t+1) c at jet
    let p:=g.inverse e.1
    let q:=g.inverse e.2
    have pa : northPlace s p=e.1 := g.point_inverse _
    have qb : northPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (northPlace s p) (northPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c t) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,northPlace] at hd ⊢; split at hd <;> omega
    have ins:=northWatchInside near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases ins with ip|iq
    · exact False.elim (northJetMiss s age ip both.1)
    · exact False.elim (northJetMiss s age iq both.2)
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEmitFacts
end NorthEmitFacts
open NorthEmitFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem NorthEmitFacts.centerZero (n : ℕ) : pascal (n+1) 0=0 := by
  have sym (r : ℕ) (z : ℤ) : pascal r (-z)=pascal r z := by
    induction r generalizing z with
    | zero => simp [pascal]
    | succ r ih =>
      change pascal r (-z-1)+pascal r (-z+1)=pascal r (z-1)+pascal r (z+1)
      rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
  change pascal n (-1)+pascal n 1=0
  rw [sym,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
theorem northRoomJetSharp (s : Primary.Seed) {h a : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (first : 1≤a) (range : a<s.H) (age : 3 ≤ s.r+a) (size : s.r+a-1≤h)
    (right : 1<(northPlace s (sideLip s.H upper (2*a))).1)
    (cap : (northPlace s (sideLip s.H upper (2*a))).1+
      (northPlace s (sideLip s.H upper (2*a))).2<c) :
    let p:=northPlace s (sideLip s.H upper (2*a))
    let dx : ℤ := if upper then -1 else 1
    mkEdge p (p+(dx,0))∈offers (oneSide h c) (2*(s.r+a)) (run (oneSide h c) (2*(s.r+a)-1)) := by
  dsimp only
  let r:=s.r+a
  let p:=northPlace s (sideLip s.H upper (2*a))
  let dx : ℤ := if upper then -1 else 1
  have dxunit : dx=1 ∨ dx= -1 := by cases upper <;> simp [dx]
  have py : p.2=2*(r:ℤ)-3 := by dsimp [r,p,northPlace,sideLip]; omega
  have lit:=Primary.lipRows s a range
  have earlier:=Primary.lipRows s (a-1) (by omega)
  have row : s.r+(a-1)=r-1 := by dsimp [r]; omega
  rw [row] at earlier
  have now : pascal r (p.1-1)≠0 := by
    cases upper
    · convert lit.1 using 2 <;> dsimp [r,p,northPlace,sideLip] <;> omega
    · convert lit.2 using 2 <;> dsimp [r,p,northPlace,sideLip] <;> omega
  have prior : pascal (r-1) (p.1-dx-1)≠0 := by
    cases upper
    · convert earlier.1 using 2 <;> dsimp [dx,p,northPlace,sideLip] <;> omega
    · convert earlier.2 using 2 <;> dsimp [dx,p,northPlace,sideLip] <;> omega
  have peq : (p.1,2*(r:ℤ)-3)=p := Prod.ext rfl py.symm
  have cut : p.1+2*(r:ℤ)-3<c := by change p.1+p.2<c at cap; omega
  have hright : 1<p.1 := right
  have notcenter : p.1-dx-1≠0 := by
    intro eq; rw [eq] at prior
    have z:=centerZero (r-2)
    rw [show r-2+1=r-1 by omega] at z
    exact prior z
  have raw:=northHorizontalOfferAt (h:=h) base age size dxunit (by omega : 1<p.1)
    (by omega) cut now prior
  have dest : (p.1+dx,2*(r:ℤ)-3)=p+(dx,0) := by apply Prod.ext <;> dsimp <;> omega
  rwa [peq,dest] at raw
theorem northEmit (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (stop : 2*s.r-2+t≤2*h)
    (input : e∈((northFrame s).script (northChild s c)).jetsAt (t+1)) :
    e∈offers (oneSide h c) (2*s.r-2+t+1) (run (oneSide h c) (2*s.r-2+t)) := by
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,hj,rfl⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,withinRegion⟩:=Finset.mem_filter.mp hj
  change northMask s c p=true at withinRegion
  have allowed:=of_decide_eq_true withinRegion
  change 1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c at allowed
  change (p,q)∈axialJets s.H (t+1) at jet
  rw [Frame.edge_mk,northAt,northAt]
  unfold axialJets at jet; split at jet
  · rename_i gate
    let a:=(t+1)/2-1
    have n : 2*a+2=t+1 := by dsimp [a]; omega
    have tc : 2*s.r-2+t+1=2*(s.r+a) := by omega
    have prev : 2*s.r-2+t=2*(s.r+a)-1 := by omega
    rw [tc,prev]
    have use (upper : Bool) (eq : p=sideLip s.H upper (2*a))
        (endpt : northPlace s q=northPlace s p+((if upper then -1 else 1 : ℤ),0)) :
        mkEdge (northPlace s p) (northPlace s q)∈offers (oneSide h c) (2*(s.r+a)) (run (oneSide h c) (2*(s.r+a)-1)) := by
      rw [endpt,eq]
      apply northRoomJetSharp s upper base (by omega) (by omega) (by omega) (by omega)
      · rw [←eq]; exact allowed.1
      · rw [←eq]; exact allowed.2
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply use false <;> apply Prod.ext <;> dsimp [sideLip,northPlace] <;> omega
    · apply use true <;> apply Prod.ext <;> dsimp [sideLip,northPlace] <;> omega
  · simp at jet
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem northCopiedFits (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (stop : 2*s.r-2+t≤2*h) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2+t)) (run ((northFrame s).script (northChild s c)) t) := by
  apply runFitsUntil _ _ (2*s.r-2) t (northInitial s h c age) _ t (by omega)
  intro q before
  have bound : 2*s.r-2+q≤2*h := by omega
  constructor
  · intro p inside
    change insideCap c p=northMask s c ((northFrame s).inverse p)
    have pt : northPlace s ((northFrame s).inverse p)=p := (northFrame s).point_inverse p
    simp [insideCap,northMask,pt,inside.2.1]
  · intro e _; rfl
  · exact fun watch dg=>watchShadow watch dg
  · exact wallsRemain _ _
  · intro e w a dg; exact northNoWallCross s base age bound w a dg
  · intro e _ free; rwa [accepted_eq_free]
  · intro e _ jet; exact northEmit s base age bound jet
  · intro e w hit
    have d:=northEnter s base age big bound w hit
    rwa [show 2*s.r-2+q+1-(2*s.r-2)=q+1 by omega] at d
  · exact fun _ raw=>northLocalize raw
  · exact fun i empty a inc=>northParentWatch base size bound i empty a inc
  · exact fun i empty a inc=>northLocalWatch i empty a inc
theorem northCopiedTip (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (stop : 2*s.r-2+t≤2*h) (p u : Point)
    (inside : sideInside (2*s.H) p) (mask : northMask s c p=true) :
    ((northPlace s p,northPlace s u)∈(run (oneSide h c) (2*s.r-2+t)).live) ↔
    (p,u)∈(run (northChild s c) t).live :=
  ((northCopiedFits s base size age big t stop).tips
    (insideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (northPlacedTips s c t p u)
theorem northCopiedWitness (s : Seed) {h T : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : T≤2*h) {p U : Point}
    (inside : sideInside (2*s.H) p) (right : 1<(northPlace s p).1)
    (live : (northPlace s p,U)∈(run (oneSide h c) T).live) :
    2*s.r-2<T ∧ ∃u,northPlace s u=U ∧ (p,u)∈(run (northChild s c) (T-(2*s.r-2))).live := by
  have cut:=liveInsideCap live
  have w:=(allTips h c T _ _ live).1.2.1
  have low:=(northInteriorBounds (insideAt.mpr ⟨inside,right,cut⟩)).2
  have past : 2*s.r-2<T := by omega
  let u:=(northFrame s).inverse U
  have place : northPlace s u=U := (northFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (northCopiedTip s base size age big _ (by omega) p u inside (decide_eq_true ⟨right,cut⟩)).mp
  rwa [place,show 2*s.r-2+(T-(2*s.r-2))=T by omega]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
def obTangent (H : ℤ) (a b : Point) : Prop :=
  b.1=a.1+1 ∧ b.2=a.2-1 ∧
    ((0≤a.1 ∧ 0<a.2 ∧ a.1+a.2=H) ∨
    ((a.1=2*H-2 ∨ a.1=2*H-1) ∧ a.2=a.1+1))
theorem obOtherCorners {H : ℤ} {p q : Point} (size : 2≤H) (inside : obInside H q)
    (adj : Adjacent p q) (xx : p.1≠q.1) (yy : p.2≠q.2) :
    let a : Point := (p.1,q.2)
    let b : Point := (q.1,p.2)
    obInside H a ∨ obInside H b ∨ obDiagonal H a b ∨ obDiagonal H b a ∨
      obTangent H a b ∨ obTangent H b a := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  dsimp only
  by_cases first : obInside H (x,Y)
  · exact Or.inl first
  right
  by_cases second : obInside H (X,y)
  · exact Or.inl second
  right
  dsimp [obInside,Adjacent] at inside first second adj
  change x≠X at xx; change y≠Y at yy
  rcases lt_or_gt_of_ne xx with dx|dx <;> rcases lt_or_gt_of_ne yy with dy|dy
  · right; right; left; dsimp [obTangent]; omega
  · left; dsimp [obDiagonal,roofDiagonal,Prod.swap]; omega
  · right; left; dsimp [obDiagonal,roofDiagonal,Prod.swap]; omega
  · right; right; right; dsimp [obTangent]; omega
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantRankFacts
end SlantRankFacts
open SlantRankFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
def slantInterior (s : Seed) (c : ℤ) (p : Point) : Prop :=
  obInside s.H ((slantFrame s).inverse p) ∧ p.1+p.2<c
def slantWatched (s : Seed) (c : ℤ) : Edge→Prop :=
  Watch (slantInterior s c) (fun p=>p.1+p.2<c) ((slantFrame s).script (slantChild s c)).walls
theorem slantInsideAt {s : Seed} {c : ℤ} {p : Point} :
    slantInterior s c (slantPlace s p) ↔ obInside s.H p ∧ (slantPlace s p).1+(slantPlace s p).2<c := by
  unfold slantInterior; rw [←slantAt,Frame.inverse_point,slantAt]
private theorem SlantRankFacts.directMk {I M : Point→Prop} {p q : Point} :
    Direct I M (mkEdge p q) ↔ M p ∧ M q ∧ (I p ∨ I q) := by
  rcases mk_cases p q with o|o <;> rw [o] <;> dsimp [Direct] <;> tauto
theorem slantWatchRange {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (w : slantWatched s c (mkEdge p q)) :
    p.1+p.2≤c ∧ q.1+q.2≤c := by
  rcases w.2.2 with z|⟨_,z⟩
  · obtain ⟨a,b,_⟩:=directMk.mp z; omega
  · rw [opp_mk] at z
    obtain ⟨a,b,_⟩:=directMk.mp z; dsimp [Adjacent] at near a b; omega
theorem slantSeenShape {s : Seed} {c : ℤ} {p q : Point} (big : 2 ≤ s.H) (near : Adjacent p q)
    (w : slantWatched s c (mkEdge (slantPlace s p) (slantPlace s q))) :
    obInside s.H p ∨ obInside s.H q ∨ obTangent s.H p q ∨ obTangent s.H q p := by
  rcases w.2.2 with m|⟨dg,z⟩
  · rcases (directMk.mp m).2.2 with a|b
    · exact Or.inl (slantInsideAt.mp a).1
    · exact Or.inr (Or.inl (slantInsideAt.mp b).1)
  · rw [opp_mk] at z
    have a : ((slantPlace s p).1,(slantPlace s q).2)=slantPlace s (p.1,q.2) := rfl
    have b : ((slantPlace s q).1,(slantPlace s p).2)=slantPlace s (q.1,p.2) := rfl
    rw [a,b] at z
    have diff : p.1≠q.1 ∧ p.2≠q.2 := by simp [diag_mk,slantPlace] at dg;omega
    have wall {a b : Point} (d : obDiagonal s.H a b) :
        mkEdge (slantPlace s a) (slantPlace s b)∈((slantFrame s).script (slantChild s c)).walls := by
      change _∈(slantFrame s).edges (oblique s.H).walls
      rw [←slantAt,←slantAt,←Frame.edge_mk]
      exact Finset.mem_image_of_mem _ (obWallDiag d)
    have exclude : ¬obDiagonal s.H p q ∧ ¬obDiagonal s.H q p :=
      ⟨fun x=>w.2.1 (wall x),fun x=>w.2.1 (mk_swap _ _ ▸ wall x)⟩
    rcases (directMk.mp z).2.2 with yes|yes
    · have data:=obOtherCorners (show (2:ℤ)≤(s.H:ℤ) by omega) (slantInsideAt.mp yes).1
        (show Adjacent (q.1,p.2) (p.1,q.2) by dsimp [Adjacent] at near ⊢;omega)
        (by dsimp; omega) (by dsimp; omega)
      change obInside s.H q ∨ obInside s.H p ∨ obDiagonal s.H q p ∨ obDiagonal s.H p q ∨
        obTangent s.H q p ∨ obTangent s.H p q at data
      tauto
    · have data:=obOtherCorners (show (2:ℤ)≤(s.H:ℤ) by omega) (slantInsideAt.mp yes).1
        (show Adjacent (p.1,q.2) (q.1,p.2) by dsimp [Adjacent] at near ⊢;omega)
        (by dsimp; omega) (by dsimp; omega)
      change obInside s.H p ∨ obInside s.H q ∨ obDiagonal s.H p q ∨ obDiagonal s.H q p ∨
        obTangent s.H p q ∨ obTangent s.H q p at data
      tauto
theorem slantEntryClosed (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (range : c≤3*(h:ℤ)) (inside : obInside s.H q) (adj : Adjacent p q)
    (pc : (slantPlace s p).1+(slantPlace s p).2≤c) (qc : (slantPlace s q).1+(slantPlace s q).2≤c)
    (a : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    obInside s.H p ∨ obVertex s.H p := by
  by_cases yes : obInside s.H p
  · exact Or.inl yes
  right
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  rcases obBarrier (by omega) inside yes adj with rim|⟨xx,yy,w⟩
  · exact rim
  have dg : isDiag (mkEdge (slantPlace s p) (slantPlace s q))=true := by simp [diag_mk,slantPlace,xx,yy]
  have ord {a b : Point} (u : obDiagonal s.H a b) : a.1<b.1 ∧ a.2<b.2 := by
    rcases u with l|l <;> dsimp [roofDiagonal,Prod.swap] at l <;> omega
  rcases w with l|l
  · have o:=ord l
    obtain ⟨k,atW⟩:=slantDiagonalBorn s l range (by dsimp [slantPlace] at pc qc o ⊢;omega)
    apply False.elim;apply Oblique.noFuture (k:=k) a dg
    rw [opp_mk];exact atW
  · have o:=ord l
    obtain ⟨k,atW⟩:=slantDiagonalBorn s l range (by dsimp [slantPlace] at pc qc o ⊢;omega)
    apply False.elim;apply Oblique.noFuture (k:=k) a dg
    rw [opp_mk,mk_swap];exact atW
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantInitialFacts
end SlantInitialFacts
open SlantInitialFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem slantInitiallyVacant (s : Seed) {h : ℕ} {c : ℤ} {p : Point} (inside : obInside s.H p) :
    slantPlace s p∉vertices (run (oneSide h c) (2*(s.r+1))).edges := by
  apply slantVacant <;> dsimp [obInside,slantPlace,level,Seed.r] at inside ⊢ <;> omega
theorem slantOffWall {s : Seed} {c : ℤ} {e : Edge} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) (tip : touches e p) :
    e∉((slantFrame s).script (slantChild s c)).walls := by
  intro wall
  obtain ⟨f,w,eq⟩:=Finset.mem_image.mp wall
  obtain ⟨a,b,repr,ra,rb,_⟩:=obWallEvidence s big w
  rw [←repr,Frame.edge_mk,slantAt,slantAt] at eq
  rw [←eq] at tip
  rcases mk_cases (slantPlace s a) (slantPlace s b) with v|v <;> rw [v] at tip <;>
    rcases tip with z|z
  all_goals
    rw [←z] at inside
    have v:=(slantInsideAt.mp inside).1
    dsimp [obInside,obVertex,obRim,Prod.swap] at v ra rb; omega
private theorem SlantInitialFacts.localEmpty {s : Seed} {c : ℤ} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) : p∉vertices ((slantFrame s).script (slantChild s c)).walls := by
  intro on
  obtain ⟨e,wall,ends⟩:=Finset.mem_biUnion.mp on
  simp only [Finset.mem_insert,Finset.mem_singleton] at ends
  exact slantOffWall big inside (ends.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)) wall
private theorem SlantInitialFacts.initialTangent (s : Seed) {h : ℕ} {c : ℤ} {p q : Point}
    (big : 2 ≤ s.H) (tg : obTangent s.H p q) :
    mkEdge (slantPlace s p) (slantPlace s q)∉(run (oneSide h c) (2*(s.r+1))).edges := by
  intro old
  have eq : 2*(s.r+1)=2*s.r+1+1 := by omega
  rw [eq] at old
  have alternatives:=lastEdgeBehind old
  dsimp [obTangent,slantPlace,level,onLip,Seed.r] at tg alternatives;omega
theorem slantInitial (s : Seed) (h : ℕ) (c : ℤ) (big : 2 ≤ s.H) :
    Fits (slantInterior s c) (slantWatched s c) (run (oneSide h c) (2*(s.r+1)))
      (initial ((slantFrame s).script (slantChild s c))) := by
  let g:=slantFrame s
  have clear {p : Point} (i : slantInterior s c p) :
      p∉vertices (run (oneSide h c) (2*(s.r+1))).edges := by
    let a:=g.inverse p
    have pa : slantPlace s a=p := g.point_inverse _
    rw [←pa] at i ⊢; exact slantInitiallyVacant s (slantInsideAt.mp i).1
  constructor
  · intro e w
    change _ ↔ e∈((slantFrame s).script (slantChild s c)).walls
    refine iff_of_false ?_ w.2.1
    intro old
    let p:=g.inverse e.1;let q:=g.inverse e.2
    have pa : slantPlace s p=e.1 := g.point_inverse _
    have qb : slantPlace s q=e.2 := g.point_inverse _
    have repr : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb,w.1]
    have n:=historyUnit old
    rw [←pa,←qb] at n
    have near : Adjacent p q := by dsimp [slantPlace,Adjacent] at n ⊢; omega
    rw [←repr] at old w
    rcases slantSeenShape big near w with ip|iq|tg|tg
    · exact slantInitiallyVacant s ip (bothVertices old).1
    · exact slantInitiallyVacant s iq (bothVertices old).2
    · exact initialTangent s big tg old
    · exact initialTangent s big tg (mk_swap _ _ ▸ old)
  · intro p i;exact iff_of_false (clear i) (localEmpty big i)
  · intro p u i
    refine iff_of_false (fun x=>clear i (liveOld (s:=oneSide h c) rfl x)) ?_
    simp [initial,Frame.script,Frame.records,slantChild,withCuts]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
theorem nozzleOld {H t : ℕ} {p q : Point} (jet : (p,q)∈obJets H (t+1)) :
    p∈vertices (obRoofs H) := by
  by_cases clock : 3≤t+1 ∧ t+1≤2*H ∧ (t+1)%2=1
  · rw [obJets,if_pos clock,Nat.add_sub_cancel] at jet
    let a:=obLip H t
    let b:=obLip H (t+1)
    have first : mkEdge a b∈obRoofs H := Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by omega),by simp [a,b]⟩
    have other : mkEdge a.swap b.swap∈obRoofs H := Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by omega),by simp [a,b]⟩
    have endpt {v w : Point} (edge : mkEdge v w∈obRoofs H) : v∈vertices (obRoofs H) := by
      apply Finset.mem_biUnion.mpr;refine ⟨_,edge,?_⟩
      rcases mk_cases v w with h|h <;> rw [h] <;> simp
    rcases Finset.mem_insert.mp jet with j|j
    · have h : p=a := congrArg Prod.fst j
      rw [h];exact endpt first
    · have h : p=a.swap := congrArg Prod.fst (Finset.mem_singleton.mp j)
      rw [h];exact endpt other
  · rw [obJets,if_neg clock] at jet;exact (Finset.notMem_empty _ jet).elim
theorem actualOrigin {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {e}
    (add : e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t)) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices (run (limited H rear A) t).edges ∧ A (p.1+p.2)=true ∧
      ((p,q)∈obJets H (t+1) ∨ ∃ u, (p,u)∈(run (limited H rear A) t).live ∧
        (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  have inv:=runInvariant fam t
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with local'|noz
  · obtain ⟨⟨p,u⟩,mem,hit⟩:=Finset.mem_biUnion.mp local'
    obtain ⟨b,bran,eq⟩:=Finset.mem_image.mp hit
    let q:Point:=(p.1+b.1,p.2+b.2)
    have can : A (p.1+p.2)=true := by
      cases t with
      | zero => simp [run,initial,fam.blank] at mem
      | succ _ => exact (memArrivals.mp mem).2.1
    refine ⟨p,q,eq,(inv.active _ _ mem).reached,can,Or.inr ⟨u,mem,?_⟩⟩
    simpa [q] using List.mem_toFinset.mp bran
  · obtain ⟨⟨p,q⟩,filtered,eq⟩:=Finset.mem_image.mp noz
    obtain ⟨jet,ok⟩:=Finset.mem_filter.mp filtered
    obtain ⟨e,wall,site⟩:=Finset.mem_biUnion.mp (nozzleOld jet)
    exact ⟨p,q,eq,Finset.mem_biUnion.mpr ⟨e,inv.walls (Finset.mem_union_right rear wall),site⟩,ok,Or.inl jet⟩
theorem sourceOfFresh {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {p u}
    (live : (p,u)∈(run (limited H rear A) (t+1)).live) :
    A (u.1+u.2)=true ∧
      ((u,p)∈obJets H (t+1) ∨ ∃ v, (u,v)∈(run (limited H rear A) t).live ∧
        (p.1-u.1,p.2-u.2)∈branchDirs (u.1-v.1,u.2-v.2)) := by
  obtain ⟨new,_,_,neigh⟩:=memArrivals.mp live
  obtain ⟨e,add,ends⟩:=(neighbor_iff _ _ _).mp neigh
  obtain ⟨a,b,mk,old,withinRegion,source⟩:=actualOrigin rear A add
  have id : a=u ∧ b=p ∨ a=p ∧ b=u := by
    rcases mk_cases a b with eq|eq <;> rw [eq] at mk <;> subst e <;> dsimp at ends <;> tauto
  rcases id with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨withinRegion,source⟩
  · exact (new old).elim
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
theorem capturedCage {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (I : Point→Prop)
    (jetEnd : ∀ {t u p}, (u,p)∈obJets H t → I p ∨ p∈vertices (rear∪obRoofs H))
    (fence : ∀ {u p}, I u → ¬I p → Adjacent p u → p∈vertices (rear∪obRoofs H) ∨
        (isDiag (mkEdge p u)=true ∧ oppDiag (mkEdge p u)∈rear∪obRoofs H))
    (t : ℕ) : ∀ p u, (p,u)∈(run (limited H rear A) t).live → I p := by
  let fam:=limitedFamily H rear A
  induction t with
  | zero=>simp [run,initial,limited,withCuts]
  | succ t ih=>
    intro p u l
    by_contra outside
    have prev:=runInvariant fam t
    obtain ⟨fresh,_,_,nb⟩:=memArrivals.mp l
    have unmarked (s : p∈vertices (rear∪obRoofs H)) : False := by
      obtain ⟨e,w,h⟩:=Finset.mem_biUnion.mp s
      exact fresh (Finset.mem_biUnion.mpr ⟨e,prev.walls w,h⟩)
    rcases (sourceOfFresh rear A l).2 with j|⟨v,lit,_⟩
    · exact unmarked ((jetEnd j).resolve_left outside)
    · obtain rim|⟨dg,shadow⟩:=fence (ih _ _ lit) outside (((runInvariant fam (t+1)).active _ _ l).timed.1)
      · exact unmarked rim
      · have canonical : ∀ e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t), mkEdge e.1 e.2=e := by
          intro e ad;obtain ⟨a,b,rfl,_⟩:=acceptedSource fam prev ad;exact canon_mk a b
        have ad:=(neighbor_mk canonical _ _).mp nb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ad).1).2.2.2 ⟨dg,prev.walls shadow⟩
theorem nativeEnclosure {H : ℕ} (hp : 0<H) (A : ℤ→Bool) (t : ℕ) :
    ∀ p u, (p,u)∈(run (limited H (obRear H) A) t).live → obInside H p := by
  apply capturedCage
  · intro n u p j
    unfold obJets at j
    split at j
    next cond =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at j
      have dest : obInside H p ∨ obVertex H p := by
        rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obInside,obVertex,obRim,Prod.swap] <;> omega
      exact dest.imp_right (obStaticSite hp)
    next => simp at j
  · intro u p inn out adj
    rcases obBarrier (by omega) inn out adj with side|⟨xx,yy,cross⟩
    · exact Or.inl (obStaticSite hp side)
    · right;constructor
      · simp [diag_mk,xx,yy]
      · rw [opp_mk];rcases cross with l|r
        · exact obWallDiag l
        · rw [mk_swap];exact obWallDiag r
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantSourcesFacts
end SlantSourcesFacts
open SlantSourcesFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
def slantCut (s : Seed) (c : ℤ) : ℤ := c-(3*(s.U:ℤ)+3*(s.V:ℤ)+2*(s.H:ℤ)+2)
theorem slantChildLimited (s : Seed) (c : ℤ) :
    slantChild s c = Oblique.limited s.H (obRear s.H) (fun n=>decide (n<slantCut s c)) := by
  unfold slantChild Oblique.limited
  congr 1
  funext p
  change decide ((slantPlace s p).1+(slantPlace s p).2<c)=decide (p.1+p.2<slantCut s c)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];dsimp [slantPlace,slantCut];omega
theorem slantLocalPoint {s : Seed} {c : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run ((slantFrame s).script (slantChild s c)) t).live) : slantInterior s c p := by
  let g:=slantFrame s
  obtain ⟨a,pa⟩ : ∃a,slantPlace s a=p := ⟨g.inverse p,g.point_inverse _⟩
  obtain ⟨b,ub⟩ : ∃b,slantPlace s b=u := ⟨g.inverse u,g.point_inverse _⟩
  rw [←pa,←ub] at live
  have record:=(slantPlacedTips s c t a b).mp live
  have geom:=record
  rw [slantChildLimited] at geom
  have inn:=Oblique.nativeEnclosure (by dsimp [Seed.H];positivity) _ _ _ _ geom
  rw [←pa]
  apply slantInsideAt.mpr;refine ⟨inn,?_⟩
  cases t with
  | zero => simp [run,initial,slantChild,withCuts] at record
  | succ t => exact of_decide_eq_true (memArrivals.mp record).2.1
theorem slantLocalize {s : Seed} {c : ℤ} {t : ℕ} {e : Edge}
    (raw : e∈offers ((slantFrame s).script (slantChild s c)) (t+1)
      (run ((slantFrame s).script (slantChild s c)) t)) :
    e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run ((slantFrame s).script (slantChild s c)) t) e := by
  rcases Finset.mem_union.mp raw with br|jet
  · obtain ⟨⟨p,u⟩,hl,hb⟩:=Finset.mem_biUnion.mp br
    exact Or.inr ⟨p,u,slantLocalPoint hl,hl,hb⟩
  · exact Or.inl jet
private theorem SlantSourcesFacts.originWatch {s : Seed} {c : ℤ} {e : Edge} {p : Point} {W : Finset Edge}
    (big : 2 ≤ s.H) (inside : slantInterior s c p) (empty : p∉vertices W) (whereAt : touches e p)
    {a b : Point} (eq : mkEdge a b=e) (old : a∈vertices W) (src : a.1+a.2<c) : slantWatched s c e := by
  have dw:=whereAt
  rw [←eq] at dw
  have endpt : b=p := by
    rcases mk_cases a b with ea|ea <;> rw [ea] at dw <;>
      rcases dw with j|j <;> first | exact j | exact False.elim (empty (j ▸ old))
  have dst : b.1+b.2<c := endpt ▸ inside.2
  apply watchArrival inside whereAt (eq ▸ canon_mk _ _) (slantOffWall big inside whereAt)
  rw [←eq];rcases mk_cases a b with ea|ea <;> rw [ea]
  · exact ⟨src,dst⟩
  · exact ⟨dst,src⟩
theorem slantLocalWatch {s : Seed} {c : ℤ} {t : ℕ} {e : Edge} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) (new : p∉vertices (run ((slantFrame s).script (slantChild s c)) t).edges)
    (add : e∈accepted ((slantFrame s).script (slantChild s c)) (t+1) (run ((slantFrame s).script (slantChild s c)) t))
    (whereAt : touches e p) : slantWatched s c e := by
  let g:=slantFrame s; let sc:=slantChild s c
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with raw|jet
  · obtain ⟨⟨a,u⟩,hot,hb⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨dir,_,eq⟩:=Finset.mem_image.mp hb
    apply originWatch big inside new whereAt eq (liveOld (s:=g.script sc) ?_ hot) (slantLocalPoint hot).2
    simp [g,sc,Frame.script,Frame.records,slantChild,withCuts]
  · obtain ⟨f,pre,eq⟩:=Finset.mem_image.mp jet
    obtain ⟨⟨a,b⟩,both,fe⟩:=Finset.mem_image.mp pre
    obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
    have rim : obVertex s.H a := by
      change (a,b)∈obJets s.H (t+1) at jet
      unfold obJets at jet
      split at jet
      · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
        rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obVertex,obRim,Prod.swap] <;> omega
      · simp at jet
    change mkEdge a b=f at fe
    rw [←fe,Frame.edge_mk] at eq
    apply originWatch big inside new whereAt eq ?_ (of_decide_eq_true mask)
    have wall := (g.vertex (oblique s.H).walls a).mpr (obStaticSite (by omega) rim)
    obtain ⟨ed,atW,site⟩:=Finset.mem_biUnion.mp wall
    exact Finset.mem_biUnion.mpr ⟨ed,wallsRemain (g.script sc) t atW,site⟩
theorem slantParentWatch {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (big : 2 ≤ s.H) (inside : slantInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : slantWatched s c e := by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    exact originWatch big inside new whereAt repr (liveOld rfl live) (liveInsideCap live)
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      apply originWatch big inside new whereAt eq ?_ test.2.2.2
      exact Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
    · simp at jet
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem slantSideOffer {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (size : nodeClock i j≤2*h) (cap : (pupil i j).1+(pupil i j).2<c)
    (on : Primary.cell i j≠0) (d b : Point)
    (choice : (d=(1,0) ∧ b=(1,-1) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ b=(-1,1) ∧ Primary.cell i (j-1)≠0)) :
    mkEdge (pupil i j) (pupil i j+b)∈
      offers (oneSide h c) (nodeClock i j+1) (run (oneSide h c) (nodeClock i j)) := by
  have hl:=slantEvenFrom (h:=h) jp size cap on d (by tauto)
  apply offeredTurn hl
  rcases choice with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [branchDirs]
theorem slantRoomJet (s : Seed) {h d : ℕ} {c : ℤ} (low : Bool)
    (first : 1≤d) (range : d<s.H) (size : s.r+d+1≤h)
    (cap : let a:=obLip s.H (2*d); let p:=slantPlace s (if low then a.swap else a); p.1+p.2<c) :
    let a:=obLip s.H (2*d)
    let p:=slantPlace s (if low then a.swap else a)
    let b : Point:=if low then (-1,1) else (1,-1)
    mkEdge p (p+b)∈offers (oneSide h c) (2*(s.r+d+1)+1) (run (oneSide h c) (2*(s.r+d+1))) := by
  let I:=s.U+(if low then s.H else d)
  let J:=s.V+(if low then d else s.H)
  let a:=obLip s.H (2*d)
  let p:=slantPlace s (if low then a.swap else a)
  let dir : Point:=if low then (0,1) else (1,0)
  let b : Point:=if low then (-1,1) else (1,-1)
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have Jpos : 0<J := by cases low <;> dsimp [J] <;> omega
  have T : nodeClock I J=2*(s.r+d+1) := by cases low <;> dsimp [I,J,nodeClock,Seed.r] <;> omega
  have pe : pupil I J=p := by
    cases low <;> apply Prod.ext <;> dsimp [p,a,I,J,slantPlace,obLip,pupil,slantNode] <;> omega
  have now:=lipRows s d range
  have prior:=lipRows s (d-1) (by omega)
  have on : Primary.cell I J≠0 := by
    have row : I+J=s.r+d := by cases low <;> dsimp [I,J,Seed.r] <;> omega
    unfold Primary.cell
    rw [row]
    cases low
    · rw [show (I:ℤ)-J=s.y+d by dsimp [I,J,Seed.y]; omega]; exact now.1
    · rw [show (I:ℤ)-J=s.y+2*s.H-d by dsimp [I,J,Seed.y]; omega]; exact now.2
  have parents : (dir=(1,0) ∧ b=(1,-1) ∧ 0 < I ∧ Primary.cell (I-1) J≠0) ∨
      (dir=(0,1) ∧ b=(-1,1) ∧ Primary.cell I (J-1)≠0) := by
    cases low
    · left
      refine ⟨rfl,rfl,by dsimp [I]; omega,?_⟩
      unfold Primary.cell
      rw [show (I-1)+J=s.r+(d-1) by dsimp [I,J,Seed.r]; omega,
          show ((I-1:ℕ):ℤ)-J=s.y+(d-1:ℕ) by dsimp [I,J,Seed.y]; omega]
      exact prior.1
    · right
      refine ⟨rfl,rfl,?_⟩
      unfold Primary.cell
      rw [show I+(J-1)=s.r+(d-1) by dsimp [I,J,Seed.r]; omega,
          show (I:ℤ)-(J-1:ℕ)=s.y+2*s.H-(d-1:ℕ) by dsimp [I,J,Seed.y]; omega]
      exact prior.2
  have raw:=slantSideOffer (h:=h) Jpos (by omega) (by rw [pe]; exact cap) on dir b parents
  dsimp only
  rwa [pe,T] at raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem slantEmit (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (stop : 2*(s.r+1)+t≤2*h)
    (input : e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1)) :
    e∈offers (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t)) := by
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,hj,rfl⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,withinRegion⟩:=Finset.mem_filter.mp hj
  change slantMask s c p=true at withinRegion
  have ok : (slantPlace s p).1+(slantPlace s p).2<c := of_decide_eq_true withinRegion
  change (p,q)∈obJets s.H (t+1) at jet
  change mkEdge (slantPlace s (mkEdge p q).1) (slantPlace s (mkEdge p q).2)∈_
  rw [show mkEdge (slantPlace s (mkEdge p q).1) (slantPlace s (mkEdge p q).2)=mkEdge (slantPlace s p) (slantPlace s q) from (slantFrame s).edge_mk p q]
  unfold obJets at jet;split at jet
  · rename_i gate
    let d:=t/2
    have co : 2*d=t := by dsimp [d];omega
    have pre : 2*(s.r+1)+t=2*(s.r+d+1) := by omega
    rw [pre]
    have use (low : Bool) (eq : p=if low then (obLip s.H (2*d)).swap else obLip s.H (2*d))
        (endpt : slantPlace s q=slantPlace s p+(if low then (-1,1) else (1,-1))) :
        mkEdge (slantPlace s p) (slantPlace s q)∈offers (oneSide h c) (2*(s.r+d+1)+1)
          (run (oneSide h c) (2*(s.r+d+1))) := by
      rw [endpt,eq]
      apply slantRoomJet s low (by omega) (by omega) (by omega)
      dsimp only;rw [←eq];exact ok
    simp only [Nat.add_sub_cancel,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply use false
      · simp [co]
      · apply Prod.ext <;> dsimp [slantPlace,obLip] <;> omega
    · apply use true
      · simp [co]
      · apply Prod.ext <;> dsimp [slantPlace,obLip] <;> omega
  · simp at jet
theorem slantNoJet {s : Seed} {h t : ℕ} {c : ℤ} {p : Point} (inside : obInside s.H p) :
    slantPlace s p∉vertices (oneJet h t c) := by
  unfold oneJet
  split
  · intro seen
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp seen
    obtain rfl:=Finset.mem_singleton.mp old
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends
    rcases mk_cases ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2) with eq|eq <;>
      rw [eq] at ends <;> rcases ends with ep|ep
    all_goals
      obtain ⟨xx,yy⟩:=Prod.mk.inj (show (_,_)=_ from ep)
      dsimp [slantPlace,obInside] at xx yy inside
      omega
  · simp [vertices]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem incomingFixed {s : Script} {t : ℕ} {p u a : Point}
    (time : 0<t) (live : (p,u)∈(run s t).live)
    (link : mkEdge a p∈(run s t).edges) : u=a := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨fresh,_,one,m⟩:=memArrivals.mp live
    rcases Finset.mem_union.mp link with old|added
    · exact False.elim (fresh (bothVertices old).2)
    have nbr : a∈neighbors (accepted s (t+1) (run s t)) p := by
      apply (neighbor_iff _ _ _).mpr
      refine ⟨_,added,?_⟩
      rcases mk_cases a p with lt|lt <;> rw [lt] <;> simp
    obtain ⟨v,only⟩:=Finset.card_eq_one.mp one
    rw [only,Finset.mem_singleton] at nbr m
    exact m.trans nbr.symm
theorem slantRearOrigin (s : Seed) {h : ℕ} {c x y : ℤ} {u : Point}
    (range : c≤3*(h:ℤ)) (rear : 0≤x ∧ 0≤y ∧ x+y=s.H)
    (live : (slantPlace s (x,y),u)∈(run (oneSide h c) (2*(s.r+1))).live) :
    (0<x → u=slantPlace s (x-1,y)) ∧ (0<y → u=slantPlace s (x,y-1)) := by
  have cap:=liveInsideCap live
  have stop : s.r+1≤h := by dsimp [slantPlace,Seed.r] at cap ⊢; omega
  have use (k : ℕ) (small : k<s.H) (b : Point) (one : b=(1,0) ∨ b=(0,1))
      (dest : slantPlace s (k,(s.H:ℤ)-1-k)+b=slantPlace s (x,y)) :
      u=slantPlace s (k,(s.H:ℤ)-1-k) := by
    have cut : (slantPlace s (k,(s.H:ℤ)-1-k)).1+(slantPlace s (k,(s.H:ℤ)-1-k)).2<c := by
      rw [←dest] at cap; rcases one with rfl|rfl <;> dsimp at cap ⊢ <;> omega
    have link:=slantRearEdge s small stop cut b one
    dsimp only at link
    rw [dest] at link
    exact incomingFixed (by omega) live link
  constructor
  · intro pos; let k:=(x-1).toNat
    have kk : (k:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
    have here:=use k (by omega) (1,0) (Or.inl rfl) (by apply Prod.ext <;> dsimp [slantPlace] <;> omega)
    rw [here];congr 1;apply Prod.ext <;> dsimp <;> omega
  · intro pos; let k:=x.toNat
    have kk : (k:ℤ)=x := Int.toNat_of_nonneg (by omega)
    have here:=use k (by omega) (0,1) (Or.inr rfl) (by apply Prod.ext <;> dsimp [slantPlace] <;> omega)
    rw [here];congr 1;apply Prod.ext <;> dsimp <;> omega
theorem slantRearOut (s : Seed) {h : ℕ} {c x y X Y : ℤ} {u : Point}
    (range : c≤3*(h:ℤ)) (rear : 0≤x ∧ 0≤y ∧ x+y=s.H) (parallel : X+Y=s.H)
    (live : (slantPlace s (x,y),u)∈(run (oneSide h c) (2*(s.r+1))).live)
    (dir : (X-x,Y-y)∈branchDirs ((slantPlace s (x,y)).1-u.1,(slantPlace s (x,y)).2-u.2)) :
    X<0 ∨ Y<0 := by
  have hb:=slantRearOrigin s range rear live
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  by_cases px : 0<x
  · have oo:=hb.1 px
    by_cases py : 0<y
    · exact False.elim (by have eq:=congrArg Prod.fst (oo.symm.trans (hb.2 py)); dsimp [slantPlace] at eq; omega)
    · rw [oo] at dir
      have dd : (slantPlace s (x,y)).1-(slantPlace s (x-1,y)).1=1 := by dsimp [slantPlace]; omega
      have dy : (slantPlace s (x,y)).2-(slantPlace s (x-1,y)).2=0 := by dsimp [slantPlace]; omega
      rw [dd,dy] at dir; simp [branchDirs] at dir; omega
  · have oo:=hb.2 (by omega)
    rw [oo] at dir
    have dd : (slantPlace s (x,y)).1-(slantPlace s (x,y-1)).1=0 := by dsimp [slantPlace]; omega
    have dy : (slantPlace s (x,y)).2-(slantPlace s (x,y-1)).2=1 := by dsimp [slantPlace]; omega
    rw [dd,dy] at dir; simp [branchDirs] at dir; omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantSocketsFacts
end SlantSocketsFacts
open SlantSocketsFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem SlantSocketsFacts.choices {h t : ℕ} {c : ℤ} {p u d : Point}
    (live : (p,u)∈(run (oneSide h c) t).live) (high : p.1+p.2=level t)
    (turn : d∈branchDirs (p.1-u.1,p.2-u.2)) :
    if t%2=0 then (d=(1,1) ∨ d=(1,-1) ∨ d=(-1,1)) else d=(1,0) ∨ d=(0,1) := by
  cases t with
  | zero => simp [run,initial,oneSide] at live
  | succ t =>
    have inc:=(maximalHeading (allTips _ _ _ _ _ live).2 (oldEnd live).2 high).2
    by_cases ev : t%2=0
    · have od : (t+1)%2≠0 := by omega
      rw [if_neg od]
      simp only [slantSteps,if_pos ev,Finset.mem_singleton] at inc
      have x:=congrArg Prod.fst inc; have y:=congrArg Prod.snd inc
      change p.1-u.1=1 at x;change p.2-u.2=1 at y
      simpa [branchDirs,x,y] using turn
    · have od : (t+1)%2=0 := by omega
      rw [if_pos od]
      simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at inc
      rcases inc with e|e <;> obtain ⟨x,y⟩:=Prod.mk.inj (show (p.1-u.1,p.2-u.2)=_ from e)
      all_goals simp [branchDirs,x,y] at turn; tauto
private theorem SlantSocketsFacts.rimParam (s : Seed) {h t : ℕ} {c : ℤ} {p u : Point}
    (range : c≤3*(h:ℤ)) (wall : obVertex s.H p)
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) :
    (slantPlace s p).1+(slantPlace s p).2=level (2*(s.r+1)+t) ∧
      p.1+p.2=s.H+(t:ℤ)+((t:ℤ)+1)/2 := by
  obtain ⟨n,L,occupied⟩:=slantVertexBorn s range (liveInsideCap live) wall
  have tm:=slantWallClock L occupied live
  rw [←tm] at L
  exact ⟨L,by dsimp [slantPlace,level,Seed.r] at L; omega⟩
set_option maxHeartbeats 900000 in
theorem slantSocket (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (wide : 2 ≤ s.H) (wall : obVertex s.H p)
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live)
    (branch : (q.1-p.1,q.2-p.2)∈branchDirs ((slantPlace s p).1-u.1,(slantPlace s p).2-u.2))
    (atQ : obInside s.H q ∨ obTangent s.H p q ∨ obTangent s.H q p) :
    (p,q)∈obJets s.H (t+1) := by
  obtain ⟨x,y⟩:=p; obtain ⟨X,Y⟩:=q
  have ⟨high,param⟩:=rimParam s range wall live
  have form:=choices live high branch
  have parity : (2*(s.r+1)+t)%2=t%2 := by omega
  rw [parity] at form
  dsimp only [Prod.fst,Prod.snd] at form param branch
  by_cases rear : x+y=s.H
  · have tz : t=0 := by omega
    subst t; rw [Nat.add_zero] at live
    have base : 0≤x ∧ 0≤y ∧ x+y=s.H := by
      dsimp [obVertex,obRim,Prod.swap] at wall; omega
    have corner : x=0 ∨ y=0 := by
      by_contra! both
      have parents:=slantRearOrigin s range base live
      have impossible:=congrArg Prod.fst ((parents.1 (by omega)).symm.trans (parents.2 (by omega)))
      dsimp [slantPlace] at impossible;omega
    have arc : X+Y=s.H ∧ 0≤X ∧ 0≤Y := by
      dsimp [obInside,obTangent] at atQ; simp only [Nat.zero_mod,if_true,Prod.mk.injEq] at form; omega
    have nope:=slantRearOut s range base arc.1 live branch; omega
  · have rims : (0≤x ∧ x≤2*s.H ∧ y=s.H+(x+1)/2 ∧ x=t) ∨
        (0≤y ∧ y≤2*s.H ∧ x=s.H+(y+1)/2 ∧ y=t) := by
      dsimp [obVertex,obRim,Prod.swap] at wall;omega
    by_cases even : t%2=0
    · rw [if_pos even] at form
      simp only [Prod.mk.injEq] at form
      have sched : 3≤t+1 ∧ t+1≤2*s.H ∧ (t+1)%2=1 := by
        dsimp [obInside,obTangent] at atQ;omega
      simp only [obJets,if_pos sched,Nat.add_sub_cancel,obLip,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Prod.swap]
      dsimp [obInside,obTangent] at atQ;omega
    · rw [if_neg even] at form; simp only [Prod.mk.injEq] at form
      dsimp [obInside,obTangent] at atQ;omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantEnterFacts
end SlantEnterFacts
open SlantEnterFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
private theorem SlantEnterFacts.addJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈obJets s.H t) (cap : (slantPlace s p).1+(slantPlace s p).2<c) :
    mkEdge (slantPlace s p) (slantPlace s q)∈((slantFrame s).script (slantChild s c)).jetsAt t := by
  have im : mkEdge p q∈(slantChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true cap⟩,rfl⟩
  change _∈((slantChild s c).jetsAt t).image (slantFrame s).edge
  simpa only [Frame.edge_mk,slantAt] using Finset.mem_image_of_mem (slantFrame s).edge im
private theorem SlantEnterFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H)
    (w : slantWatched s c (mkEdge (slantPlace s p) (slantPlace s q)))
    (hit : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t)))
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live)
    (turn : slantPlace s q-slantPlace s p∈branchDirs ((slantPlace s p).1-u.1,(slantPlace s p).2-u.2)) :
    mkEdge (slantPlace s p) (slantPlace s q)∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run (oneSide h c) (2*(s.r+1)+t)) (mkEdge (slantPlace s p) (slantPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have near : Adjacent (slantPlace s p) (slantPlace s q) := by
    change heading _ ((slantPlace s q).1-(slantPlace s p).1) ((slantPlace s q).2-(slantPlace s p).2) at hd
    unfold heading at hd;unfold Adjacent;split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [slantPlace,Adjacent] at near ⊢;omega
  have cap:=liveInsideCap live
  by_cases inn : obInside s.H p
  · right
    refine ⟨slantPlace s p,u,slantInsideAt.mpr ⟨inn,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (slantPlace s p+(slantPlace s q-slantPlace s p))=_
      congr 1;abel⟩
  · left;apply addJet _ cap
    have rest:=(slantSeenShape big lnear w).resolve_left inn
    have wall : obVertex s.H p := by
      rcases rest with qi|tang|tang
      · have bd:=slantWatchRange near w
        exact (slantEntryClosed s range qi lnear bd.1 bd.2 hit).resolve_left inn
      all_goals dsimp [obTangent,obVertex,obRim,Prod.swap] at tang ⊢;omega
    apply slantSocket s range big wall live _ rest
    have diff : slantPlace s q-slantPlace s p=(q.1-p.1,q.2-p.2) := by
      apply Prod.ext <;> dsimp [slantPlace] <;> ring
    rwa [diff] at turn
theorem slantEnter (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H) (w : slantWatched s c e)
    (hit : e∈accepted (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t))) :
    e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run (oneSide h c) (2*(s.r+1)+t)) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=slantFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    let p:=g.inverse a; let q:=g.inverse (a+d)
    have pa : slantPlace s p=a := g.point_inverse _
    have qb : slantPlace s q=a+d := g.point_inverse _
    have er : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb];exact eq
    rw [←er] at w hit ⊢
    apply turnEntry s range big w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (2*(s.r+1)+t+1) c at jet
    let p:=g.inverse e.1;let q:=g.inverse e.2
    have pa : slantPlace s p=e.1 := g.point_inverse _
    have qb : slantPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c _) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,slantPlace] at hd ⊢;split at hd <;>omega
    have seen:=slantSeenShape big near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases seen with ip|iq|tg|tg
    · exact False.elim (slantNoJet ip both.1)
    · exact False.elim (slantNoJet iq both.2)
    all_goals
      have vertical : e.1.1=e.2.1 := by
        unfold oneJet at jet;split at jet
        · have eqj:=Finset.mem_singleton.mp jet
          rw [eqj];generalize (↑(2*(s.r+1)+t+1):ℤ)=z
          rcases mk_cases (z-1,z/2-1) (z-1,z/2) with ord|ord <;> rw [ord]
        · simp at jet
      rw [←pa,←qb] at vertical
      dsimp [slantPlace,obTangent] at vertical tg;omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCrossFacts
end SlantCrossFacts
open SlantCrossFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
private theorem SlantCrossFacts.obWallShape {h : ℕ} {e : Edge} (wall : e∈(oblique h).walls) (dg : isDiag e=true) :
    ∃a b,mkEdge a b=e ∧ obDiagonal h a b := by
  rcases Finset.mem_union.mp wall with back|roof
  · obtain ⟨i,_,w⟩:=Finset.mem_biUnion.mp back
    simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl <;> simp [diag_mk] at dg
  · obtain ⟨i,ix,w⟩:=Finset.mem_biUnion.mp roof
    have bound:=Finset.mem_range.mp ix
    simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl
    · refine ⟨_,_,rfl,Or.inl ?_⟩; simp [diag_mk,obLip] at dg
      dsimp [roofDiagonal,obLip];omega
    · refine ⟨_,_,rfl,Or.inr ?_⟩; simp [diag_mk,obLip] at dg
      dsimp [roofDiagonal,obLip,Prod.swap];omega
theorem slantNoWallCross (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (range : c≤3*(h:ℤ)) (watch : slantWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((slantFrame s).script (slantChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by rw [←(slantFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=obWallShape hf dg
  rw [←loc,Frame.edge_mk,slantAt,slantAt] at img
  let P:=slantPlace s a;let Q:=slantPlace s b
  have oriented : P.1<Q.1 ∧ P.2<Q.2 := by
    dsimp [P,Q,slantPlace];rcases se with s0|s0 <;>dsimp [roofDiagonal,Prod.swap] at s0 <;> omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=slantWatchRange near (show slantWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have cut : P.1+P.2<c := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented;rw [u]; dsimp at oriented ⊢;omega
  obtain ⟨n,wall⟩:=slantDiagonalBorn s se range cut
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem slantCopiedFits (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (stop : 2*(s.r+1)+t≤2*h) :
    Fits (slantInterior s c) (slantWatched s c)
      (run (oneSide h c) (2*(s.r+1)+t)) (run ((slantFrame s).script (slantChild s c)) t) := by
  apply runFitsUntil _ _ (2*(s.r+1)) t (slantInitial s h c big) _ t (by omega)
  intro q before
  have bound : 2*(s.r+1)+q≤2*h := by omega
  constructor
  · intro p _
    change insideCap c p=slantMask s c ((slantFrame s).inverse p)
    unfold slantMask;rw [show slantPlace s ((slantFrame s).inverse p)=p from (slantFrame s).point_inverse p]
  · intro e _;rfl
  · exact fun w dg=>watchShadow w dg
  · exact wallsRemain _ _
  · intro e w a dg;exact slantNoWallCross s range w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact slantEmit s bound jet
  · intro e w hit;exact slantEnter s range big w hit
  · exact fun _ raw=>slantLocalize raw
  · exact fun i absent a inc=>slantParentWatch big i absent a inc
  · exact fun i absent a inc=>slantLocalWatch big i absent a inc
theorem slantCopiedTip (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (stop : 2*(s.r+1)+t≤2*h) (p u : Point)
    (inside : obInside s.H p) (mask : slantMask s c p=true) :
    ((slantPlace s p,slantPlace s u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) ↔
    (p,u)∈(run (slantChild s c) t).live :=
  ((slantCopiedFits s range big t stop).tips
    (slantInsideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (slantPlacedTips s c t p u)
theorem slantCopiedWitness (s : Seed) {h T : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (stop : T≤2*h) {p U : Point} (inside : obInside s.H p)
    (live : (slantPlace s p,U)∈(run (oneSide h c) T).live) :
    2*(s.r+1)<T ∧ ∃u,slantPlace s u=U ∧ (p,u)∈(run (slantChild s c) (T-2*(s.r+1))).live := by
  have cut:=liveInsideCap live
  have bound:=(allTips h c T _ _ live).1.2.2
  have past : 2*(s.r+1)<T := by dsimp [slantPlace,obInside,Seed.r] at bound inside ⊢;omega
  let u:=(slantFrame s).inverse U
  have place : slantPlace s u=U := (slantFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (slantCopiedTip s range big _ (by omega) p u inside (decide_eq_true cut)).mp
  rwa [place,show 2*(s.r+1)+(T-2*(s.r+1))=T by omega]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem maskRunEq (a b : Script) (I : Point→Prop)
    (init : initial a=initial b) (jets : ∀ n,a.jetsAt n=b.jetsAt n)
    (edges : a.allowsEdge=b.allowsEdge) (allow : ∀p,I p → a.allowed p=b.allowed p)
    (ac : ∀t p u,(p,u)∈(run a t).live → I p) (bc : ∀t p u,(p,u)∈(run b t).live → I p)
    (t : ℕ) : run a t=run b t := by
  induction t with
  | zero=>exact init
  | succ t ih=>
    have batch : accepted a (t+1) (run a t)=accepted b (t+1) (run b t) := by
      rw [ih];unfold accepted free offers;rw [jets,edges]
    have hist : (run a (t+1)).edges=(run b (t+1)).edges := by
      change (run a t).edges∪_= (run b t).edges∪_; rw [batch,ih]
    have records : (run a (t+1)).live=(run b (t+1)).live := by
      ext e;obtain ⟨p,u⟩:=e
      by_cases inp : I p
      · change (p,u)∈arrivals a (run a t).edges _ ↔ (p,u)∈arrivals b (run b t).edges _
        rw [memArrivals,memArrivals,allow p inp,batch,ih]
      · exact iff_of_false (fun h=>inp (ac _ _ _ h)) (fun h=>inp (bc _ _ _ h))
    rcases ha : run a (t+1) with ⟨s,l⟩;rcases hb : run b (t+1) with ⟨v,w⟩
    rw [ha,hb] at hist records
    cases hist; cases records;rfl
theorem agreeingAxialMasks {h : ℕ} (hp : 0<h) (M N : Point→Bool)
    (site : ∀p,sideInside (2*h) p → M p=N p)
    (inlet : ∀ t r,r∈axialJets h t → M r.1=N r.1) (t : ℕ) :
    run (withCuts (axial h).walls (axialJets h) M) t =
      run (withCuts (axial h).walls (axialJets h) N) t := by
  apply maskRunEq (withCuts (axial h).walls (axialJets h) M) (withCuts (axial h).walls (axialJets h) N) (sideInside (2*h)) rfl _ rfl site _ _ t
  · intro n;unfold withCuts;dsimp only;congr 1
    ext r;simp only [Finset.mem_filter]
    by_cases yes : r∈axialJets h n
    · rw [inlet n r yes]
    · simp [yes]
  · exact fun t p u m=>(Oblique.capturedAxial h hp M t p u m).1
  · exact fun t p u m=>(Oblique.capturedAxial h hp N t p u m).1
theorem initialAxialJets {h t : ℕ} {r : Point×Point} (m : r∈axialJets h t) :
    0≤r.1.1 ∧ r.1.1≤2*h ∧ 0≤r.1.2 ∧ r.1.2≤2*h := by
  unfold axialJets at m;split at m
  · simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> dsimp <;>omega
  · simp at m
def northEarly (s : Seed) : Point→Bool := fun p=>decide (1<(northPlace s p).1)
theorem northUncutSum (s : Seed) {D : ℕ} (age : s.r≤D) (p : Point)
    (small : p.1≤2*s.H ∧ p.2≤2*s.H) :
    (northPlace s p).1+(northPlace s p).2<6*(D:ℤ) := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  dsimp [northPlace,Seed.r,Seed.y] at age ⊢; omega
theorem northLoose (s : Seed) {D : ℕ} (age : s.r≤D) (t : ℕ) :
    run (northChild s (6*(D:ℤ))) t =
      run (withCuts (axial s.H).walls (axialJets s.H) (northEarly s)) t := by
  apply agreeingAxialMasks (by dsimp [Seed.H];positivity)
  · intro p inner
    have bd : p.1≤2*s.H ∧ p.2≤2*s.H := by dsimp [sideInside] at inner;omega
    simp [northMask,northEarly,northUncutSum s age p bd]
  · intro n r nr
    have ⟨_,a,_,b⟩:=initialAxialJets nr
    simp [northMask,northEarly,northUncutSum s age _ ⟨a,b⟩]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace HiddenRoofFacts
end HiddenRoofFacts
open HiddenRoofFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace UpperHalfFacts
end UpperHalfFacts
open UpperHalfFacts
open RoomSource.Seed RoomSource.Frontier
def RelEdges (H : ℤ) (A B : Finset Edge) : Prop := ∀e,refl H e∈A ↔ e∈B
def RelLive (H : ℤ) (A B : Finset (Point×Point)) : Prop :=
  ∀p u,(point H p,point H u)∈A ↔ (p,u)∈B
private theorem UpperHalfFacts.crossStar {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) {p q : Point} :
    point H q∈neighbors A (point H p) ↔ q∈neighbors B p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,hit,ends⟩;exact ⟨refl H f,(edges _).mp (by simpa using hit),(incident (H:=H)).mp (by simpa using ends)⟩
  · rintro ⟨e,hit,ends⟩;exact ⟨refl H e,(edges _).mpr hit,incident.mpr ends⟩
private theorem UpperHalfFacts.crossSites {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) {p : Point} :
    point H p∈vertices A ↔ p∈vertices B := by
  rw [vertex_iff,vertex_iff]
  exact ⟨fun ⟨u,m⟩=>⟨point H u,(crossStar edges).mp (by simpa using m)⟩,
    fun ⟨u,m⟩=>⟨point H u,(crossStar edges).mpr m⟩⟩
private theorem UpperHalfFacts.crossDegree {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) (p : Point) :
    (neighbors A (point H p)).card=(neighbors B p).card := by
  have eq : neighbors A (point H p)=(neighbors B p).image (point H) := by
    ext u
    obtain ⟨v,rfl⟩ : ∃v,point H v=u := ⟨point H u,point2 _ _⟩
    simpa [Finset.mem_image] using (crossStar (p:=p) (q:=v) edges)
  rw [eq,Finset.card_image_of_injective];exact fun _ _ h=>pointInj.mp h
private theorem UpperHalfFacts.crossRaw {H : ℤ} {a b : Script} {z w : State} {t : ℕ}
    (jets : RelEdges H (a.jetsAt t) (b.jetsAt t)) (records : RelLive H z.live w.live) :
    RelEdges H (offers a t z) (offers b t w) := by
  intro e
  constructor
  · intro raw
    rcases Finset.mem_union.mp raw with parent|jet
    · obtain ⟨⟨p,u⟩,m,br⟩:=Finset.mem_biUnion.mp parent
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(point H p,point H u),(records _ _).mp (by simpa using m),by simpa using branchForward H br⟩)
    · exact Finset.mem_union_right _ ((jets _).mp jet)
  · intro raw
    rcases Finset.mem_union.mp raw with parent|jet
    · obtain ⟨⟨p,u⟩,m,br⟩:=Finset.mem_biUnion.mp parent
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(point H p,point H u),(records _ _).mpr m,branchForward H br⟩)
    · exact Finset.mem_union_right _ ((jets _).mpr jet)
theorem crossRun (H : ℤ) (a b : Script) (walls : RelEdges H a.walls b.walls)
    (jets : ∀t,RelEdges H (a.jetsAt t) (b.jetsAt t)) (seeds : RelLive H a.seeds b.seeds)
    (allow : ∀p,a.allowed (point H p)=b.allowed p) (can : ∀e,a.allowsEdge (refl H e)=b.allowsEdge e)
    (t : ℕ) : RelEdges H (run a t).edges (run b t).edges ∧ RelLive H (run a t).live (run b t).live := by
  induction t with
  | zero=>exact ⟨walls,seeds⟩
  | succ t ih=>
    have raw:=crossRaw (jets (t+1)) ih.2
    have fr : RelEdges H (free a (t+1) (run a t)) (free b (t+1) (run b t)) := by
      intro e;unfold free
      rw [Finset.mem_filter,Finset.mem_filter,raw,can,ih.1,reflDiag,←reflOpp,ih.1]
    have ad : RelEdges H (accepted a (t+1) (run a t)) (accepted b (t+1) (run b t)) := by
      intro e;unfold accepted;rw [Finset.mem_filter,Finset.mem_filter,fr,reflDiag,←reflOpp,fr]
    constructor
    · intro e;change _∈(run a t).edges∪_ ↔ _∈(run b t).edges∪_
      rw [Finset.mem_union,Finset.mem_union,ih.1,ad]
    · intro p u;change (_,_)∈arrivals a (run a t).edges _ ↔ (p,u)∈arrivals b (run b t).edges _
      rw [memArrivals,memArrivals,crossSites ih.1,allow,crossDegree ad,crossStar ad]
def upperAxial (h : ℕ) :=
  withCuts (axial h).walls (axialJets h) (fun p=>decide ((h:ℤ)<p.2))
theorem upperToLower (h t : ℕ) :
    RelLive h (run (upperAxial h) t).live (run (half h (axial h)) t).live := by
  apply (crossRun h (upperAxial h) (half h (axial h)) (standardSym h (rearSym h)).walls _ (by intro p u;simp [upperAxial,half,axial,withCuts]) _ (by intro e;rfl) t).2
  · intro n e
    have lo:=halfJets h n (axialRear h)
    change (half h (axial h)).jetsAt n=lowJets h n at lo
    rw [lo]
    unfold lowJets
    change refl (h:ℤ) e∈unoriented ((axialJets h n).filter _) ↔ _
    unfold axialJets;split
    · rename_i gate
      let a : Point:=((n:ℤ)-1,(n:ℤ)/2-1)
      let b : Point:=((n:ℤ)-1,(n:ℤ)/2)
      let A : Point:=point h a
      let B : Point:=point h b
      have jet : ({((((n:ℤ)-1,(n:ℤ)/2-1),((n:ℤ)-1,(n:ℤ)/2-1+1))),
          ((((n:ℤ)-1,2*(h:ℤ)-((n:ℤ)/2-1)),((n:ℤ)-1,2*(h:ℤ)-((n:ℤ)/2-1)-1)))} : Finset (Point×Point)) =
          ({(a,b),(A,B)}:Finset (Point×Point)) := by
        have left : (n:ℤ)/2-1+1=(n:ℤ)/2 := by omega
        have right : 2*(h:ℤ)-((n:ℤ)/2-1)-1=2*(h:ℤ)-(n:ℤ)/2 := by omega
        simp only [a,b,A,B,point,left,right]
      have visA : h<A.2 := by dsimp [A,a,point];omega
      have visa : ¬((h:ℤ)<a.2) := by dsimp [a]; omega
      have ee : mkEdge A B=refl h (lowEdge n) := (reflMk h a b).symm
      rw [jet]
      have sel : ({(a,b),(A,B)} : Finset (Point×Point)).filter (fun r=>decide ((h:ℤ)<r.1.2))={(A,B)} := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,decide_eq_true_eq]
        constructor
        · rintro ⟨rfl|rfl,ok⟩;exact False.elim (visa ok);rfl
        · rintro rfl;exact ⟨Or.inr rfl,visA⟩
      rw [sel]
      simp only [unoriented,Finset.image_singleton,Finset.mem_singleton,ee,reflInj]
    · simp [unoriented]
  · intro p;change decide ((h:ℤ)<(point h p).2)= (true && decide (p.2<(h:ℤ)))
    rw [Bool.true_and];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];dsimp [point];omega
theorem upperLivesInFull {h t : ℕ} {p u : Point} (live : (p,u)∈(run (upperAxial h) t).live) :
    (p,u)∈(run (axial h) t).live := by
  have lower:=(upperToLower h t (point h p) (point h u)).mp (by simpa using live)
  have full:=((standardFits h t (rearSym h)).live _ _).mp lower
  exact ((runSym (standardSym h (rearSym h)) t).2 p u).mp full.2
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.AxialMidpoint
theorem dyadicGap {j k U V : ℕ} (gridU : 2*2^j∣U) (gridV : 2*2^j∣V)
    (sooner : U+V+2^j<2^k) : U+V+2*2^j≤2^k := by
  have less : j<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show (2:ℕ)^j<2^k by omega)
  have top : 2*2^j∣2^k := by rw [←pow_succ']; exact pow_dvd_pow _ (by omega)
  have sum := dvd_add gridU gridV
  have hpos : 0<(2:ℕ)^j := by positivity
  have mulpos : 0<2*2^j := by omega
  obtain ⟨a,ha⟩ := sum
  obtain ⟨b,hb⟩ := top
  have ab : a<b := by
    apply (Nat.mul_lt_mul_left mulpos).mp
    omega
  have w := Nat.mul_le_mul_left (2*2^j) (show a+1≤b by omega)
  rw [Nat.mul_add,Nat.mul_one] at w
  omega
theorem centralOnly {j k U V : ℕ} (gridU : 2*2^j∣U) (gridV : 2*2^j∣V)
    (equality : U+V+2^j=2^k) : j=k ∧ U=0 ∧ V=0 := by
  have le : j≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show (2:ℕ)^j≤2^k by omega)
  by_cases strict : j<k
  · have d : 2*2^j∣2^k := by rw [←pow_succ']; exact pow_dvd_pow _ (by omega)
    have hpos : 0<(2:ℕ)^j := by positivity
    have split : 2*2^j∣2^j := (Nat.dvd_add_right (dvd_add gridU gridV)).mp (equality ▸ d)
    have bound := Nat.le_of_dvd hpos split; omega
  · have same : j=k := by omega
    subst k; exact ⟨rfl,by omega,by omega⟩
theorem ordinaryCloses {j k U V : ℕ} (g : 2*2^j∣U) (f : 2*2^j∣V)
    (openBefore : 2*(U+V+2^j)+2<2*2^k+2) :
    2*(U+V+2^j)+2+2*2^j≤2*2^k+2 ∧ j<k := by
  have before : U+V+2^j<2^k := by omega
  have cap := dyadicGap g f before
  exact ⟨by omega,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show (2:ℕ)^j<2^k by omega)⟩
theorem straightNorth {j k U V : ℕ} (g : 2*2^j∣U) (f : 2*2^j∣V)
    (first : 2*(U+V+2^j)-2+4≤2*2^k+2) :
    (2*(U+V+2^j)-2+2*2^j≤2*2^k-2 ∧ j<k) ∨ (j=k ∧ U=0 ∧ V=0) := by
  have hpos : 0<(2:ℕ)^j := by positivity
  by_cases strict : U+V+2^j<2^k
  · have cap := dyadicGap g f strict
    exact Or.inl ⟨by omega,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show (2:ℕ)^j<2^k by omega)⟩
  · exact Or.inr (centralOnly g f (by omega))
end ToothpickGrowth.Room.Frozen.AxialMidpoint
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem emptyPriorFirst (H : ℕ) (M : Point→Bool) (t : ℕ) (early : t<4) :
    run (withCuts (axial H).walls (axialJets H) M) t=initial (withCuts (axial H).walls (axialJets H) M) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (by omega)]
    have jet : axialJets H (t+1)=∅ := by simp [axialJets,show ¬4≤t+1 by omega]
    simp [advance,accepted,free,offers,arrivals,initial,withCuts,unoriented,jet,vertices]
theorem firstPositiveAge {H t : ℕ} {M : Point→Bool} {p u : Point}
    (live : (p,u)∈(run (withCuts (axial H).walls (axialJets H) M) t).live) : 4≤t := by
  by_contra! lt
  rw [emptyPriorFirst H M t lt] at live
  simp [initial,withCuts] at live
theorem firstPair {H : ℕ} {M : Point→Bool} {p u : Point} (wide : 2≤H)
    (live : (p,u)∈(run (withCuts (axial H).walls (axialJets H) M) 4).live) :
    (u=(3,1) ∧ p=(3,2)) ∨ (u=(3,2*(H:ℤ)-1) ∧ p=(3,2*(H:ℤ)-2)) := by
  let a:=withCuts (axial H).walls (axialJets H) M
  change (p,u)∈arrivals a (run a 3).edges (accepted a 4 (run a 3)) at live
  rw [emptyPriorFirst H M 3 (by decide)] at live
  obtain ⟨empty,_,_,nbr⟩:=memArrivals.mp live
  obtain ⟨ed,acc,ep⟩:=(neighbor_iff _ _ _).mp nbr
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp acc).1).1
  rcases Finset.mem_union.mp raw with fromTip|jet
  · simpa [a,initial,withCuts] using fromTip
  · obtain ⟨⟨b,v⟩,filtered,eq⟩:=Finset.mem_image.mp jet
    have body:=(Finset.mem_filter.mp filtered).1
    change (b,v)∈axialJets H 4 at body
    have gate : 4≤4 ∧ 4≤2*H ∧ 4%2=0 := by omega
    unfold axialJets at body;rw [if_pos gate] at body
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at body
    have old {b v : Point} (jet' : (b,v)∈axialJets H 4) : b∈vertices (initial a).edges := by
      apply sideStaticSite (by omega)
      unfold axialJets at jet';rw [if_pos gate] at jet'
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet'
      rcases jet' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideVertex] <;> omega
    have prev : b∈vertices (initial a).edges := old (Finset.mem_filter.mp filtered).1
    change mkEdge b v=ed at eq
    rw [←eq] at ep
    have ordered : u=b ∧ p=v := by
      rcases mk_cases b v with z|z <;> rw [z] at ep <;> dsimp at ep
      all_goals rcases ep with ⟨l,r⟩|⟨l,r⟩ <;> first | exact ⟨r.symm,l.symm⟩ | exact ⟨l.symm,r.symm⟩ | exact False.elim (empty (l ▸ prev)) | exact False.elim (empty (r ▸ prev))
    rcases ordered with ⟨rfl,rfl⟩
    rcases body with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left;norm_num
    · right;norm_num;omega
theorem seedGridU (s : Seed) : 2*s.H∣s.U := by
  refine ⟨s.u,?_⟩;dsimp [Seed.H,Seed.U];rw [pow_succ];ring
theorem seedGridV (s : Seed) : 2*s.H∣s.V := by
  refine ⟨s.v,?_⟩;dsimp [Seed.H,Seed.V];rw [pow_succ];ring
theorem northMidSplit (s : Seed) {k : ℕ} (old : 2*s.r-2+4≤2*2^k+2) :
    (2*s.r-2+2*s.H≤2*2^k-2 ∧ s.h<k ∧ s.r≤2^k) ∨
    (s.h=k ∧ s.U=0 ∧ s.V=0) := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  rcases AxialMidpoint.straightNorth (seedGridU s) (seedGridV s) old with l|r
  · exact Or.inl ⟨l.1,l.2,by omega⟩
  · exact Or.inr r
theorem centralMidPair (s : Seed) {k : ℕ} {c : ℤ} {v u : Point} (big : 4≤(2:ℕ)^k)
    (center : s.h=k ∧ s.U=0 ∧ s.V=0) (right : 1<(northPlace s v).1)
    (live : (v,u)∈(run (northChild s c) 4).live) :
    northPlace s v=((2:ℤ)^k-1,2*(2:ℤ)^k-1) ∧ northPlace s u=((2:ℤ)^k,2*(2:ℤ)^k-1) := by
  have width : s.H=2^k := by dsimp [Seed.H];rw [center.1]
  have widthi : (s.H:ℤ)=(2:ℤ)^k := by exact_mod_cast width
  have hp : (4:ℤ)≤(s.H:ℤ) := by exact_mod_cast (show 4 ≤ s.H by omega)
  have U:=center.2.1;have V:=center.2.2
  rcases firstPair (by omega) live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · dsimp [northPlace,Seed.r,Seed.y] at right;omega
  · constructor <;> apply Prod.ext <;> dsimp [northPlace,Seed.r,Seed.y] <;> omega
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace MidpointMasksFacts
end MidpointMasksFacts
open MidpointMasksFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem MidpointMasksFacts.gridSteps {w U V : ℕ} (hp : 0<w) (gu : 2*w∣U) (gv : 2*w∣V) :
    V+2*w≤U ∨ U=V ∨ U+2*w≤V := by
  obtain ⟨a,rfl⟩:=gu;obtain ⟨b,rfl⟩:=gv
  rcases lt_trichotomy b a with l|l|l
  · left;have h:=Nat.mul_le_mul_left (2*w) (show b+1≤a by omega);rw [Nat.mul_add,Nat.mul_one] at h;exact h
  · subst a; exact Or.inr (Or.inl rfl)
  · right;right;have h:=Nat.mul_le_mul_left (2*w) (show a+1≤b by omega);rw [Nat.mul_add,Nat.mul_one] at h;exact h
private theorem MidpointMasksFacts.fullAxial (h : ℕ) : withCuts (axial h).walls (axialJets h) (fun _=>true)=axial h := by
  simp [withCuts,axial]
theorem northMidIntoFull (s : Seed) {D t : ℕ} (age : s.r≤D) {p u : Point}
    (live : (p,u)∈(run (northChild s (6*(D:ℤ))) t).live) :
    (p,u)∈(run (axial s.H) t).live := by
  rw [northLoose s age t] at live
  let A:=northEarly s
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have cap:=Oblique.capturedAxial s.H hp A t p u live
  rcases gridSteps hp (seedGridU s) (seedGridV s) with east|same|west
  · have test (q : Point) (pos : 0≤q.2) : A q=true := by
      change decide (1<(northPlace s q).1)=true
      apply decide_eq_true
      change 1<1+((s.U:ℤ)-s.V-s.H)+q.2
      omega
    have eq:=agreeingAxialMasks hp A (fun _=>true) (fun q qi=>test q (by dsimp [sideInside] at qi;omega))
      (fun n r src=>test r.1 (initialAxialJets src).2.2.1) t
    rw [fullAxial] at eq
    rwa [←eq]
  · have masks : A=(fun q=>decide ((s.H:ℤ)<q.2)) := by
      funext q;apply Bool.eq_iff_iff.mpr
      simp [A,northEarly,northPlace,Seed.y,same];omega
    change (p,u)∈(run (withCuts (axial s.H).walls (axialJets s.H) A) t).live at live
    rw [masks] at live
    exact Horizontal.upperLivesInFull live
  · have m:=cap.2.1;have v:=cap.1
    change decide (1<(northPlace s p).1)=true at m
    have inner:=of_decide_eq_true m
    dsimp [sideInside] at v;dsimp [northPlace,Seed.y] at inner;omega
theorem slantMidIntoFull (s : Seed) {D t : ℕ} (room : s.r+s.H≤D) {p u : Point}
    (live : (p,u)∈(run (slantChild s (6*(D:ℤ))) t).live) : (p,u)∈(run (oblique s.H) t).live := by
  let A:=slantChild s (6*(D:ℤ))
  let B:=oblique s.H
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have fits (q : Point) (xy : q.1≤2*s.H ∧ q.2≤2*s.H) : (slantPlace s q).1+(slantPlace s q).2<6*(D:ℤ) := by
    dsimp [slantPlace,Seed.r] at room ⊢;omega
  have eq : run A t=run B t := by
    apply maskRunEq A B (obInside s.H) rfl _ rfl _ _ _ t
    · intro n
      change unoriented ((obJets s.H n).filter _)=unoriented (obJets s.H n)
      congr 1
      apply Finset.filter_true_of_mem
      intro r yes
      change decide ((slantPlace s r.1).1+(slantPlace s r.1).2<6*(D:ℤ))=true
      apply decide_eq_true;apply fits
      unfold obJets at yes
      split at yes
      · simp only [Finset.mem_insert,Finset.mem_singleton] at yes
        rcases yes with rfl|rfl <;> dsimp [obLip] <;>omega
      · simp at yes
    · intro q i;change decide (_<_)=true
      apply decide_eq_true;apply fits;dsimp [obInside] at i;omega
    · intro n p u hot
      change (p,u)∈(run (slantChild s _) n).live at hot
      rw [slantChildLimited] at hot
      exact Oblique.nativeEnclosure hp _ n p u hot
    · intro n p u hot
      change (p,u)∈(run (oblique s.H) n).live at hot
      rw [←Oblique.noLimit] at hot
      exact Oblique.nativeEnclosure hp _ n p u hot
  rwa [←eq]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem dyadicBit {k : ℕ} {x : ℤ} (on : pascal (2^k) x≠0) :
    x=(2:ℤ)^k ∨ x= -(2:ℤ)^k := by
  have eq:=power_step pascal (fun _ _=>rfl) k 0 x
  rw [Nat.zero_add] at eq
  change pascal (2^k) x=(if x-(2:ℤ)^k=0 then (1:ZMod 2) else 0)+
    (if x+(2:ℤ)^k=0 then 1 else 0) at eq
  by_contra! bad;rw [if_neg (by omega),if_neg (by omega),add_zero] at eq;exact on eq
theorem midSlantAbove (k : ℕ) {h : ℕ} {c : ℤ} {p u : Point} (sz : 2^k+1≤h)
    (live : (p,u)∈(run (oneSide h c) (2*2^k+2)).live)
    (front : p.1+p.2=level (2*2^k+2)) : 2*(2:ℤ)^k≤p.2 := by
  let R:ℕ:=2^k
  have re : (R:ℤ)=(2:ℤ)^k := by simp [R]
  have e : 2*2^k+2=2*(R+1) := by dsimp [R];omega
  rw [e] at live front
  obtain ⟨i,j,jp,T,atHe,on⟩:=slantAddress sz front live
  have sum : i+j=R := by dsimp [nodeClock] at T;omega
  change pascal (i+j) ((i:ℤ)-j)≠0 at on
  rw [sum] at on
  have lr:=dyadicBit on
  rw [←atHe];dsimp [pupil,slantNode];omega
theorem noNorthTipAtTwo (k : ℕ) {h : ℕ} {c : ℤ} {p u : Point} (sz : 2^k≤h)
    (large : 4≤(2:ℕ)^k) (base : 5<c)
    (x : p.1=2) (live : (p,u)∈(run (oneSide h c) (2*2^k+1)).live)
    (row : p.2=2*(2:ℤ)^k-1) : False := by
  let R:ℕ:=2^k;let n:=R-2
  have re : (R:ℤ)=(2:ℤ)^k := by simp [R]
  have age : n+2=R := by dsimp [n,R];omega
  have tm : 4+2*n+1=2*2^k+1 := by dsimp [n,R];omega
  have xc:=liveInsideCap live
  have cap : p.1+3+2*(n:ℤ)<c := by omega
  have value:=northOddSigned (h:=h) (by omega) base n (by omega) p.1 (by omega) cap
  rw [tm,show n+3=R+1 by omega] at value
  have whereAt : northSite (2*2^k+1) p.1=p := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have present : northSite (2*2^k+1) p.1∈points (run (oneSide h c) (2*2^k+1)) :=
    whereAt.symm ▸ point_mem.mpr ⟨u,live⟩
  have first : pascal R 0=0 := by by_contra! on;have bad:=dyadicBit on;omega
  have second : pascal R 2=0 := by by_contra! on;have bad:=dyadicBit on;omega
  rw [northBit,if_pos present,x] at value
  change (1:ZMod 2)=pascal R 0+pascal R 2 at value
  rw [first,second,add_zero] at value;exact one_ne_zero value
theorem terminalParent {D h : ℕ} {c : ℤ} {p u : Point} (size : 4≤D) (below : p.2<2*(D:ℤ))
    (wall : Terminal h p u) (live : (p,u)∈(run (oneSide h c) (2*D+2)).live) :
    u.1=2 ∧ u.2=p.2 ∧ ∃v,(u,v)∈(run (oneSide h c) (2*D+1)).live := by
  obtain ⟨j,_,rfl,uX⟩:=wall
  have behind : (1:ℤ)+(2*(j:ℤ)+1)<level ((2*D+1)+1) := by dsimp [level] at *;omega
  obtain ⟨v,hot,_⟩:=parentOfDelayed (t:=2*D+1) live behind
  have dir:=(allTips h c (2*D+2) _ _ live).2
  rw [heading,if_pos (by omega)] at dir
  exact ⟨uX,by dsimp at dir ⊢;omega,v,hot⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open RoomSource.Seed RoomSource.Frontier AxialChamber Primary
def westCensus (D : ℕ) : Prop :=
  ∀ p u, (p,u)∈(run (axial (2*D)) (2*D+2)).live → p.2<2*(D:ℤ) →
    p=((D:ℤ)-1,2*(D:ℤ)-1) ∧ u=((D:ℤ),2*(D:ℤ)-1)
end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace WestCensusFacts
end WestCensusFacts
open WestCensusFacts
open RoomSource.Seed RoomSource.Frontier Primary
private theorem WestCensusFacts.noAxialLate {h t : ℕ} (done : (run (axial h) (2*h)).live=∅) (age : 2*h≤t) :
    (run (axial h) t).live=∅ := by
  apply noReturnOfNoJets done _ t age
  intro n late;simp [axial,axialJets,unoriented,show ¬n≤2*h by omega]
private theorem WestCensusFacts.noObliqueLate {h t : ℕ} (done : (run (oblique h) (2*h)).live=∅) (age : 2*h≤t) :
    (run (oblique h) t).live=∅ := by
  apply noReturnOfNoJets done _ t age
  intro n late;simp [oblique,obJets,unoriented,show ¬n≤2*h by omega]
private theorem WestCensusFacts.midNorthRecord (k K : ℕ) (big : 4≤(2:ℕ)^k) {T : ℕ} {p u : Point}
    (near : 2*2^k+1≤T ∧ T≤2*2^k+2) (right : 1<p.1)
    (smaller : ∀j<k, 2≤(2:ℕ)^j → (run (axial (2^j)) (2*2^j)).live=∅)
    (old : OldNorthPocket K p) (live : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) T).live) :
    T=2*2^k+2 ∧ p=((2:ℤ)^k-1,2*(2:ℤ)^k-1) ∧ u=((2:ℤ)^k,2*(2:ℤ)^k-1) := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  obtain ⟨s,age,large,_,v,vi,rfl⟩:=old
  have ⟨past,w,wh,record⟩:=northCopiedWitness s (by omega) (by omega) age large (by omega) vi right live
  have first:=firstPositiveAge record
  rcases northMidSplit s (k:=k) (by omega) with ⟨whenDone,short,early⟩|central
  · have full:=northMidIntoFull s early (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
    have quiet:=noAxialLate (h:=s.H) (smaller s.h short large) (t:=T-(2*s.r-2)) (by omega)
    rw [quiet] at full;exact False.elim (Finset.notMem_empty _ full)
  · have birth : s.r=2^k := by simp [Seed.r,Seed.H,central.1,central.2.1,central.2.2]
    have tm : T=2*2^k+2 := by omega
    have localT : T-(2*s.r-2)=4 := by omega
    rw [localT] at record
    have pair:=centralMidPair s big central right record
    exact ⟨tm,pair.1,wh ▸ pair.2⟩
private theorem WestCensusFacts.noMidSlant (k K : ℕ) (big : 4≤(2:ℕ)^k) {p u : Point}
    (smaller : ∀j<k, 2≤(2:ℕ)^j → (run (oblique (2^j)) (2*2^j)).live=∅)
    (pocket : SlantPocket K p) (live : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) (2*2^k+2)).live) : False := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  obtain ⟨s,large,_,v,vi,rfl⟩:=pocket
  have range : 6*(2:ℤ)^k≤3*((2*2^k:ℕ):ℤ) := by push_cast;ring_nf;omega
  obtain ⟨past,w,_,record⟩:=slantCopiedWitness s range large (by omega) vi live
  obtain ⟨endT,short⟩:=AxialMidpoint.ordinaryCloses (seedGridU s) (seedGridV s) past
  have room : s.r+s.H≤2^k := by change 2*s.r+2+2*s.H≤2*2^k+2 at endT;omega
  have full:=slantMidIntoFull s room (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
  have quiet:=noObliqueLate (h:=s.H) (smaller s.h short large) (t:=2*2^k+2-2*(s.r+1)) (by omega)
  rw [quiet] at full;exact Finset.notMem_empty _ full
theorem westCensusOfSmaller (k : ℕ) (kp : 2≤k)
    (ax : ∀j<k, 2≤(2:ℕ)^j → (run (axial (2^j)) (2*2^j)).live=∅)
    (ob : ∀j<k, 2≤(2:ℕ)^j → (run (oblique (2^j)) (2*2^j)).live=∅) :
    Horizontal.Straight.westCensus (2^k) := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  have big : 4≤D := Nat.pow_le_pow_right (by decide : 0<2) kp
  intro p u alive below
  change p.2<2*(D:ℤ) at below
  change p=((D:ℤ)-1,2*(D:ℤ)-1) ∧ u=((D:ℤ),2*(D:ℤ)-1)
  have comp:=(Horizontal.ordinaryLower (Horizontal.rearSym (2*D)) (t:=2*D+2) (by omega) below).mp alive
  rw [Horizontal.lowerStraight] at comp
  have minEq : min (Horizontal.looseCap (2*D)) (3*((2*D:ℕ):ℤ))=6*(2:ℤ)^k := by
    simp only [Horizontal.looseCap];push_cast;omega
  rw [←capAtWidth (2*D) _ _ (by omega),minEq] at comp
  have range : 6*(2:ℤ)^k≤3*((2*D:ℕ):ℤ) := by push_cast;omega
  have base : 5<6*(2:ℤ)^k := by omega
  have census (t : ℕ) (now : t≤2*D+2) (p u : Point) (m : (p,u)∈(run (oneSide (2*D) (6*(2:ℤ)^k)) t).live) :=
    twoGasketCensus (2*D) (k+2) _ base range t (by dsimp [D] at now;rw [pow_succ,pow_succ];omega) (by omega) p u m
  rcases census _ (by omega) p u comp with term|⟨east,_,high|front|north|slant⟩
  · obtain ⟨xx,yy,v,old⟩:=terminalParent big below term comp
    rcases census (2*D+1) (by omega) u v old with endp|⟨east,_,top|upper|north|slant⟩
    · obtain ⟨_,_,eq,_⟩:=endp;rw [eq] at xx;norm_num at xx
    · exact False.elim (noNorthTipAtTwo k (by omega) big base xx old (by dsimp [D] at top;push_cast at top;omega))
    · dsimp [level] at upper;omega
    · have impossible:=midNorthRecord k (k+2) big (by omega) east ax north old
      omega
    · obtain ⟨s,wide,_,v,vi,eq⟩:=slant
      rw [←eq] at xx; dsimp [slantPlace,obInside] at vi xx;omega
  · push_cast at high;omega
  · have too:=midSlantAbove k (by omega) comp front;omega
  · simpa only [re] using (midNorthRecord k (k+2) big (by omega) east ax north comp).2
  · exact False.elim (noMidSlant k (k+2) big ob slant comp)
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthLateFacts
end NorthLateFacts
open NorthLateFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NorthWireFacts
end NorthWireFacts
open NorthWireFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NorthEntriesFacts
end NorthEntriesFacts
open NorthEntriesFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
open AcceptedReplay
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber AcceptedReplay
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeMiddleRaysFacts
end WedgeMiddleRaysFacts
open WedgeMiddleRaysFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeMiddleEntryFacts
end WedgeMiddleEntryFacts
open WedgeMiddleEntryFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber AcceptedReplay
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
namespace SectorWidthsFacts
end SectorWidthsFacts
open SectorWidthsFacts
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
namespace ChamberSnapshotsFacts
end ChamberSnapshotsFacts
open ChamberSnapshotsFacts
open RoomSource.Seed RoomSource.Frontier Primary
def evolve (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
  Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
private theorem ChamberSnapshotsFacts.stepTest (g : Finset Edge) (e : Edge) :
    (isDiag e=false ∨ oppDiag e∉g) ↔ ¬(isDiag e=true ∧ oppDiag e∈g) := by
  cases h : isDiag e <;> simp [h]
private def ChamberSnapshotsFacts.transition (jets : ℕ → Finset Edge) (allowed : Point → Bool)
    (n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge × Finset Edge :=
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
theorem scriptState (s : Script) (gate : s.allowsEdge=fun _=>true) (t : ℕ) :
    evolve s.walls s.seeds s.jetsAt s.allowed t=((run s t).edges,(run s t).live) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change transition s.jetsAt s.allowed t (evolve s.walls s.seeds s.jetsAt s.allowed t) = _
    rw [ih]
    simp only [transition,run,advance,accepted,free,offers,arrivals,
      ToothpickGrowth.Room.branches,gate,eq_self,true_and,stepTest]
    rfl
def lip (o : Bool) (h i : ℕ) : Point :=
  if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
def mirror (o : Bool) (h : ℕ) (p : Point) : Point :=
  if o then p.swap else (p.1,2*(h:ℤ)-p.2)
def nozzles (o : Bool) (h t : ℕ) : Finset Edge :=
  if 3≤t ∧ t≤2*h ∧ t%2=o.toNat then
    let p:=lip o h (if o then t-1 else t-2)
    let q:=p+(if o then 1 else 0,if o then -1 else 1)
    {(p,q),(mirror o h p,mirror o h q)}
  else ∅
def rear (o : Bool) (h : ℕ) : Finset Edge :=
  (Finset.range h).biUnion fun i =>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
def crown (o : Bool) (h : ℕ) : Finset Edge :=
  (Finset.range (2*h)).biUnion fun i =>
    let p:=lip o h i; let q:=lip o h (i+1)
    {mkEdge p q,mkEdge (mirror o h p) (mirror o h q)}
private theorem ChamberSnapshotsFacts.nozzlesAx (h t : ℕ) : nozzles false h t=axialJets h t := by
  by_cases fire : 4≤t ∧ t≤2*h ∧ t%2=0
  · have lower : 3≤t ∧ t≤2*h ∧ t%2=0 := by omega
    have pt : lip false h (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
      apply Prod.ext <;> dsimp [lip] <;> omega
    simp only [nozzles,Bool.toNat_false, if_pos lower, Bool.false_eq_true, if_false,
      pt,mirror,axialJets,if_pos fire,Prod.fst_add,Prod.snd_add,add_zero,sub_add_eq_sub_sub]
    <;> congr 2 <;> apply Prod.ext <;> dsimp <;> omega
  · have no : ¬ (3≤t ∧ t≤2*h ∧ t%2=0) := by omega
    simp [nozzles,axialJets,fire,no]
private theorem ChamberSnapshotsFacts.nozzlesOb (h t : ℕ) : nozzles true h t=obJets h t := by
  unfold nozzles obJets
  split <;> simp_all [lip,mirror,obLip,sub_eq_add_neg]
private theorem ChamberSnapshotsFacts.rearAx (h : ℕ) : rear false h=axialRear h := by
  unfold rear axialRear
  apply Finset.biUnion_congr rfl
  intro i _
  simp [sub_eq_add_neg]
private theorem ChamberSnapshotsFacts.rearOb (h : ℕ) : rear true h=obRear h := by
  unfold rear obRear
  apply Finset.biUnion_congr rfl
  intro i _
  simp
open ToothpickGrowth.Room.Frozen.AxialChamber.WestCensusFacts (noAxialLate noObliqueLate)
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open RoomSource.Seed RoomSource.Frontier Primary
open ToothpickGrowth.Room.Frozen.ChamberSnapshots.ChamberSnapshotsFacts (nozzlesAx nozzlesOb rearAx rearOb)
def masked (o : Bool) (h : ℕ) (P : Point → Bool) (t : ℕ) :=
  (evolve (rear o h ∪ crown o h) ∅
    (fun n=>((nozzles o h n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P t).2
theorem maskedAx (h : ℕ) (P : Point → Bool) (t : ℕ) :
    masked false h P t = (run (withCuts (axial h).walls (axialJets h) P) t).live := by
  let s := withCuts (rear false h ∪ crown false h) (nozzles false h) P
  have same : masked false h P t = (run s t).live :=
    congrArg Prod.snd (scriptState s rfl t)
  have source : s = withCuts (axial h).walls (axialJets h) P := by
    dsimp only [s]
    rw [rearAx, show nozzles false h = axialJets h from funext (nozzlesAx h)]
    rfl
  rwa [source] at same
theorem maskedOb (h : ℕ) (P : Point → Bool) (t : ℕ) :
    masked true h P t = (run (withCuts (oblique h).walls (obJets h) P) t).live := by
  let s := withCuts (rear true h ∪ crown true h) (nozzles true h) P
  have same : masked true h P t = (run s t).live :=
    congrArg Prod.snd (scriptState s rfl t)
  have source : s = withCuts (oblique h).walls (obJets h) P := by
    dsimp only [s]
    rw [rearOb, show nozzles true h = obJets h from funext (nozzlesOb h)]
    rfl
  rwa [source] at same
theorem maskedAll (o : Bool) (h t : ℕ) :
    masked o h (fun _=>true) t=(run (if o then oblique h else axial h) t).live := by
  cases o
  · rw [maskedAx]; simp [withCuts,axial,unoriented]
  · rw [maskedOb]; simp [withCuts,oblique,unoriented]
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
end Chamber1

namespace Corner
open RoomSource.Seed RoomSource.Frontier
open Chamber1.ToothpickGrowth.Room Chamber1.ToothpickGrowth.Room.Frozen
open Chamber1.ToothpickGrowth.Room.Frozen.AxialChamber
open Finset


def box (d : ℕ) := oneSide (2*d) (6*(d:ℤ))
def snap (d t : ℕ) := run (box d) (2*d+t)
def fresh (d t : ℕ) := accepted (box d) (2*d+t+1) (snap d t)

def pin (d i : ℕ) : Point := ((d:ℤ)+1+i,2*(d:ℤ)-2-i)
def fromPin (i : ℕ) : Point := if i%2=0 then (0,1) else (1,0)
def rising (d i : ℕ) : Point := pin d i + (1,1)
def elbow (d : ℕ) : Point := ((d:ℤ),2*(d:ℤ)-1)

set_option maxHeartbeats 2000000 in
lemma pinClock {d i j : ℕ} (row : i+j+1=d) :
    nodeClock i j=2*d ∧ pupil i j=pin d i := by
  constructor
  · unfold nodeClock; omega
  · apply Prod.ext <;> dsimp [pupil,slantNode,pin] <;> omega

set_option maxHeartbeats 2000000 in
lemma allRow {i j k : ℕ} (row : i+j+1=2^k) : Primary.cell i j≠0 := by
  have cast : ((2^k:ℕ):ℤ)=(2:ℤ)^k := by norm_cast
  change pascal (i+j) ((i:ℤ)-j)≠0
  rw [show i+j=2^k-1 by omega,fullPascal,if_pos]
  · exact one_ne_zero
  · unfold supported
    rw [←cast]
    omega

set_option maxHeartbeats 2000000 in
lemma prevRow {i j k : ℕ} (row : i+j+2=2^k) (even : i%2=0) :
    Primary.cell i j≠0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by rintro h; simp [h] at row : k≠0)
  rw [pow_succ] at row
  have ei : i=2*(i/2) := by omega
  have ej : j=2*(j/2) := by omega
  rw [ei,ej,Primary.evenEven]
  exact allRow (k:=k) (by omega)

set_option maxHeartbeats 2000000 in
lemma pinLive {d k : ℕ} (pow : d=2^k) (i : ℕ) (hi : i+2≤d) :
    (pin d i,pin d i-fromPin i)∈(snap d 0).live := by
  let j:=d-1-i
  have jp : 0<j := by omega
  have row : i+j+1=d := by omega
  obtain ⟨time,loc⟩:=pinClock row
  have src : (fromPin i=(1,0) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (fromPin i=(0,1) ∧ Primary.cell i (j-1)≠0) := by
    by_cases ev : i%2=0
    · exact Or.inr ⟨if_pos ev,prevRow (k:=k) (by omega) ev⟩
    · exact Or.inl ⟨if_neg ev,by omega,prevRow (k:=k) (by omega) (by omega)⟩
  have live:=slantEvenFrom (h:=2*d) (c:=6*(d:ℤ)) jp (by omega)
    (by rw [loc]; dsimp [pin]; omega) (allRow (row.trans pow)) (fromPin i) src
  rw [time,loc] at live
  exact live

set_option maxHeartbeats 2000000 in
lemma liveUnique {s : Script} (empty : s.seeds=∅) {t : ℕ} {p u v : Point}
    (a : (p,u)∈(run s t).live) (b : (p,v)∈(run s t).live) : u=v := by
  cases t with
  | zero => simp [run,initial,empty] at a
  | succ t => exact uniqueOrigin a b

set_option maxHeartbeats 2000000 in
lemma topPin {d k : ℕ} (pow : d=2^k) (large : 4≤d) {p u : Point}
    (live : (p,u)∈(snap d 0).live) (right : 1<p.1)
    (top : p.2=2*(d:ℤ)-2) : p=pin d 0 := by
  have bound:=(allTips (2*d) (6*(d:ℤ)) (2*d) _ _ live).1.1
  let n:=d-2
  have eq : n+2=d := by omega
  have time : 4+2*n=2*d := by omega
  have value:=northSigned (h:=2*d) (c:=6*(d:ℤ)) (by omega) (by omega) n
    (by omega) p.1 right (by omega)
  have hot : northSite (2*d) p.1∈points (run (oneSide (2*d) (6*(d:ℤ))) (2*d)) := by
    have e : northSite (2*d) p.1=p := by apply Prod.ext <;> dsimp [northSite] <;> omega
    rw [e]; exact point_mem.mpr ⟨u,live⟩
  rw [time,eq,northBit,if_pos hot] at value
  rw [pow] at value
  have x:=dyadicBit (k:=k) (x:=p.1-1) (value.symm.trans_ne one_ne_zero)
  have cast : (d:ℤ)=(2:ℤ)^k := by simp [pow]
  apply Prod.ext <;> dsimp [pin] <;> omega


def Visible (d : ℕ) : Prop :=
  ∀ p u : Point, (p,u)∈(snap d 0).live →
    Terminal (2*d) p u ∨ (1<p.1 ∧ (p.2=2*(d:ℤ)-2 ∨ p.1+p.2=level (2*d)))

def Census (d : ℕ) : Prop :=
  ∀ p u : Point, (p,u)∈(snap d 0).live →
    Terminal (2*d) p u ∨ ∃ i : ℕ, i+2≤d ∧ p=pin d i ∧ u=pin d i-fromPin i

set_option maxHeartbeats 2000000 in
lemma census {d k : ℕ} (pow : d=2^k) (large : 4≤d) (vis : Visible d) : Census d := by
  intro p u live
  rcases vis p u live with back|⟨right,row⟩
  · exact Or.inl back
  right
  have whereAt : ∃ i : ℕ, i+2≤d ∧ p=pin d i := by
    rcases row with top|side
    · exact ⟨0,by omega,topPin pow large live right top⟩
    · obtain ⟨i,j,jp,tm,loc,_⟩:=slantAddress (r:=d) (h:=2*d) (c:=6*(d:ℤ)) (by omega) side live
      have eq : i+j+1=d := by unfold nodeClock at tm; omega
      exact ⟨i,by omega,loc.symm.trans (pinClock eq).2⟩
  obtain ⟨i,hi,rfl⟩:=whereAt
  exact ⟨i,hi,rfl,liveUnique (s:=box d) (t:=2*d) rfl live (pinLive pow i hi)⟩

set_option maxHeartbeats 2000000 in
lemma snapNext (d t : ℕ) : (snap d (t+1)).edges=(snap d t).edges∪fresh d t := rfl
set_option maxHeartbeats 2000000 in
lemma liveNext (d t : ℕ) :
    (snap d (t+1)).live=arrivals (box d) (snap d t).edges (fresh d t) := rfl
set_option maxHeartbeats 2000000 in
lemma freeHere (d t : ℕ) : fresh d t=free (box d) (2*d+t+1) (snap d t) :=
  accepted_eq_free (2*d) (6*(d:ℤ)) (2*d+t)
set_option maxHeartbeats 2000000 in
lemma oldLive {d t : ℕ} {p u : Point} (live : (p,u)∈(snap d t).live) :
    p∈vertices (snap d t).edges :=
  liveOld (s:=box d) (t:=2*d+t) rfl live

set_option maxHeartbeats 2000000 in
lemma nearEdge {p q : Point} {A : Finset Edge} (he : mkEdge p q∈A) :
    q∈neighbors A p := by
  apply (neighbor_iff ..).mpr
  refine ⟨_,he,?_⟩
  rcases mk_cases p q with eq|eq <;> simp [eq]

set_option maxHeartbeats 2000000 in
lemma liveNew {s : Script} (empty : s.seeds=∅) {t : ℕ} {p u q : Point}
    (live : (p,u)∈(run s t).live) (other : q≠u) : mkEdge p q∉(run s t).edges := by
  cases t with
  | zero => simp [run,initial,empty] at live
  | succ t =>
    intro he
    obtain ⟨vac,_,one,near⟩:=memArrivals.mp live
    rcases Finset.mem_union.mp he with old|new
    · exact vac (bothVertices old).1
    have freshNear:=nearEdge new
    obtain ⟨z,eq⟩:=Finset.card_eq_one.mp one
    rw [eq,Finset.mem_singleton] at near freshNear
    exact other (freshNear.trans near.symm)

set_option maxHeartbeats 2000000 in
lemma admitted {d t : ℕ} {p u q : Point} (live : (p,u)∈(snap d t).live)
    (offer : mkEdge p q∈branches p u) (other : q≠u)
    (clear : isDiag (mkEdge p q)=true → oppDiag (mkEdge p q)∉(snap d t).edges) :
    mkEdge p q∈fresh d t := by
  rw [freeHere]
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),live,offer⟩),
    rfl,liveNew (s:=box d) (t:=2*d+t) rfl live other,fun h => clear h.1 h.2⟩

set_option maxHeartbeats 2000000 in
lemma deadBack {d : ℕ} {p u : Point} (live : (p,u)∈(snap d 0).live)
    (term : Terminal (2*d) p u) {e : Edge} (birth : e∈branches p u) (fire : e∈fresh d 0) :
    False := by
  obtain ⟨i,hi,rfl,x⟩:=term
  have dir:=(allTips (2*d) (6*(d:ℤ)) (2*d) _ _ live).2
  rw [heading,if_pos (by omega)] at dir
  have y : u.2=2*(i:ℤ)+1 := by dsimp at dir; omega
  have blocked:= (Finset.mem_filter.mp (Finset.mem_filter.mp fire).1).2.2.2
  have ends (a : Point) (either : a=(1,2*(i:ℤ)+1-1) ∨ a=(1,2*(i:ℤ)+1+1)) :
      mkEdge (0,2*(i:ℤ)+1) a∈(snap d 0).edges := by
    apply wallsRemain (box d) (2*d)
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩
    rcases either with rfl|rfl <;> simp
  simp [branches,branchDirs,x,y] at birth
  rcases birth with rfl|rfl <;> apply blocked <;>
    constructor
  all_goals first | (rw [diag_mk]; simp <;> omega) | (rw [opp_mk,mk_swap]; apply ends; simp <;> omega)

/-- An oriented description of a given tick. The stored history is undirected. -/
structure Batch (d t : ℕ) (R : Point → Point → Prop) : Prop where
  linked : ∀ e, e∈fresh d t ↔ ∃ x y, R x y ∧ e=mkEdge x y
  known : ∀ {x y}, R x y → x∈vertices (snap d t).edges

set_option maxHeartbeats 2000000 in
lemma Batch.star {d t : ℕ} {R : Point → Point → Prop} (h : Batch d t R)
    {p : Point} (new : p∉vertices (snap d t).edges) (u : Point) :
    u∈neighbors (fresh d t) p ↔ R u p := by
  constructor
  · intro near
    obtain ⟨e,he,ends⟩:=(neighbor_iff ..).mp near
    obtain ⟨x,y,a,rfl⟩:=(h.linked e).mp he
    have old := h.known a
    rcases mk_cases x y with eq|eq <;> rw [eq] at ends <;> dsimp at ends <;>
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact a | exact (new old).elim
  · intro path
    apply nearEdge
    exact (h.linked _).mpr ⟨u,p,path,mk_swap _ _⟩

set_option maxHeartbeats 2000000 in
lemma Batch.live {d t : ℕ} {R : Point → Point → Prop} (h : Batch d t R)
    {p u : Point} : (p,u)∈(snap d (t+1)).live ↔
    p∉vertices (snap d t).edges ∧ p.1+p.2<6*(d:ℤ) ∧ R u p ∧ ∀ v, R v p → v=u := by
  rw [liveNext,memArrivals]
  have mask : (box d).allowed p=true ↔ p.1+p.2<6*(d:ℤ) := by
    simp only [box,oneSide,insideCap,decide_eq_true_eq]
  rw [mask]
  constructor
  · rintro ⟨new,cut,one,near⟩
    refine ⟨new,cut,(h.star new u).mp near,?_⟩
    intro v b
    have m := (h.star new v).mpr b
    obtain ⟨w,eq⟩:=Finset.card_eq_one.mp one
    rw [eq,mem_singleton] at near m
    exact m.trans near.symm
  · rintro ⟨new,cut,here,unique⟩
    refine ⟨new,cut,Finset.card_eq_one.mpr ⟨u,?_⟩,(h.star new _).mpr here⟩
    ext v
    rw [h.star new,mem_singleton]
    exact ⟨unique _,by rintro rfl; exact here⟩

set_option maxHeartbeats 2000000 in
lemma Batch.oldOr {d t : ℕ} {R : Point → Point → Prop} (h : Batch d t R)
    {p : Point} (mem : p∈vertices (snap d (t+1)).edges) :
    p∈vertices (snap d t).edges ∨ ∃ u, R u p := by
  by_cases old : p∈vertices (snap d t).edges
  · exact Or.inl old
  obtain ⟨u,near⟩:=(vertex_iff ..).mp mem
  obtain ⟨e,he,ends⟩:=(neighbor_iff ..).mp near
  rw [snapNext,mem_union] at he
  rcases he with prior|new
  · exact (old ((vertex_iff ..).mpr ⟨u,(neighbor_iff ..).mpr ⟨e,prior,ends⟩⟩)).elim
  · exact Or.inr ⟨u,(h.star old u).mp ((neighbor_iff ..).mpr ⟨e,new,ends⟩)⟩

set_option maxHeartbeats 2000000 in
lemma jag {d t : ℕ} {p u : Point} (live : (p,u)∈(snap d t).live) {q : Point}
    (turn : mkEdge p q∈branches p u)
    (source : p.1≠q.1 ∨ p.2≠q.2)
    (notOld : p.1≠u.1 ∧ q.1=p.1 ∨ p.2≠u.2 ∧ q.2=p.2) :
    mkEdge p q∈fresh d t := by
  apply admitted live turn
  · rintro rfl; omega
  · rw [diag_mk]
    simp only [Bool.and_eq_true,bne_iff_ne]
    intro dia; omega

set_option maxHeartbeats 2000000 in
lemma branchOr {p u q r : Point} (orient : branches p u={mkEdge p q,mkEdge p r})
    {e : Edge} : e ∈ branches p u ↔ e=mkEdge p q ∨ e=mkEdge p r := by
  rw [orient,mem_insert,mem_singleton]

set_option maxHeartbeats 2000000 in
lemma onFront {d t : ℕ} {p q : Point} (he : mkEdge p q∈(snap d t).edges) :
    (p.1≤1 ∧ q.1≤1) ∨ (onLip p ∧ onLip q) ∨
      (siteBound (2*d+t) p ∧ siteBound (2*d+t) q) := oldSegment he

set_option maxHeartbeats 2000000 in
lemma offerCases {d t : ℕ} {e : Edge} (fire : e∈fresh d t) :
    (∃ p u, (p,u)∈(snap d t).live ∧ e∈branches p u) ∨
    e∈oneJet (2*d) (2*d+t+1) (6*(d:ℤ)) := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp fire).1).1
  rcases mem_union.mp raw with candidate|jet
  · obtain ⟨⟨p,u⟩,live,b⟩:=mem_biUnion.mp candidate
    exact Or.inl ⟨p,u,live,b⟩
  · exact Or.inr jet

set_option maxHeartbeats 2000000 in
lemma jetOK {d t : ℕ} (age : 4≤2*d+t+1) (stop : 2*d+t+1≤2*(2*d))
    (even : (2*d+t+1)%2=0) (cut : (2*(d:ℤ)+t)+((2*(d:ℤ)+t+1)/2-1)<6*d) :
    let p : Point := (2*(d:ℤ)+t,(2*(d:ℤ)+t+1)/2-1)
    let q : Point := (p.1,p.2+1)
    oneJet (2*d) (2*d+t+1) (6*(d:ℤ))={mkEdge p q} ∧
      mkEdge p q∈fresh d t ∧ p∈vertices (snap d t).edges := by
  let p : Point := (2*(d:ℤ)+t,(2*(d:ℤ)+t+1)/2-1)
  let q : Point := (p.1,p.2+1)
  have jet : oneJet (2*d) (2*d+t+1) (6*(d:ℤ))={mkEdge p q} := by
    unfold oneJet
    rw [if_pos ⟨age,stop,even,by omega⟩]
    simp [p,q]
  have old : p∈vertices (snap d t).edges := by
    have w:=jetSource (h:=2*d) (c:=6*(d:ℤ)) age stop
    have ip : (((2*d+t+1:ℕ):ℤ)-1,((2*d+t+1:ℕ):ℤ)/2-1)=p := by
      apply Prod.ext <;> dsimp [p] <;> omega
    rw [ip] at w
    obtain ⟨e,he,atP⟩:=mem_biUnion.mp w
    exact mem_biUnion.mpr ⟨e,wallsRemain (box d) (2*d+t) he,atP⟩
  refine ⟨jet,?_,old⟩
  rw [freeHere]
  apply mem_filter.mpr
  refine ⟨mem_union_right _ ?_,rfl,?_,?_⟩
  · change mkEdge p q∈oneJet (2*d) (2*d+t+1) (6*(d:ℤ))
    rw [jet]; simp
  · intro h
    have b:=onFront h
    dsimp [onLip,siteBound,p,q] at b
    omega
  · simp [diag_mk,q]

def sweep (d i : ℕ) : Point :=
  pin d i + (if i%2=0 then (-1,1) else (1,-1))

def Flight (d : ℕ) (p q : Point) : Prop :=
  ∃ i : ℕ, i+2≤d ∧ p=pin d i ∧ (q=rising d i ∨ q=sweep d i)

set_option maxHeartbeats 2000000 in
lemma fanOne (d i : ℕ) :
    branches (pin d i) (pin d i-fromPin i)=
      {mkEdge (pin d i) (rising d i),mkEdge (pin d i) (sweep d i)} := by
  by_cases even : i%2=0
  · simp [branches,branchDirs,fromPin,sweep,rising,even] <;> rfl
  · simp [branches,branchDirs,fromPin,sweep,rising,even] <;> rfl

set_option maxHeartbeats 2000000 in
lemma flight {d k : ℕ} (pow : d=2^k) (large : 4≤d) (front : Census d) :
    Batch d 0 (Flight d) := by
  constructor
  · intro e
    constructor
    · intro born
      rcases offerCases born with ⟨p,u,live,b⟩|shot
      · rcases front p u live with back|⟨i,hi,rfl,rfl⟩
        · exact (deadBack live back b born).elim
        · rcases (branchOr (fanOne d i)).mp b with eq|eq
          · exact ⟨_,_,⟨i,hi,rfl,Or.inl rfl⟩,eq⟩
          · exact ⟨_,_,⟨i,hi,rfl,Or.inr rfl⟩,eq⟩
      · rw [oneJet,if_neg (by omega)] at shot
        exact (Finset.notMem_empty _ shot).elim
    · rintro ⟨p,q,⟨i,hi,rfl,either⟩,rfl⟩
      have turn : mkEdge (pin d i) q∈branches (pin d i) (pin d i-fromPin i) := by
        rw [fanOne]
        rcases either with rfl|rfl <;> simp
      apply admitted (pinLive pow i hi) turn
      · intro same
        have h:=congrArg Prod.fst same
        have g:=congrArg Prod.snd same
        rcases either with rfl|rfl <;> by_cases ev : i%2=0 <;>
          simp [fromPin,rising,sweep,ev] at h g <;> omega
      · intro _ hit
        rw [opp_mk] at hit
        have b:=onFront hit
        rcases either with rfl|rfl <;> by_cases ev : i%2=0 <;>
          simp [pin,rising,sweep,ev,onLip,siteBound] at b <;> omega
  · rintro x y ⟨i,hi,rfl,_⟩
    exact oldLive (pinLive pow i hi)

set_option maxHeartbeats 2000000 in
lemma sweepZero (d : ℕ) : sweep d 0=elbow d := by
  apply Prod.ext <;> simp [sweep,pin,elbow] <;> omega

set_option maxHeartbeats 2000000 in
lemma sweepEarlier {d k i : ℕ} (pow : d=2^k) (large : 4≤d)
    (hi : i+2≤d) (nz : i≠0) : sweep d i∈vertices (snap d 0).edges := by
  have even : d%2=0 := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by rintro h; simp [h] at pow; omega : k≠0)
    rw [pow_succ] at pow; omega
  by_cases ev : i%2=0
  · have e : sweep d i=pin d (i-1) := by
      apply Prod.ext <;> simp [pin,sweep,ev] <;> omega
    rw [e]; exact oldLive (pinLive pow _ (by omega))
  · have e : sweep d i=pin d (i+1) := by
      apply Prod.ext <;> simp [pin,sweep,ev] <;> omega
    rw [e]; exact oldLive (pinLive pow _ (by omega))

set_option maxHeartbeats 2000000 in
lemma risingRecord {d k i : ℕ} (pow : d=2^k) (hi : i+2≤d) :
    (rising d i,pin d i)∈(snap d 1).live := by
  let j:=d-1-i
  have row : i+j+1=d := by omega
  obtain ⟨time,loc⟩:=pinClock row
  have a:=slantOddRecord (h:=2*d) (c:=6*(d:ℤ)) (i:=i) (j:=j) (by omega)
    (by omega) (by rw [loc]; dsimp [pin]; omega) (allRow (row.trans pow))
  rw [time,loc] at a
  exact a

set_option maxHeartbeats 2000000 in
lemma elbowRecord {d : ℕ} (large : 4≤d) (h : Batch d 0 (Flight d)) :
    (elbow d,pin d 0)∈(snap d 1).live := by
  apply h.live.mpr
  refine ⟨?_,?_,⟨0,by omega,rfl,Or.inr (sweepZero d).symm⟩,?_⟩
  · apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d) <;> dsimp [elbow] <;> omega
  · dsimp [elbow]; omega
  · rintro v ⟨i,hi,rfl,either⟩
    have e : i=0 := by
      rcases either with eq|eq <;> have x:=congrArg Prod.fst eq <;>
        by_cases ev : i%2=0 <;> simp [elbow,rising,sweep,pin,ev] at x <;> omega
    rw [e]

set_option maxHeartbeats 2000000 in
lemma liveOne {d k : ℕ} (pow : d=2^k) (large : 4≤d) (h : Batch d 0 (Flight d))
    {p u : Point} (live : (p,u)∈(snap d 1).live) :
    (p=elbow d ∧ u=pin d 0) ∨ ∃ i : ℕ, i+2≤d ∧ p=rising d i ∧ u=pin d i := by
  obtain ⟨new,_,⟨i,hi,rfl,rfl|rfl⟩,_⟩:=h.live.mp live
  · exact Or.inr ⟨i,hi,rfl,rfl⟩
  · by_cases zero : i=0
    · subst i
      exact Or.inl ⟨sweepZero d,rfl⟩
    · exact (new (sweepEarlier pow large hi zero)).elim

def spur (d i : ℕ) := mkEdge (pin d i) (rising d i)
def chord (d a : ℕ) := mkEdge (pin d (2*a)) (sweep d (2*a))

set_option maxHeartbeats 2000000 in
lemma evenPow {d k : ℕ} (pow : d=2^k) (large : 4≤d) : d%2=0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by rintro h; simp [h] at pow; omega : k≠0)
  rw [pow_succ] at pow; omega

set_option maxHeartbeats 2000000 in
lemma chordAt {d i : ℕ} (even : d%2=0) (hi : i+2≤d) :
    mkEdge (pin d i) (sweep d i)∈(range (d/2)).image (chord d) := by
  by_cases e : i%2=0
  · refine mem_image.mpr ⟨i/2,mem_range.mpr (by omega),?_⟩
    unfold chord
    rw [show 2*(i/2)=i by omega]
  · refine mem_image.mpr ⟨(i+1)/2,mem_range.mpr (by omega),?_⟩
    have even' : (i+1)%2=0 := by omega
    have a : sweep d i=pin d (i+1) := by
      apply Prod.ext <;> simp [pin,sweep,e] <;> omega
    have b : sweep d (i+1)=pin d i := by
      apply Prod.ext <;> simp [pin,sweep,even'] <;> omega
    unfold chord
    rw [show 2*((i+1)/2)=i+1 by omega,b,a,mk_swap]

set_option maxHeartbeats 2000000 in
lemma flightSet {d : ℕ} (even : d%2=0) (f : Batch d 0 (Flight d)) :
    fresh d 0=(range (d-1)).image (spur d) ∪ (range (d/2)).image (chord d) := by
  ext e
  rw [f.linked,mem_union]
  constructor
  · rintro ⟨p,q,⟨i,hi,rfl,rfl|rfl⟩,rfl⟩
    · exact Or.inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    · exact Or.inr (chordAt even hi)
  · rintro (a|b)
    · obtain ⟨i,m,rfl⟩:=mem_image.mp a
      have hi:=mem_range.mp m
      exact ⟨_,_,⟨i,by omega,rfl,Or.inl rfl⟩,rfl⟩
    · obtain ⟨i,m,rfl⟩:=mem_image.mp b
      have hi:=mem_range.mp m
      exact ⟨_,_,⟨2*i,by omega,rfl,Or.inr rfl⟩,rfl⟩

set_option maxHeartbeats 2000000 in
lemma spurInjective (d : ℕ) : Function.Injective (spur d) := by
  intro i j eq
  rcases in_mk_edge eq with ⟨l,r⟩|⟨l,r⟩ <;>
    have x:=congrArg Prod.fst l <;> have y:=congrArg Prod.fst r <;>
    simp [pin,rising] at x y <;> omega

set_option maxHeartbeats 2000000 in
lemma chordInjective (d : ℕ) : Function.Injective (chord d) := by
  intro i j eq
  rcases in_mk_edge eq with ⟨l,r⟩|⟨l,r⟩ <;>
    have x:=congrArg Prod.fst l <;> have y:=congrArg Prod.fst r <;>
    simp [pin,sweep] at x y <;> omega

set_option maxHeartbeats 2000000 in
lemma spurNeChord (d i j : ℕ) : spur d i≠chord d j := by
  intro eq
  rcases in_mk_edge eq with ⟨l,r⟩|⟨l,r⟩ <;>
    have x:=congrArg Prod.fst l <;> have y:=congrArg Prod.fst r <;>
    have z:=congrArg Prod.snd l <;> have w:=congrArg Prod.snd r <;>
    simp [pin,rising,sweep] at x y z w <;> omega

set_option maxHeartbeats 2000000 in
lemma separated {α β γ : Type} [DecidableEq γ] {A : Finset α} {B : Finset β}
    {f : α→γ} {g : β→γ} (never : ∀ x y, f x≠g y) :
    Disjoint (A.image f) (B.image g) := by
  apply Finset.disjoint_left.mpr
  intro e l r
  obtain ⟨x,_,rfl⟩:=mem_image.mp l
  obtain ⟨y,_,eq⟩:=mem_image.mp r
  exact never x y eq.symm

set_option maxHeartbeats 2000000 in
lemma countOne {d : ℕ} (even : d%2=0) (large : 4≤d) (f : Batch d 0 (Flight d)) :
    (fresh d 0).card+1=3*(d/2) := by
  rw [flightSet even f,Finset.card_union_of_disjoint (separated (spurNeChord d)),
    Finset.card_image_of_injective _ (spurInjective d),
    Finset.card_image_of_injective _ (chordInjective d),card_range,card_range]
  omega

def upperA (d : ℕ) : Point := ((d:ℤ),2*(d:ℤ))
def outerW (d : ℕ) : Point := ((d:ℤ)-1,2*(d:ℤ)-1)
def crest (d i : ℕ) : Point := ((d:ℤ)+2+i,2*(d:ℤ)-i)
def jetBase (d : ℕ) : Point := (2*(d:ℤ)+1,d)
def upperB (d : ℕ) := crest d 0

def Crossing (d : ℕ) (p q : Point) : Prop :=
  (p=elbow d ∧ (q=upperA d ∨ q=outerW d)) ∨
  (p=jetBase d ∧ q=crest d (d-1)) ∨
  ∃ i : ℕ, i+2≤d ∧ p=rising d i ∧ (q=crest d i ∨ q=crest d (i+1))

set_option maxHeartbeats 2000000 in
lemma fanElbow (d : ℕ) :
    branches (elbow d) (pin d 0) =
      {mkEdge (elbow d) (upperA d),mkEdge (elbow d) (outerW d)} := by
  have a : (elbow d).1-(pin d 0).1= -1 := by dsimp [elbow,pin]; omega
  have b : (elbow d).2-(pin d 0).2=1 := by dsimp [elbow,pin]; omega
  have c : ((elbow d).1+ -1,(elbow d).2)=outerW d := rfl
  have e : ((elbow d).1,(elbow d).2+1)=upperA d := by
    apply Prod.ext <;> dsimp [elbow,upperA] <;> omega
  simp [branches,a,b,branchDirs,c,e]
  ext z; simp [or_comm]

set_option maxHeartbeats 2000000 in
lemma fanRising (d i : ℕ) :
    branches (rising d i) (pin d i) =
      {mkEdge (rising d i) (crest d i),mkEdge (rising d i) (crest d (i+1))} := by
  have a : (rising d i).1-(pin d i).1=1 := by dsimp [rising]; omega
  have b : (rising d i).2-(pin d i).2=1 := by dsimp [rising]; omega
  have c : ((rising d i).1+1,(rising d i).2)=crest d (i+1) := by
    apply Prod.ext <;> dsimp [rising,pin,crest] <;> omega
  have e : ((rising d i).1,(rising d i).2+1)=crest d i := by
    apply Prod.ext <;> dsimp [rising,pin,crest] <;> omega
  simp [branches,a,b,branchDirs,c,e]
  ext z; simp [or_comm]

set_option maxHeartbeats 2000000 in
lemma jetTwo {d : ℕ} (large : 4≤d) :
    oneJet (2*d) (2*d+1+1) (6*(d:ℤ))={mkEdge (jetBase d) (crest d (d-1))} ∧
      mkEdge (jetBase d) (crest d (d-1))∈fresh d 1 ∧
      jetBase d∈vertices (snap d 1).edges := by
  have h:=jetOK (d:=d) (t:=1) (by omega) (by omega) (by omega) (by omega)
  have x : (2*(d:ℤ)+(1:ℕ),(2*(d:ℤ)+(1:ℕ)+1)/2-1)=jetBase d := by
    apply Prod.ext <;> dsimp [jetBase] <;> omega
  have y : ((jetBase d).1,(jetBase d).2+1)=crest d (d-1) := by
    apply Prod.ext <;> dsimp [jetBase,crest] <;> omega
  dsimp only at h
  rw [←y,←x]
  exact h

set_option maxHeartbeats 2000000 in
lemma crossing {d k : ℕ} (pow : d=2^k) (large : 4≤d) (h : Batch d 0 (Flight d)) :
    Batch d 1 (Crossing d) := by
  obtain ⟨jet,inside,old⟩:=jetTwo large
  constructor
  · intro e
    constructor
    · intro born
      rcases offerCases born with ⟨p,u,live,b⟩|shot
      · rcases liveOne pow large h live with ⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
        · rcases (branchOr (fanElbow d)).mp b with eq|eq
          · exact ⟨_,_,Or.inl ⟨rfl,Or.inl rfl⟩,eq⟩
          · exact ⟨_,_,Or.inl ⟨rfl,Or.inr rfl⟩,eq⟩
        · rcases (branchOr (fanRising d i)).mp b with eq|eq
          · exact ⟨_,_,Or.inr (Or.inr ⟨i,hi,rfl,Or.inl rfl⟩),eq⟩
          · exact ⟨_,_,Or.inr (Or.inr ⟨i,hi,rfl,Or.inr rfl⟩),eq⟩
      · rw [jet,mem_singleton] at shot
        exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),shot⟩
    · rintro ⟨p,q,path,rfl⟩
      rcases path with ⟨rfl,fork⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,fork⟩
      · apply jag (elbowRecord large h)
        · rw [fanElbow]
          rcases fork with rfl|rfl <;> simp
        all_goals rcases fork with rfl|rfl <;> dsimp [elbow,pin,upperA,outerW] <;> omega
      · exact inside
      · apply jag (risingRecord pow hi)
        · rw [fanRising]
          rcases fork with rfl|rfl <;> simp
        all_goals rcases fork with rfl|rfl <;> dsimp [rising,pin,crest] <;> omega
  · rintro x y (⟨rfl,_⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,_⟩)
    · exact oldLive (elbowRecord large h)
    · exact old
    · exact oldLive (risingRecord pow hi)

def climb (d i : ℕ) := mkEdge (rising d i) (crest d i)
def stepRight (d i : ℕ) := mkEdge (rising d i) (crest d (i+1))
def elbowA (d : ℕ) := mkEdge (elbow d) (upperA d)
def elbowW (d : ℕ) := mkEdge (elbow d) (outerW d)
def jetSecond (d : ℕ) := mkEdge (jetBase d) (crest d (d-1))
def remainder (d : ℕ) : Finset Edge := {elbowA d,elbowW d,jetSecond d}

set_option maxHeartbeats 2000000 in
lemma crossingSet {d : ℕ} (f : Batch d 1 (Crossing d)) :
    fresh d 1=(range (d-1)).image (climb d) ∪ (range (d-1)).image (stepRight d) ∪
      remainder d := by
  ext e
  rw [f.linked,mem_union,mem_union]
  constructor
  · rintro ⟨p,q,path,rfl⟩
    rcases path with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,rfl|rfl⟩
    · right; simp [remainder,elbowA]
    · right; simp [remainder,elbowW]
    · right; simp [remainder,jetSecond]
    · exact Or.inl (Or.inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩))
    · exact Or.inl (Or.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩))
  · rintro ((a|b)|c)
    · obtain ⟨i,m,rfl⟩:=mem_image.mp a
      have hi:=mem_range.mp m
      exact ⟨_,_,Or.inr (Or.inr ⟨i,by omega,rfl,Or.inl rfl⟩),rfl⟩
    · obtain ⟨i,m,rfl⟩:=mem_image.mp b
      have hi:=mem_range.mp m
      exact ⟨_,_,Or.inr (Or.inr ⟨i,by omega,rfl,Or.inr rfl⟩),rfl⟩
    · simp only [remainder,mem_insert,mem_singleton] at c
      rcases c with rfl|rfl|rfl
      · exact ⟨_,_,Or.inl ⟨rfl,Or.inl rfl⟩,rfl⟩
      · exact ⟨_,_,Or.inl ⟨rfl,Or.inr rfl⟩,rfl⟩
      · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),rfl⟩

set_option maxHeartbeats 2000000 in
lemma climbInjective (d : ℕ) : Function.Injective (climb d) := by
  intro i j eq
  have h:=in_mk_edge eq
  simp [rising,pin,crest,Prod.ext_iff] at h
  omega

set_option maxHeartbeats 2000000 in
lemma stepRightInjective (d : ℕ) : Function.Injective (stepRight d) := by
  intro i j eq
  have h:=in_mk_edge eq
  simp [rising,pin,crest,Prod.ext_iff] at h
  omega

set_option maxHeartbeats 2000000 in
lemma climbNeStep (d i j : ℕ) : climb d i≠stepRight d j := by
  intro eq
  have h:=in_mk_edge eq
  simp [rising,pin,crest,Prod.ext_iff] at h
  omega

set_option maxHeartbeats 2000000 in
lemma remainderCard {d : ℕ} (large : 4≤d) : (remainder d).card=3 := by
  have a : elbowA d≠elbowW d := by
    intro eq
    have h:=in_mk_edge eq
    simp [elbow,upperA,outerW,Prod.ext_iff] at h <;> omega
  have b : elbowA d≠jetSecond d := by
    intro eq
    have h:=in_mk_edge eq
    simp [elbow,upperA,jetBase,crest,Prod.ext_iff] at h <;> omega
  have c : elbowW d≠jetSecond d := by
    intro eq
    have h:=in_mk_edge eq
    simp [elbow,outerW,jetBase,crest,Prod.ext_iff] at h <;> omega
  simp [remainder,a,b,c]

set_option maxHeartbeats 2000000 in
lemma remainderDisjoint {d : ℕ} (large : 4≤d) :
    Disjoint ((range (d-1)).image (climb d) ∪ (range (d-1)).image (stepRight d))
      (remainder d) := by
  apply Finset.disjoint_left.mpr
  intro e a b
  simp only [remainder,mem_insert,mem_singleton] at b
  rcases mem_union.mp a with h|h <;>
    obtain ⟨i,m,rfl⟩:=mem_image.mp h <;> have hi:=mem_range.mp m <;>
    rcases b with eq|eq|eq <;> have bad:=in_mk_edge eq <;>
    simp [elbow,upperA,outerW,jetBase,rising,pin,crest,Prod.ext_iff] at bad <;> omega

set_option maxHeartbeats 2000000 in
lemma countTwo {d : ℕ} (large : 4≤d) (f : Batch d 1 (Crossing d)) :
    (fresh d 1).card=2*d+1 := by
  rw [crossingSet f,Finset.card_union_of_disjoint (remainderDisjoint large),remainderCard large,
    Finset.card_union_of_disjoint (separated (climbNeStep d)),
    Finset.card_image_of_injective _ (climbInjective d),
    Finset.card_image_of_injective _ (stepRightInjective d),card_range]
  omega

def TwoLive (d : ℕ) (p u : Point) : Prop :=
  (p=upperA d ∧ u=elbow d) ∨ (p=upperB d ∧ u=rising d 0) ∨
  (p=outerW d ∧ u=elbow d)

set_option maxHeartbeats 2000000 in
lemma elbowWestNew {d : ℕ} (large : 4≤d) (h : Batch d 0 (Flight d)) :
    outerW d∉vertices (snap d 1).edges := by
  intro seen
  rcases h.oldOr seen with old|⟨u,i,hi,rfl,arrive⟩
  · have empty : outerW d∉vertices (snap d 0).edges := by
      apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d) <;> dsimp [outerW] <;> omega
    exact empty old
  · rcases arrive with eq|eq <;> have x:=congrArg Prod.fst eq <;>
      by_cases ev : i%2=0 <;> simp [outerW,rising,sweep,pin,ev] at x <;> omega

set_option maxHeartbeats 2000000 in
lemma crossingUnique {d : ℕ} (large : 4≤d) {p u : Point} (live : TwoLive d p u)
    {v : Point} (arrival : Crossing d v p) : v=u := by
  rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases arrival with ⟨rfl,e⟩|⟨rfl,e⟩|⟨i,hi,rfl,e⟩ <;>
    simp [elbow,upperA,upperB,outerW,jetBase,rising,pin,crest,Prod.ext_iff] at e ⊢ <;> omega

set_option maxHeartbeats 2000000 in
lemma noInternal {d i : ℕ} (large : 4≤d) (start : 0 < i) (stop : i<d)
    {u : Point} (unique : ∀ v, Crossing d v (crest d i) → v=u) : False := by
  have left:=unique (rising d (i-1))
    (Or.inr (Or.inr ⟨i-1,by omega,rfl,Or.inr (by rw [Nat.sub_add_cancel start])⟩))
  by_cases more : i+2≤d
  · have right:=unique (rising d i) (Or.inr (Or.inr ⟨i,more,rfl,Or.inl rfl⟩))
    have x:=congrArg Prod.fst (left.trans right.symm)
    dsimp [rising,pin] at x
    omega
  · have right:=unique (jetBase d) (Or.inr (Or.inl ⟨rfl,by rw [show i=d-1 by omega]⟩))
    have x:=congrArg Prod.fst (left.trans right.symm)
    dsimp [rising,pin,jetBase] at x
    omega

set_option maxHeartbeats 2000000 in
lemma liveTwo {d : ℕ} (large : 4≤d) (h : Batch d 0 (Flight d)) (f : Batch d 1 (Crossing d))
    {p u : Point} : (p,u)∈(snap d 2).live ↔ TwoLive d p u := by
  rw [show 2=1+1 by rfl,f.live]
  constructor
  · rintro ⟨_,_,path,unique⟩
    rcases path with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨i,hi,rfl,rfl|rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact (noInternal large (i:=d-1) (by omega) (by omega) unique).elim
    · by_cases zero : i=0
      · subst i; exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact (noInternal large (i:=i) (by omega) (by omega) unique).elim
    · exact (noInternal large (i:=i+1) (by omega) (by omega) unique).elim
  · intro b
    refine ⟨?_,?_,?_,fun _ arrival=>crossingUnique large b arrival⟩
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d+1) <;> dsimp [upperA] <;> omega
      · apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d+1) <;> dsimp [upperB,crest] <;> omega
      · exact elbowWestNew large h
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [upperA,upperB,crest,outerW] <;> omega
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,Or.inl rfl⟩
      · exact Or.inr (Or.inr ⟨0,by omega,rfl,Or.inl rfl⟩)
      · exact Or.inl ⟨rfl,Or.inr rfl⟩

set_option maxHeartbeats 2000000 in
lemma onlyVertical {h t : ℕ} {c : ℤ} (age : 4≤t) (odd : t%2≠0) {q : Point}
    (row : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1)
    (mask : q.1+q.2<c) (seen : q∈vertices (run (oneSide h c) (t+1)).edges) :
    ∃ u, (q,u)∈(run (oneSide h c) (t+1)).live := by
  have absent:=@topVacant h t c q (by omega) right (by omega)
  have now : ∃ u, u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q := by
    obtain ⟨u,near⟩:=(vertex_iff ..).mp seen
    obtain ⟨e,he,ends⟩:=(neighbor_iff ..).mp near
    rcases Finset.mem_union.mp he with prior|fresh'
    · exact (absent ((vertex_iff ..).mpr ⟨u,(neighbor_iff ..).mpr ⟨e,prior,ends⟩⟩)).elim
    · exact ⟨u,(neighbor_iff ..).mpr ⟨e,fresh',ends⟩⟩
  obtain ⟨u,nu⟩:=now
  refine ⟨u,memArrivals.mpr ⟨absent,?_,Finset.card_eq_one.mpr ⟨u,?_⟩,nu⟩⟩
  · exact decide_eq_true mask
  · have atU := ((northNeighbor age row right width).mp nu).2
    ext v
    rw [mem_singleton]
    constructor
    · intro nv
      have atV:=((northNeighbor age row right width).mp nv).2
      simp [northSteps,odd] at atU atV
      exact sub_right_inj.mp (atV.trans atU.symm)
    · rintro rfl; exact nu

def Western (d : ℕ) (p : Point) : Prop := 2≤p.1 ∧ p.1≤(d:ℤ)-2 ∧ 2*(d:ℤ)-2≤p.2

set_option maxHeartbeats 2000000 in
lemma westVacant {d : ℕ} (large : 4≤d) (front : Census d) {p : Point} (west : Western d p) :
    p∉vertices (snap d 0).edges := by
  intro seen
  unfold Western at west
  by_cases top : p.2=2*(d:ℤ)-2
  · have time : 2*d+0=(2*d-1)+1 := by omega
    unfold snap box at seen
    rw [time] at seen
    obtain ⟨u,hot⟩:=onlyVertical (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d-1) (q:=p)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) seen
    rw [←time] at hot
    rcases front p u hot with ⟨i,_,eq,_⟩|⟨i,_,eq,_⟩ <;>
      have x:=congrArg Prod.fst eq <;> dsimp [pin] at x <;> omega
  · exact (@topVacant (2*d) (2*d) (6*(d:ℤ)) p (by omega) (by omega) (by omega)) seen

set_option maxHeartbeats 2000000 in
lemma westClear {d : ℕ} (large : 4≤d) (front : Census d)
    (h : Batch d 0 (Flight d)) (f : Batch d 1 (Crossing d))
    {p : Point} (west : Western d p) : p∉vertices (snap d 2).edges := by
  intro seen
  have x:=west.2.1
  rcases f.oldOr seen with prior|⟨u,path⟩
  · rcases h.oldOr prior with old|⟨u,i,_,_,path⟩
    · exact westVacant large front west old
    · rcases path with rfl|rfl <;> by_cases ev : i%2=0 <;>
        simp [rising,sweep,pin,ev] at x <;> omega
  · rcases path with ⟨_,rfl|rfl⟩|⟨_,rfl⟩|⟨i,_,_,rfl|rfl⟩ <;>
      dsimp [upperA,outerW,crest] at x <;> omega

def northL (d : ℕ) : Point := ((d:ℤ)-1,2*(d:ℤ)+1)
def northM (d : ℕ) : Point := ((d:ℤ)+1,2*(d:ℤ)+1)
def northR (d : ℕ) : Point := ((d:ℤ)+3,2*(d:ℤ)+1)
def westH (d : ℕ) : Point := ((d:ℤ)-2,2*(d:ℤ))
def westL (d : ℕ) : Point := ((d:ℤ)-2,2*(d:ℤ)-2)

def Fork (d : ℕ) (p q : Point) : Prop :=
  (p=upperA d ∧ (q=northL d ∨ q=northM d)) ∨
  (p=upperB d ∧ (q=northM d ∨ q=northR d)) ∨
  (p=outerW d ∧ (q=westH d ∨ q=westL d))

set_option maxHeartbeats 2000000 in
lemma fanNorth {p u a b : Point} (x : p.1=u.1) (y : p.2-u.2=1)
    (l : (p.1+ -1,p.2+1)=a) (r : (p.1+1,p.2+1)=b) :
    branches p u={mkEdge p a,mkEdge p b} := by
  subst a b
  ext z
  simp [branches,branchDirs,y,show p.1-u.1=0 by omega,or_comm]

set_option maxHeartbeats 2000000 in
lemma fanA (d : ℕ) :
    branches (upperA d) (elbow d)={mkEdge (upperA d) (northL d),mkEdge (upperA d) (northM d)} := by
  apply fanNorth <;> simp [upperA,elbow,northL,northM,Prod.ext_iff] <;> omega

set_option maxHeartbeats 2000000 in
lemma fanB (d : ℕ) :
    branches (upperB d) (rising d 0)={mkEdge (upperB d) (northM d),mkEdge (upperB d) (northR d)} := by
  apply fanNorth <;> simp [upperB,crest,rising,pin,northM,northR,Prod.ext_iff] <;> omega

set_option maxHeartbeats 2000000 in
lemma fanW (d : ℕ) :
    branches (outerW d) (elbow d)={mkEdge (outerW d) (westH d),mkEdge (outerW d) (westL d)} := by
  have a : (outerW d).1-(elbow d).1= -1 := by dsimp [outerW,elbow]; omega
  have b : (outerW d).2-(elbow d).2=0 := by dsimp [outerW,elbow]; omega
  have c : ((outerW d).1+ -1,(outerW d).2+1)=westH d := by
    apply Prod.ext <;> dsimp [outerW,westH] <;> omega
  have e : ((outerW d).1+ -1,(outerW d).2+ -1)=westL d := by
    apply Prod.ext <;> dsimp [outerW,westL] <;> omega
  simp [branches,a,b,branchDirs,c,e]

set_option maxHeartbeats 2000000 in
lemma fork {d : ℕ} (large : 4≤d) (front : Census d)
    (h : Batch d 0 (Flight d)) (f : Batch d 1 (Crossing d)) :
    Batch d 2 (Fork d) := by
  have a : (upperA d,elbow d)∈(snap d 2).live := (liveTwo large h f).mpr (Or.inl ⟨rfl,rfl⟩)
  have b : (upperB d,rising d 0)∈(snap d 2).live :=
    (liveTwo large h f).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have w : (outerW d,elbow d)∈(snap d 2).live :=
    (liveTwo large h f).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  constructor
  · intro e
    constructor
    · intro born
      rcases offerCases born with ⟨p,u,live,turn⟩|shot
      · rcases (liveTwo large h f).mp live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rcases (branchOr (fanA d)).mp turn with eq|eq
          · exact ⟨_,_,Or.inl ⟨rfl,Or.inl rfl⟩,eq⟩
          · exact ⟨_,_,Or.inl ⟨rfl,Or.inr rfl⟩,eq⟩
        · rcases (branchOr (fanB d)).mp turn with eq|eq
          · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩),eq⟩
          · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩),eq⟩
        · rcases (branchOr (fanW d)).mp turn with eq|eq
          · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩),eq⟩
          · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩),eq⟩
      · rw [oneJet,if_neg (by omega)] at shot
        exact (Finset.notMem_empty _ shot).elim
    · rintro ⟨p,q,path,rfl⟩
      rcases path with ⟨rfl,dir⟩|⟨rfl,dir⟩|⟨rfl,dir⟩
      · apply admitted a
        · rw [fanA]; rcases dir with rfl|rfl <;> simp
        · rcases dir with rfl|rfl <;> simp [elbow,northL,northM,Prod.ext_iff] <;> omega
        · intro _ hit
          rw [opp_mk] at hit
          have bad:=onFront hit
          rcases dir with rfl|rfl <;> dsimp [upperA,northL,northM,onLip,siteBound] at bad <;> omega
      · apply admitted b
        · rw [fanB]; rcases dir with rfl|rfl <;> simp
        · rcases dir with rfl|rfl <;> simp [rising,pin,northM,northR,Prod.ext_iff] <;> omega
        · intro _ hit
          rw [opp_mk] at hit
          have bad:=onFront hit
          rcases dir with rfl|rfl <;> dsimp [upperB,crest,northM,northR,onLip,siteBound] at bad <;> omega
      · apply admitted w
        · rw [fanW]; rcases dir with rfl|rfl <;> simp
        · rcases dir with rfl|rfl <;> simp [elbow,westH,westL,Prod.ext_iff] <;> omega
        · intro _ hit
          rw [opp_mk] at hit
          refine westClear large front h f ?_ (bothVertices hit).2
          rcases dir with rfl|rfl <;> dsimp [Western,westH,westL,outerW] <;> omega
  · rintro x y (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact oldLive a
    · exact oldLive b
    · exact oldLive w

def pairFan (p q r : Point) : Finset Edge := {mkEdge p q,mkEdge p r}

set_option maxHeartbeats 2000000 in
lemma pairSize {p q r : Point} (diff : q≠r) : (pairFan p q r).card=2 := by
  have h : mkEdge p q≠mkEdge p r := by
    intro e
    rcases in_mk_edge e with ⟨_,a⟩|⟨a,b⟩
    · exact diff a
    · exact diff (b.trans a)
  simp [pairFan,h]

set_option maxHeartbeats 2000000 in
lemma pairApart {p q r a b c : Point} (d : p≠a) (e : p≠b) (f : p≠c) :
    Disjoint (pairFan p q r) (pairFan a b c) := by
  apply Finset.disjoint_left.mpr
  intro z u v
  simp only [pairFan,mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with eq|eq <;>
    rcases in_mk_edge eq with ⟨h,_⟩|⟨h,_⟩ <;> contradiction

set_option maxHeartbeats 2000000 in
lemma pairJetApart {p q r a b : Point} (d : p≠a) (e : p≠b) :
    Disjoint (pairFan p q r) ({mkEdge a b}:Finset Edge) := by
  apply Finset.disjoint_left.mpr
  intro z u v
  simp only [pairFan,mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;>
    rcases in_mk_edge v with ⟨h,_⟩|⟨h,_⟩ <;> contradiction

set_option maxHeartbeats 2000000 in
lemma forkSet {d : ℕ} (g : Batch d 2 (Fork d)) :
    fresh d 2=pairFan (upperA d) (northL d) (northM d) ∪
      pairFan (upperB d) (northM d) (northR d) ∪
      pairFan (outerW d) (westH d) (westL d) := by
  ext e
  rw [g.linked]
  simp only [pairFan,mem_union,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,q,path,rfl⟩
    rcases path with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> tauto
  · rintro (((rfl|rfl)|(rfl|rfl))|(rfl|rfl))
    · exact ⟨_,_,Or.inl ⟨rfl,Or.inl rfl⟩,rfl⟩
    · exact ⟨_,_,Or.inl ⟨rfl,Or.inr rfl⟩,rfl⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩),rfl⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩),rfl⟩
    · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩),rfl⟩
    · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩),rfl⟩

set_option maxHeartbeats 2000000 in
lemma countThree {d : ℕ} (g : Batch d 2 (Fork d)) : (fresh d 2).card=6 := by
  rw [forkSet g,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    pairSize,pairSize,pairSize]
  all_goals first | rfl | apply pairApart | (apply Finset.disjoint_union_left.mpr; constructor <;> apply pairApart) | skip
  all_goals simp [upperA,upperB,crest,outerW,northL,northM,northR,westH,westL,Prod.ext_iff] <;> omega

def ThreeLive (d : ℕ) (p u : Point) : Prop :=
  (p=northL d ∧ u=upperA d) ∨ (p=northR d ∧ u=upperB d) ∨
  ((p=westH d ∨ p=westL d) ∧ u=outerW d)

set_option maxHeartbeats 2000000 in
lemma forkUnique {d : ℕ} {p u : Point} (live : ThreeLive d p u)
    {v : Point} (arrival : Fork d v p) : v=u := by
  rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;>
    rcases arrival with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
    simp [upperA,upperB,crest,outerW,northL,northM,northR,westH,westL,Prod.ext_iff] at e ⊢ <;> omega

set_option maxHeartbeats 2000000 in
lemma liveThree {d : ℕ} (large : 4≤d) (front : Census d) (h : Batch d 0 (Flight d))
    (f : Batch d 1 (Crossing d)) (g : Batch d 2 (Fork d))
    {p u : Point} : (p,u)∈(snap d 3).live ↔ ThreeLive d p u := by
  rw [show 3=2+1 by rfl,g.live]
  constructor
  · rintro ⟨_,_,path,unique⟩
    have clash : p≠northM d := by
      rintro rfl
      have a:=unique (upperA d) (Or.inl ⟨rfl,Or.inr rfl⟩)
      have b:=unique (upperB d) (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))
      have eq:=a.trans b.symm
      simp [upperA,upperB,crest,Prod.ext_iff] at eq <;> omega
    rcases path with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,h'⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · contradiction
    · contradiction
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨h',rfl⟩)
  · intro b
    refine ⟨?_,?_,?_,fun _ path=>forkUnique b path⟩
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩
      · apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d+2) <;> dsimp [northL] <;> omega
      · apply topVacant (h:=2*d) (c:=6*(d:ℤ)) (t:=2*d+2) <;> dsimp [northR] <;> omega
      · apply westClear large front h f; dsimp [Western,westH]; omega
      · apply westClear large front h f; dsimp [Western,westL]; omega
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;>
        dsimp [northL,northR,westH,westL] <;> omega
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h',rfl⟩
      · exact Or.inl ⟨rfl,Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,h'⟩)

def outX (p u : Point) : Point := (p.1+(p.1-u.1),p.2)
def outY (p u : Point) : Point := (p.1,p.2+(p.2-u.2))
def axisFan (p u : Point) := pairFan p (outX p u) (outY p u)

set_option maxHeartbeats 2000000 in
lemma axisForm {p u : Point} (x : p.1≠u.1) (y : p.2≠u.2) :
    branches p u=axisFan p u := by
  simp [branches,branchDirs,axisFan,pairFan,outX,outY,
    show p.1-u.1≠0 by omega,show p.2-u.2≠0 by omega]

set_option maxHeartbeats 2000000 in
lemma axisPresent {d t : ℕ} {p u : Point}
    (live : (p,u)∈(snap d t).live) (x : p.1≠u.1) (y : p.2≠u.2) :
    branches p u⊆fresh d t := by
  intro e m
  rw [axisForm x y] at m
  simp only [axisFan,pairFan,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> apply jag live
  all_goals first | (rw [axisForm x y];simp [axisFan,pairFan]) | (dsimp [outX,outY];omega)

def jetFourStart (d : ℕ) : Point := (2*(d:ℤ)+3,(d:ℤ)+1)
def jetFourEnd (d : ℕ) : Point := (2*(d:ℤ)+3,(d:ℤ)+2)
def jetFourth (d : ℕ) := mkEdge (jetFourStart d) (jetFourEnd d)

set_option maxHeartbeats 2000000 in
lemma jetFour {d : ℕ} (large : 4≤d) :
    oneJet (2*d) (2*d+3+1) (6*(d:ℤ))={jetFourth d} ∧ jetFourth d∈fresh d 3 := by
  have h:=jetOK (d:=d) (t:=3) (by omega) (by omega) (by omega) (by omega)
  have x : (2*(d:ℤ)+(3:ℕ),(2*(d:ℤ)+(3:ℕ)+1)/2-1)=jetFourStart d := by
    apply Prod.ext <;> dsimp [jetFourStart] <;> omega
  have y : ((jetFourStart d).1,(jetFourStart d).2+1)=jetFourEnd d := by
    apply Prod.ext <;> dsimp [jetFourStart,jetFourEnd] <;> omega
  unfold jetFourth
  rw [←y,←x]
  exact ⟨h.1,h.2.1⟩

def Burst (d : ℕ) : Finset Edge :=
  axisFan (northL d) (upperA d) ∪ axisFan (northR d) (upperB d) ∪
  axisFan (westH d) (outerW d) ∪ axisFan (westL d) (outerW d) ∪ {jetFourth d}

set_option maxHeartbeats 2000000 in
lemma fourthSet {d : ℕ} (large : 4≤d)
    (three : ∀ {p u : Point}, (p,u)∈(snap d 3).live ↔ ThreeLive d p u) :
    fresh d 3=Burst d := by
  have a := three.mpr (Or.inl (show northL d=northL d ∧ upperA d=upperA d from ⟨rfl,rfl⟩))
  have b : (northR d,upperB d)∈(snap d 3).live := three.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have c : (westH d,outerW d)∈(snap d 3).live := three.mpr (Or.inr (Or.inr ⟨Or.inl rfl,rfl⟩))
  have e : (westL d,outerW d)∈(snap d 3).live := three.mpr (Or.inr (Or.inr ⟨Or.inr rfl,rfl⟩))
  obtain ⟨jet,inside⟩:=jetFour large
  have fa:=axisForm (p:=northL d) (u:=upperA d) (by dsimp [northL,upperA];omega)
    (by dsimp [northL,upperA];omega)
  have fb:=axisForm (p:=northR d) (u:=upperB d) (by dsimp [northR,upperB,crest];omega)
    (by dsimp [northR,upperB,crest];omega)
  have fc:=axisForm (p:=westH d) (u:=outerW d) (by dsimp [westH,outerW];omega)
    (by dsimp [westH,outerW];omega)
  have fe:=axisForm (p:=westL d) (u:=outerW d) (by dsimp [westL,outerW];omega)
    (by dsimp [westL,outerW];omega)
  unfold Burst
  rw [←fa,←fb,←fc,←fe]
  ext v
  simp only [mem_union,mem_singleton]
  constructor
  · intro hit
    rcases offerCases hit with ⟨p,u,hot,turn⟩|shot
    · rcases three.mp hot with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> tauto
    · rw [jet,mem_singleton] at shot
      exact Or.inr shot
  · rintro ((((m|m)|m)|m)|rfl)
    · exact axisPresent a (by dsimp [northL,upperA];omega) (by dsimp [northL,upperA];omega) m
    · exact axisPresent b (by dsimp [northR,upperB,crest];omega) (by dsimp [northR,upperB,crest];omega) m
    · exact axisPresent c (by dsimp [westH,outerW];omega) (by dsimp [westH,outerW];omega) m
    · exact axisPresent e (by dsimp [westL,outerW];omega) (by dsimp [westL,outerW];omega) m
    · exact inside

set_option maxHeartbeats 2000000 in
lemma burstSize {d : ℕ} (large : 4≤d) : (Burst d).card=9 := by
  unfold Burst axisFan jetFourth
  rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    pairSize,pairSize,pairSize,pairSize,card_singleton]
  all_goals first | rfl | skip
  all_goals repeat' (apply Finset.disjoint_union_left.mpr; constructor)
  all_goals first | apply pairApart | apply pairJetApart | skip
  all_goals simp [outX,outY,upperA,upperB,crest,outerW,northL,northR,westH,westL,
      jetFourStart,jetFourEnd,Prod.ext_iff] <;> omega

set_option maxHeartbeats 2000000 in
lemma fourConclusions {d k : ℕ} (pow : d=2^k) (large : 4≤d) (vis : Visible d) :
    (fresh d 0).card+1=3*(d/2) ∧ (fresh d 1).card=2*d+1 ∧
      (fresh d 2).card=6 ∧ (fresh d 3).card=9 := by
  have front:=census pow large vis
  have h:=flight pow large front
  have f:=crossing pow large h
  have g:=fork large front h f
  refine ⟨countOne (evenPow pow large) large h,countTwo large f,countThree g,?_⟩
  rw [fourthSet large (liveThree large front h f g)]
  exact burstSize large

open ChamberSnapshots

def evolveProp (w : Finset Edge) (j : ℕ→Finset Edge) (P : Point→Prop) [DecidablePred P] :=
  Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,∅) fun n z =>
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ j (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

set_option maxHeartbeats 2000000 in
lemma evolveEq (w : Finset Edge) (j : ℕ→Finset Edge) (P : Point→Prop) [DecidablePred P] :
    evolveProp w j P=evolve w ∅ j (fun p=>decide (P p)) := by
  unfold evolveProp evolve
  congr 1
  funext n s
  simp only [decide_eq_true_eq]

def simpleRoom (o : Bool) (h : ℕ) :=
  let b:ℤ:=o.toNat
  let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
  let L(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
  let X(p q:Point):Finset Edge:={mkEdge p q,mkEdge (m p) (m q)}
  let U:=(range (2*h)).biUnion fun i=>X (L i) (L (i+1))
  let B:=(range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {mkEdge p (p+(1,b-1)),mkEdge p (p+(1-b,1))}
  evolveProp (B∪U) (fun j=>if 3≤j∧j≤2*h∧j%2=o.toNat then
    let p:=L (j+o.toNat-2)
    X p (p+(b,1-2*b)) else ∅) (fun _=>True)

set_option maxHeartbeats 2000000 in
lemma simpleEq (o : Bool) (h t : ℕ) :
    (simpleRoom o h t).2=(run (if o then oblique h else axial h) t).live := by
  rw [←maskedAll]
  unfold simpleRoom masked
  dsimp only
  rw [evolveEq]
  congr 3
  · cases o <;> simp [rear,crown,lip,mirror]
  · funext j
    have idx : j+1-2=j-1 := by omega
    cases o <;> simp [nozzles,lip,mirror,idx] <;> split <;> simp

def smallWing (h t : ℕ) :=
  let w:=oneSide h (3*(h:ℤ))
  let W:=evolveProp w.walls w.jetsAt (fun p=>p.1+p.2<3*(h:ℤ))
  (W t).1\(W (t-1)).1

set_option maxHeartbeats 2000000 in
lemma freshSmall (d t : ℕ) : smallWing (2*d) (2*d+(t+1))=fresh d t := by
  have e : 3*((2*d:ℕ):ℤ)=6*(d:ℤ) := by omega
  unfold smallWing
  dsimp only
  rw [e,evolveEq]
  change (evolve (box d).walls (box d).seeds (box d).jetsAt (box d).allowed (2*d+(t+1))).1 \
    (evolve (box d).walls (box d).seeds (box d).jetsAt (box d).allowed (2*d+(t+1)-1)).1=_
  rw [scriptState (box d) rfl,scriptState (box d) rfl]
  change (snap d (t+1)).edges \ (snap d t).edges=fresh d t
  rw [snapNext]
  ext y
  rw [mem_sdiff,mem_union]
  constructor
  · exact fun m=>m.1.resolve_left m.2
  · intro a
    exact ⟨Or.inr a,(Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2.2.1⟩

open ChamberSnapshots


open Chamber1.ToothpickGrowth.Room.Primary
def Quiet : Prop := ∀ k : ℕ, let h:ℕ:=2^k
  2≤h → (simpleRoom false h (2*h)).2=∅ ∧ ∀t,2*h≤t+2→(simpleRoom true h t).2=∅

set_option maxHeartbeats 2000000 in
lemma axialAfter (cl : Quiet) {j t : ℕ} (size : 2≤2^j) (age : 2*2^j≤t) :
    (run (axial (2^j)) t).live=∅ := by
  have atEnd:=(cl j size).1
  rw [simpleEq] at atEnd
  change (run (axial (2^j)) (2*2^j)).live=∅ at atEnd
  apply noReturnOfNoJets atEnd _ _ age
  intro n late
  simp [axial,axialJets,unoriented,show ¬n≤2*2^j by omega]

set_option maxHeartbeats 2000000 in
lemma obliqueAfter (cl : Quiet) {j t : ℕ} (size : 2≤2^j) (age : 2*2^j≤t+2) :
    (run (oblique (2^j)) t).live=∅ := by
  have hit:=(cl j size).2 t age
  rw [simpleEq] at hit
  exact hit

set_option maxHeartbeats 2000000 in
theorem frontFromClocks (cl : Quiet) (k : ℕ) (big : 4≤(2:ℕ)^k) (p u : Point)
    (m : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) (2*2^k)).live) :
    Terminal (2*2^k) p u ∨
     (1<p.1 ∧ (p.2=((2*2^k:ℕ):ℤ)-2 ∨ p.1+p.2=level (2*2^k))) := by
  have re : ((2^k:ℕ):ℤ)=(2:ℤ)^k := by simp
  have range : 6*(2:ℤ)^k≤3*((2*2^k:ℕ):ℤ) := by push_cast;omega
  have base : 5<6*(2:ℤ)^k := by omega
  rcases twoGasketCensus (2*2^k) (k+2) _ base range _ (by rw [pow_add];omega)
    (by omega) p u m with term|⟨east,_,high|front|north|slant⟩
  · exact Or.inl term
  · exact Or.inr ⟨east,Or.inl high⟩
  · exact Or.inr ⟨east,Or.inr front⟩
  · obtain ⟨s,age,large,_,v,vi,rfl⟩:=north
    have ⟨past,w,_,record⟩:=northCopiedWitness s base (by omega) age large (by omega) vi east m
    have first:=firstPositiveAge record
    rcases northMidSplit s (k:=k) (by omega) with ⟨whenDone,short,early⟩|central
    · have full:=northMidIntoFull s early (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
      have quiet:=axialAfter cl (j:=s.h) (t:=2*2^k-(2*s.r-2)) large (by change 2*s.H≤_;omega)
      change (run (axial s.H) _).live=∅ at quiet
      rw [quiet] at full;exact False.elim (Finset.notMem_empty _ full)
    · have birth : s.r=2^k := by simp [Seed.r,Seed.H,central.1,central.2.1,central.2.2]
      omega
  · obtain ⟨s,large,_,v,vi,rfl⟩:=slant
    obtain ⟨past,w,_,record⟩:=slantCopiedWitness s range large (by omega) vi m
    obtain ⟨endT,short⟩:=AxialMidpoint.ordinaryCloses (k:=k) (seedGridU s) (seedGridV s)
      (by change 2*s.r+2<_;omega)
    have room : s.r+s.H≤2^k := by change 2*s.r+2+2*s.H≤2*2^k+2 at endT;omega
    have full:=slantMidIntoFull s room (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
    have quiet:=obliqueAfter cl (j:=s.h) (t:=2*2^k-2*(s.r+1)) large (by change 2*s.H≤_;omega)
    change (run (oblique s.H) _).live=∅ at quiet
    rw [quiet] at full;exact False.elim (Finset.notMem_empty _ full)


set_option maxHeartbeats 2000000 in
lemma visibleOfQuiet (cl : Quiet) (k : ℕ) (big : 4≤(2:ℕ)^k) : Visible (2^k) := by
  intro p u m
  have act : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) (2*2^k)).live := by
    simpa only [snap,box,Nat.add_zero,Nat.cast_pow,Nat.cast_ofNat] using m
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using frontFromClocks cl k big p u act

set_option maxHeartbeats 2000000 in
lemma firstTwoSmall : (fresh 2 0).card+1=3 ∧ (fresh 2 1).card=5 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem wingCounts (cl : Quiet) : ∀ k : ℕ, 2≤k →
    let h : ℕ := 2^k
    (smallWing h (h+1)).card+1 = 3*2^(k-2) ∧ (smallWing h (h+2)).card = h+1 ∧
      (3≤k → (smallWing h (h+3)).card = 6 ∧ (smallWing h (h+4)).card = 9) := by
  intro k lower
  dsimp only
  let d : ℕ := 2^(k-1)
  have power : 2^k=2*d := by
    calc
      (2:ℕ)^k=2^(1+(k-1)) := congrArg (fun n : ℕ => 2^n) (by omega : k=1+(k-1))
      _ = 2*d := by rw [pow_add]; rfl
  have half : d=2*2^(k-2) := by
    calc
      d=2^(1+(k-2)) := congrArg (fun n : ℕ => 2^n) (by omega : k-1=1+(k-2))
      _ = 2*2^(k-2) := by rw [pow_add]; rfl
  rw [power,freshSmall d 0,freshSmall d 1,freshSmall d 2,freshSmall d 3]
  by_cases high : 3≤k
  · have big : 4≤d := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤k-1)
    have all:=fourConclusions (k:=k-1) (d:=d) rfl big (visibleOfQuiet cl (k-1) big)
    exact ⟨by omega,all.2.1,fun _=>all.2.2⟩
  · have eq : k=2 := by omega
    subst k
    exact ⟨firstTwoSmall.1,firstTwoSmall.2,by omega⟩

set_option maxHeartbeats 2000000 in
lemma western : ∀k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d
    (∀j<k,let h:=2^j;2≤h→∀o,(simpleRoom o h (2*h)).2=∅)→
    2≤k→∀p u,(p,u)∈(simpleRoom false (2*d) (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)) := by
  intro k d b early
  have older (o : Bool) (j : ℕ) (small : j<k) (span : 2≤(2:ℕ)^j) :
      (run (if o then oblique (2^j) else axial (2^j)) (2*2^j)).live=∅ := by
    rw [←simpleEq]
    exact early j small span o
  intro rank p u active low
  rw [simpleEq] at active
  obtain ⟨hp,hu⟩ := westCensusOfSmaller k rank (older false) (older true) p u active low
  exact Prod.ext hp hu

end Corner

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a194693_R3.H3 := by
  exact ⟨Corner.western,Corner.wingCounts⟩
