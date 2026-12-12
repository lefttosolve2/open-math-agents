import OMAReductions.R_oeis_a194443_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a194433.R1.H2 (note 2398323)
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a194697 (note 2399589)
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @RoomSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @RoomSource.Frontier.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @RoomSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @RoomSource.Frontier.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @RoomSource.Frontier.mem_mirrored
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @RoomSource.Frontier.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @RoomSource.Frontier.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @RoomSource.Frontier.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @RoomSource.Frontier.dirs_mirror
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
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @RoomSource.Frontier.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @RoomSource.Frontier.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @RoomSource.Frontier.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @RoomSource.Frontier.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @RoomSource.Frontier.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @RoomSource.Frontier.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @RoomSource.Frontier.opp_mirrored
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @RoomSource.Frontier.added_mirror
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @RoomSource.Frontier.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @RoomSource.Frontier.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @RoomSource.Frontier.bounds_at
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
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @RoomSource.Frontier.tip_neighbors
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
theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @RoomSource.Frontier.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @RoomSource.Frontier.raw_from_tip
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @RoomSource.Frontier.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @RoomSource.Frontier.raw_from_tip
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
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @RoomSource.Frontier.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @RoomSource.Frontier.axial_tip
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
theorem transpose_new :
    ∀ {n : ℕ} {p q : Point} (_he : mkEdge p q ∈ addedEdges (structureAt n)), mkEdge p.swap q.swap ∈ addedEdges (structureAt n) := by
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
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_root_.RoomSource.Frontier.turn_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_root_.RoomSource.Frontier.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_root_.RoomSource.Frontier.structure_invariants
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_root_.RoomSource.Frontier.mirrored_mk
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @_root_.RoomSource.Frontier.added_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_root_.RoomSource.Frontier.stage_reflection
  exact fun {n : ℕ} {p q : Point} (he : mkEdge p q ∈ addedEdges (structureAt n)) => by
    have hm : mirrored true (mkEdge p q) ∈ addedEdges (structureAt n) :=
      added_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 _ he
    have hm' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (mirrored_mk true p q)).mp hm
    have ht : turn (mkEdge (mirror true p) (mirror true q)) ∈ addedEdges (structureAt n) :=
      (added_invariants (structure_invariants n)).1 _ hm'
    have ht' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (turn_mk (mirror true p) (mirror true q))).mp ht
    simpa [rot,mirror,Prod.swap] using ht'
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
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
open RoomSource.Seed RoomSource.Frontier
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
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room
namespace FrontScriptsFacts
end FrontScriptsFacts
open FrontScriptsFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room
end
section
namespace ToothpickGrowth.Room.Diamond
namespace DiamondFrontFacts
end DiamondFrontFacts
open DiamondFrontFacts
end ToothpickGrowth.Room.Diamond
end
section
namespace ToothpickGrowth.Room.Primary
namespace PascalCellsFacts
end PascalCellsFacts
open PascalCellsFacts
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace PascalBlocksFacts
end PascalBlocksFacts
open PascalBlocksFacts
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace LipsFacts
end LipsFacts
open LipsFacts
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace JetAddressFacts
end JetAddressFacts
open JetAddressFacts
open RoomSource.Seed
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace SideRowsFacts
end SideRowsFacts
open SideRowsFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace SideEdgesFacts
end SideEdgesFacts
open SideEdgesFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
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
open RoomSource.Seed RoomSource.Frontier Primary
def beam (n : ℕ) : Point := (n,(n:ℤ)/2)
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
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary
def middleInside (p : Point) : Prop := p.1/2<p.2 ∧ p.2/2<p.1
def middleClosed (p : Point) : Prop := p.1/2≤p.2 ∧ p.2/2≤p.1
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.CensusBits
end ToothpickGrowth.Room.Frozen.CensusBits
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace RoomAddressesFacts
end RoomAddressesFacts
open RoomAddressesFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialEnvelopeFacts
end AxialEnvelopeFacts
open AxialEnvelopeFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialColorsFacts
end AxialColorsFacts
open AxialColorsFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthGasketFacts
end NorthGasketFacts
open NorthGasketFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthWaveFacts
end NorthWaveFacts
open NorthWaveFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Axial
namespace AxialRetirementFacts
end AxialRetirementFacts
open AxialRetirementFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Axial
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthPascalFacts
end NorthPascalFacts
open NorthPascalFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthOddFacts
end NorthOddFacts
open NorthOddFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantGasketFacts
end SlantGasketFacts
open SlantGasketFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantWaveFacts
end SlantWaveFacts
open SlantWaveFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantBitsFacts
end SlantBitsFacts
open SlantBitsFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantPascalFacts
end SlantPascalFacts
open SlantPascalFacts
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRimFacts
end NorthRimFacts
open NorthRimFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliquePropagationFacts
end ObliquePropagationFacts
open ObliquePropagationFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFenceFacts
end ObliqueFenceFacts
open ObliqueFenceFacts
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Frozen.Oblique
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
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantAddressesFacts
end SlantAddressesFacts
open SlantAddressesFacts
open RoomSource.Seed RoomSource.Frontier Primary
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
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCoverageFacts
end SlantCoverageFacts
open SlantCoverageFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalFacts
end HorizontalFacts
open HorizontalFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Mirror
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Mirror
end
section
namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorHalfFacts
end MirrorHalfFacts
open MirrorHalfFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Mirror
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalHalfFacts
end HorizontalHalfFacts
open HorizontalHalfFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalOrdinaryFacts
end HorizontalOrdinaryFacts
open HorizontalOrdinaryFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace LowerPhaseFacts
end LowerPhaseFacts
open LowerPhaseFacts
open RoomSource.Seed RoomSource.Frontier AxialChamber
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
open RoomSource.Seed RoomSource.Frontier AxialChamber
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace TwoGasketCoverageFacts
end TwoGasketCoverageFacts
open TwoGasketCoverageFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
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
namespace Frame
end Frame
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen
open RoomSource.Seed RoomSource.Frontier
namespace Frame
namespace TransportRoomFacts
end TransportRoomFacts
open TransportRoomFacts
end Frame
end ToothpickGrowth.Room.Frozen
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
theorem actualEdge {p q : Point} {n : ℕ} (positive : 1≤n) (new : mkEdge p q∈addedEdges (structureAt n)) :
    mkEdge p q∈structureAt (n+1) := by
  rw [structure_next positive]
  exact Finset.mem_union_right _ new
theorem middleNewStays {p q : Point} {n : ℕ} (positive : 1≤n) (inner : middleInside p)
    (near : Adjacent p q) (new : mkEdge p q∈addedEdges (structureAt n)) : middleClosed q := by
  have pos : 1≤p.1 ∧ 1≤p.2 := by dsimp [middleInside] at inner;omega
  have across {a b : Point} (above : a.1/2<a.2) (aPos : 1≤a.1)
      (adj : Adjacent a b) (old : mkEdge a b ∈ structureAt (n+1)) : b.1/2≤b.2 := by
    by_contra! low
    apply noCrossBeam (p:=b) (q:=a) aPos low above (by dsimp [Adjacent] at adj ⊢;omega)
    rwa [mk_swap]
  constructor
  · exact across inner.1 pos.1 near (actualEdge positive new)
  · exact across (a:=p.swap) (b:=q.swap) inner.2 pos.2
      (by dsimp [Adjacent] at near ⊢;omega) (actualEdge positive (transpose_new new))
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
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
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Primary
namespace WallEvidenceFacts
end WallEvidenceFacts
open WallEvidenceFacts
open RoomSource.Seed RoomSource.Frontier Frozen
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
namespace AxialCageFacts
end AxialCageFacts
open AxialCageFacts
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace PlacedChildrenFacts
end PlacedChildrenFacts
open PlacedChildrenFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace InitialNorthFacts
end InitialNorthFacts
open InitialNorthFacts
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
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthNozzleOnlyFacts
end NorthNozzleOnlyFacts
open NorthNozzleOnlyFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRankFacts
end NorthRankFacts
open NorthRankFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthSourcesFacts
end NorthSourcesFacts
open NorthSourcesFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEnterFacts
end NorthEnterFacts
open NorthEnterFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEmitFacts
end NorthEmitFacts
open NorthEmitFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Primary
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantRankFacts
end SlantRankFacts
open SlantRankFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantInitialFacts
end SlantInitialFacts
open SlantInitialFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.Oblique
open RoomSource.Seed RoomSource.Frontier
open ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Frozen.Oblique
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantSourcesFacts
end SlantSourcesFacts
open SlantSourcesFacts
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
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantSocketsFacts
end SlantSocketsFacts
open SlantSocketsFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantEnterFacts
end SlantEnterFacts
open SlantEnterFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCrossFacts
end SlantCrossFacts
open SlantCrossFacts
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
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.AxialMidpoint
end ToothpickGrowth.Room.Frozen.AxialMidpoint
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace MidpointMasksFacts
end MidpointMasksFacts
open MidpointMasksFacts
open RoomSource.Seed RoomSource.Frontier Primary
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
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open RoomSource.Seed RoomSource.Frontier AxialChamber Primary
end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace WestCensusFacts
end WestCensusFacts
open WestCensusFacts
open RoomSource.Seed RoomSource.Frontier Primary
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
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
section
namespace ToothpickGrowth.Room.Primary
end ToothpickGrowth.Room.Primary
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
namespace CageMaskedProgramFacts
end CageMaskedProgramFacts
open CageMaskedProgramFacts
open RoomSource.Seed
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end
end Chamber1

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
theorem clearEveryStage (m : ℕ) :
    addedEdges (structureAt m) = freeCandidates (structureAt m) :=
  (invariant m).clear
end NarrowInvariant
namespace NarrowBridge
open OMA.S_oeis_a194443 RoomSource.Frontier NarrowInvariant Finset
open Chamber1.ToothpickGrowth.Room.Frozen.Sector
abbrev P := RoomSource.Seed.structureAt
abbrev PF := RoomSource.Seed.freeCandidates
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
  change _ ∈ RoomSource.Seed.neighbors _ _
  rw [b]
  exact mem_image.mpr ⟨q,h,rfl⟩
lemma reflectP {t : ℕ} {p q : Point} (h : q ∈ neighbors (P t) p) :
    (q.1,-q.2) ∈ neighbors (P t) (p.1,-p.2) := by
  have b := neighbors_mirror (b := true) (stage_reflection true t) (structure_invariants t).2.1 p
  dsimp only at b
  change _ ∈ RoomSource.Seed.neighbors _ _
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
  · have e := (pNear _ _ _).mp adj
    have near := unit_neighbor (structure_invariants (t+1)).2.2 adj
    have add : mkEdge p u ∈ RoomSource.Seed.addedEdges (P t) := by
      have eq : P (t+1) = P t ∪ RoomSource.Seed.addedEdges (P t) := structure_next ht
      rw [eq,mem_union] at e
      exact e.resolve_left (fun h => old ((vtx _ _).mpr ⟨_,orient h⟩))
    have inside := middleNewStays (p:=p) (q:=u) ht
      (by unfold middleInside;omega) near add
    unfold middleClosed at inside
    unfold W at *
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
      mkEdge p q ∈ RoomSource.Seed.rawCandidates (P t) := by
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

namespace NarrowCharts
open OMA.S_oeis_a194443

def B : ℕ → Finset Edge :=
 let E := mkEdge
 Nat.rec (motive:=fun _=>Finset Edge) ∅ fun n S=>
  if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
  let r:=(vertices S).biUnion fun p=>let N:=neighbors S p
   if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
  let ok(G:Finset Edge)e:=¬(isDiag e=true∧oppDiag e∈G)
  let f:=r.filter fun e=>e∉S∧ok S e
  S∪f.filter (ok f)
 

private theorem boardEq (n : ℕ) : B n = RoomSource.Seed.structureAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change RoomSource.Seed.step (B (n+1)) = RoomSource.Seed.step (RoomSource.Seed.structureAt (n+1))
      rw [ih]

open NarrowBridge NarrowInvariant Finset
private theorem projection :
    ∀ t:ℕ, 1≤t → ∀ q:Point,
     q∉vertices (structureAt t) → (neighbors (structureAt (t+1)) q).card=1 →
     q≠0 → q.1≤2*q.2 → q.2≤2*q.1 →
     let p:Point:=(q.1-1,q.2-1)
     (0≤p.1 ∧ 0≤p.2 ∧ p.1≤2*p.2+1 ∧ p.2≤2*p.1+1) ∧
     (p∈vertices (B t) ∧ p∉vertices (B (t-1)) ∧ (neighbors (B t) p).card=1) ∧
     (q.1+q.2)%2=((t:ℤ)+2+(t:ℤ)/2)%2 := by
  intro t ht p old one nz a b
  change p ≠ (0,0) at nz
  obtain ⟨u,h⟩ := card_eq_one.mp one
  have wn := pullW nz a b
  have tn : Hot (hist t) (structureAt t) (sh (pull p)) (sh (pull u)) := by
    rw [sh_pull,sh_pull]
    exact ⟨old,h⟩
  have tp := ((project t ht).tips wn (pull u)).mpr tn
  have parity := ((invariant t).lit p old nz u (by unfold hist;rw [h];simp)).2
  dsimp only
  rw [boardEq,boardEq]
  refine ⟨wn,⟨?_,tp.1,?_⟩,parity⟩
  · exact (vtx _ _).mpr ⟨pull u,by change pull u ∈ neighbors (P t) (pull p);rw [tp.2];simp⟩
  · change (neighbors (P t) (pull p)).card=1
    rw [tp.2,card_singleton]

end NarrowCharts
theorem OMA.solution : OMA.R_oeis_a194443_R2_H2_R1_H1_R1.H3 := NarrowCharts.projection
