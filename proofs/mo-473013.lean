import OMAStatements.S_mo_473013
import Mathlib.Computability.Partrec
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Tauto
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FinCases

/-! Each walk tested for the target is bounded in length. Its product must equal the input
on three affine basis points, and one line must strictly separate the left and right
endpoints of its crossed edges. Both tests use finite integer computations. -/
namespace Hex473013
def Statement : Prop := Nonempty Solution
end Hex473013
namespace HexClassifier
open Hex473013

def directions : List Dir := [.e, .ne, .nw, .w, .sw, .se]

/-- In the counterclockwise order of directions, the first vertex is on
the traveller's left and the second on the right. Coordinates are scaled by six. -/
def gateOffsets : Dir → Grid × Grid
  | .e  => ((2,2),   (4,-2))
  | .ne => ((-2,4),  (2,2))
  | .nw => ((-4,2),  (-2,4))
  | .w  => ((-2,-2), (-4,2))
  | .sw => ((2,-4),  (-2,-2))
  | .se => ((4,-2),  (2,-4))

def vertex (c offset : Grid) : Grid := (6*c.1+offset.1, 6*c.2+offset.2)

def differences (ls rs : List Grid) : List Grid :=
  ls.flatMap fun l => rs.map fun r => (l.1-r.1, l.2-r.2)

/-- Fourier–Motzkin elimination on rows (a,b), representing a+b*t > 0. -/
def chart (k : ℤ) (ds : List Grid) : Bool :=
  ds.all (fun r => decide (r.2 = 0 → 0 < k*r.1)) &&
  ds.all (fun p => ds.all fun n =>
    decide (0 < p.2 → n.2 < 0 → (k*p.1)*n.2 < (k*n.1)*p.2))

def halfplane (ds : List Grid) : Bool :=
  chart 1 ds || chart (-1) ds || chart 0 ds

def separated (ls rs : List Grid) : Bool := halfplane (differences ls rs)

/-- Distance in the graph of neighbouring hexagon centres. -/
def distance (c t : Grid) : ℕ :=
  let x := t.1 - c.1
  let y := t.2 - c.2
  max (max x.natAbs y.natAbs) (x+y).natAbs

/-- The accumulated portal lists are checked on each branch, so infeasible
prefixes are discarded. Each unit step changes x, y and x+y by at most one. -/
def search (target : Element) (fuel : ℕ) (c : Grid) (acc : Element)
    (ls rs : List Grid) : Bool :=
  if distance c target.1 > fuel then false else
  if !separated ls rs then false else
  if acc == target then true else
  match fuel with
  | 0 => false
  | n+1 => directions.any fun d =>
      let ends := gateOffsets d
      search target n (next c d) (applyMirror c d acc)
        (vertex c ends.1 :: ls) (vertex c ends.2 :: rs)

def accepts (w : Element) : Bool :=
  search w (2*(w.1.1.natAbs+w.1.2.natAbs)) (0,0) ident [] []


end HexClassifier


/- Eliminate the real coefficients of a separating line from a finite
   list of strict constraints. Each row represents a + b*t > 0. -/
namespace HexSeparation

abbrev Grid := ℤ × ℤ
abbrev RRow := ℝ × ℝ

private theorem below_all (us : List ℝ) : ∃ t : ℝ, ∀ u ∈ us, t < u := by
  induction us with
  | nil => exact ⟨0, by simp⟩
  | cons u us ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨min (u-1) t, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (ht v hv)

private theorem raise_below (a : ℝ) (us : List ℝ) (h : ∀ u ∈ us, a < u) :
    ∃ t : ℝ, a < t ∧ ∀ u ∈ us, t < u := by
  induction us with
  | nil => exact ⟨a+1, by linarith, by simp⟩
  | cons u us ih =>
    obtain ⟨t, hat, ht⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    obtain ⟨m, ham, hmu⟩ := exists_between (lt_min (h u (by simp)) hat)
    refine ⟨m, ham, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact lt_of_lt_of_le hmu (min_le_left _ _)
    · exact lt_trans (lt_of_lt_of_le hmu (min_le_right _ _)) (ht v hv)

theorem finite_gap (ls us : List ℝ) (h : ∀ l ∈ ls, ∀ u ∈ us, l < u) :
    ∃ t : ℝ, (∀ l ∈ ls, l < t) ∧ ∀ u ∈ us, t < u := by
  induction ls with
  | nil =>
    obtain ⟨t, ht⟩ := below_all us
    exact ⟨t, by simp, ht⟩
  | cons l ls ih =>
    obtain ⟨t, hlt, htu⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    obtain ⟨m, hlm, hmu⟩ := raise_below l us (h l (by simp))
    refine ⟨max t m, ?_, fun u hu => max_lt (htu u hu) (hmu u hu)⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact lt_of_lt_of_le hlm (le_max_right _ _)
    · exact lt_of_lt_of_le (hlt v hv) (le_max_left _ _)

private noncomputable def bound (r : RRow) := -r.1 / r.2

private theorem lower {r : RRow} {t : ℝ} (h : 0 < r.2) :
    bound r < t ↔ 0 < r.1 + t*r.2 := by
  rw [bound, div_lt_iff₀ h]
  constructor <;> intro hh <;> linarith

private theorem upper {r : RRow} {t : ℝ} (h : r.2 < 0) :
    t < bound r ↔ 0 < r.1 + t*r.2 := by
  rw [bound, lt_div_iff_of_neg h]
  constructor <;> intro hh <;> linarith

private theorem comparison {p n : RRow} (hp : 0 < p.2) (hn : n.2 < 0) :
    bound p < bound n ↔ p.1*n.2 < n.1*p.2 := by
  have hr : -n.1 / n.2 = n.1 / (-n.2) := by rw [div_neg, neg_div]
  simp only [bound, hr, div_lt_div_iff₀ hp (neg_pos.mpr hn)]
  constructor <;> intro h <;> nlinarith only [h]

def PairwiseOK (rows : List RRow) : Prop :=
  (∀ r ∈ rows, r.2 = 0 → 0 < r.1) ∧
  ∀ p ∈ rows, ∀ n ∈ rows, 0 < p.2 → n.2 < 0 → p.1*n.2 < n.1*p.2

theorem eliminate (rows : List RRow) :
    PairwiseOK rows ↔ ∃ t : ℝ, ∀ r ∈ rows, 0 < r.1 + t*r.2 := by
  constructor
  · intro ⟨hz, hpairs⟩
    let ps := rows.filter fun r => decide (0 < r.2)
    let ns := rows.filter fun r => decide (r.2 < 0)
    have hgap : ∀ l ∈ ps.map bound, ∀ u ∈ ns.map bound, l < u := by
      intro l hl u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hu
      simp [ps] at hp
      simp [ns] at hn
      exact (comparison hp.2 hn.2).mpr (hpairs p hp.1 n hn.1 hp.2 hn.2)
    obtain ⟨t, hlo, hhi⟩ := finite_gap _ _ hgap
    refine ⟨t, ?_⟩
    intro r hr
    rcases lt_trichotomy r.2 0 with hneg | hzero | hpos
    · apply (upper hneg).mp
      exact hhi _ (List.mem_map.mpr ⟨r, by simp [ns, hr, hneg], rfl⟩)
    · simpa [hzero] using hz r hr hzero
    · apply (lower hpos).mp
      exact hlo _ (List.mem_map.mpr ⟨r, by simp [ps, hr, hpos], rfl⟩)
  · rintro ⟨t, h⟩
    refine ⟨fun r hr hz => ?_, fun p hp n hn hpos hneg => ?_⟩
    · simpa [hz] using h r hr
    · exact (comparison hpos hneg).mp
        (lt_trans ((lower hpos).mpr (h p hp)) ((upper hneg).mpr (h n hn)))

end HexSeparation


namespace HexArithmetic
open Hex473013 HexClassifier HexSeparation

private noncomputable def liftRow (k : ℤ) (r : Hex473013.Grid) : RRow :=
  (((k*r.1 : ℤ) : ℝ), (r.2 : ℝ))

theorem chart_correct (k : ℤ) (ds : List Hex473013.Grid) :
    chart k ds = true ↔ ∃ t : ℝ, ∀ r ∈ ds, 0 < (k : ℝ)*r.1 + t*r.2 := by
  have h : chart k ds = true ↔ PairwiseOK (ds.map (liftRow k)) := by
    simp only [chart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      PairwiseOK, List.forall_mem_map, liftRow]
    norm_cast
  rw [h, eliminate]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun r hr => ?_⟩
    simpa [liftRow] using ht _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simpa [liftRow] using ht v hv

def Positive (a b : ℝ) (r : Hex473013.Grid) : Prop := 0 < a*r.1 + b*r.2

theorem halfplane_correct (ds : List Hex473013.Grid) :
    halfplane ds = true ↔ ∃ a b : ℝ, ∀ r ∈ ds, Positive a b r := by
  simp only [halfplane, Bool.or_eq_true, chart_correct, Int.cast_one, Int.cast_neg,
    Int.cast_zero]
  constructor
  · intro h
    rcases h with (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩
    · exact ⟨1,t,ht⟩
    · exact ⟨-1,t,ht⟩
    · exact ⟨0,t,ht⟩
  · rintro ⟨a,b,hab⟩
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · left; right
      refine ⟨b / (-a), fun r hr => ?_⟩
      calc
        0 < (a*r.1+b*r.2)/(-a) := div_pos (hab r hr) (neg_pos.mpr ha)
        _ = -1*(r.1 : ℝ) + (b/(-a))*r.2 := by field_simp [ne_of_lt ha]; ring
    · exact Or.inr ⟨b,hab⟩
    · left; left
      refine ⟨b / a, fun r hr => ?_⟩
      calc
        0 < (a*r.1+b*r.2)/a := div_pos (hab r hr) ha
        _ = 1*(r.1 : ℝ) + (b/a)*r.2 := by field_simp [ne_of_gt ha]

private noncomputable def height (a b : ℝ) (r : Hex473013.Grid) : ℝ :=
  a*r.1 + b*r.2

/-- Kernel-checked arithmetic part of the gallery test: one common strict
threshold for all left and right vertices, eliminated using integer operations. -/
theorem separated_iff_line (ls rs : List Hex473013.Grid) :
    separated ls rs = true ↔ ∃ a b h : ℝ,
      (∀ l ∈ ls, h < a*l.1 + b*l.2) ∧ (∀ r ∈ rs, a*r.1 + b*r.2 < h) := by
  rw [separated, halfplane_correct]
  constructor
  · rintro ⟨a,b,hpos⟩
    have hgap : ∀ low ∈ rs.map (height a b), ∀ high ∈ ls.map (height a b), low < high := by
      intro low hl high hh
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      obtain ⟨l, hL, rfl⟩ := List.mem_map.mp hh
      have h := hpos (l.1-r.1, l.2-r.2)
        (List.mem_flatMap.mpr ⟨l, hL, List.mem_map.mpr ⟨r, hr, rfl⟩⟩)
      simp only [Positive, Int.cast_sub] at h
      unfold height
      linarith only [h] -- linear arithmetic after normalizing the products
    obtain ⟨v,hrs,hls⟩ := finite_gap _ _ hgap
    exact ⟨a,b,v,fun l hl => hls _ (List.mem_map.mpr ⟨l,hl,rfl⟩),
      fun r hr => hrs _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩
  · rintro ⟨a,b,v,hls,hrs⟩
    refine ⟨a,b, ?_⟩
    intro d hd
    obtain ⟨l,hl,hin⟩ := List.mem_flatMap.mp hd
    obtain ⟨r,hr,heq⟩ := List.mem_map.mp hin
    subst d
    have hig := hls l hl
    have low := hrs r hr
    simp only [Positive, Int.cast_sub]
    linarith only [hig,low]

end HexArithmetic


namespace Hex473013.Portals

def opposite : Dir → Dir
  | .e => .w | .ne => .sw | .nw => .se
  | .w => .e | .sw => .ne | .se => .nw

theorem level_reverse (c : Grid) (d : Dir) (p : Point) :
    level (next c d) (opposite d) p = 12 - level c d p := by
  cases d <;> simp [level, next, step, opposite] <;> ring

theorem gate_reverse {c : Grid} {d : Dir} {x : Point} (h : OpenGate c d x) :
    OpenGate (next c d) (opposite d) x := by
  refine ⟨by rw [level_reverse, h.1]; norm_num, ?_⟩
  intro side he
  have bounds (a : Dir) : if a = d then level c a x = 6 else level c a x < 6 := by
    split
    next ha => exact ha ▸ h.1
    next ha => exact h.2 a ha
  have hE := bounds .e
  have hNE := bounds .ne
  have hNW := bounds .nw
  have hW := bounds .w
  have hSW := bounds .sw
  have hSE := bounds .se
  clear bounds h
  cases d <;> simp [opposite, reduceCtorEq] at * <;>
    cases side <;> norm_num [next, level, step] at * <;> linarith

theorem level_atTime (c : Grid) (d : Dir) (p q : Point) (t : ℝ) :
    level c d (atTime p q t) = (1-t) * level c d p + t * level c d q := by
  simp only [level, atTime]
  ring

theorem level_time_strictMono {c : Grid} {d : Dir} {p q : Point}
    (h : level c d p < level c d q) :
    StrictMono (fun t : ℝ => level c d (atTime p q t)) := by
  intro s t hst
  simp only [level_atTime]
  nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr h)]

/-- At an entry, every outward-facing side for the directed line is still
strictly ahead. The entry side itself points backwards. -/
def Entry (p q : Point) (c : Grid) (lo : ℝ) : Prop :=
  ∀ d, level c d p < level c d q → level c d (atTime p q lo) < 6

theorem entered_of_cross {p q : Point} {c : Grid} {d : Dir} {t : ℝ}
    (gate : OpenGate c d (atTime p q t)) (outward : level c d p < level c d q) :
    Entry p q (next c d) t := by
  intro side he
  apply (gate_reverse gate).2 side
  intro hop
  subst side
  rw [level_reverse, level_reverse] at he
  linarith

theorem ordered {p q : Point} {c : Grid} {d : Dir} {s t : ℝ}
    (entered : Entry p q c s) (gate : OpenGate c d (atTime p q t))
    (outward : level c d p < level c d q) : s < t := by
  apply (level_time_strictMono outward).lt_iff_lt.mp
  rw [gate.1]
  exact entered d outward

/-- Independently hit each open gate outward on the infinite line through p,q.
No crossing time order or segment parameter bounds are imposed here. -/
def Hits (p q : Point) (c : Grid) : List Dir → Prop
  | [] => Inside c q
  | d :: ds => (∃ t : ℝ, OpenGate c d (atTime p q t) ∧ level c d p < level c d q) ∧
      Hits p q (next c d) ds

theorem crossing_before_final {p q : Point} (ds : List Dir) {c : Grid} {d : Dir} {t : ℝ}
    (gate : OpenGate c d (atTime p q t)) (outward : level c d p < level c d q)
    (tail : Hits p q (next c d) ds) : t < 1 := by
  induction ds generalizing c d t with
  | nil =>
    have hq := tail (opposite d)
    rw [level_reverse] at hq
    apply (level_time_strictMono outward).lt_iff_lt.mp
    change level c d (atTime p q t) < level c d (atTime p q 1)
    rw [gate.1, level_atTime]
    linarith
  | cons side es ih =>
    obtain ⟨⟨u,hu,he⟩,hs⟩ := tail
    exact lt_trans (ordered (entered_of_cross gate outward) hu he) (ih hu he hs)

theorem trace_of_hits {p q : Point} (ds : List Dir) {c : Grid} {lo : ℝ}
    (entered : Entry p q c lo) (h : Hits p q c ds) : Trace p q c lo ds := by
  induction ds generalizing c lo with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨⟨t,gate,outward⟩,tail⟩ := h
    exact ⟨t, ordered entered gate outward, crossing_before_final ds gate outward tail,
      gate, outward, ih (entered_of_cross gate outward) tail⟩

theorem hits_of_trace {p q : Point} (ds : List Dir) {c : Grid} {lo : ℝ}
    (h : Trace p q c lo ds) : Hits p q c ds := by
  induction ds generalizing c lo with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨t,_,_,gate,outward,tail⟩ := h
    exact ⟨⟨t,gate,outward⟩,ih tail⟩

theorem trace_iff_hits {p q : Point} {c : Grid} (hp : Inside c p) (ds : List Dir) :
    Trace p q c 0 ds ↔ Hits p q c ds := by
  refine ⟨hits_of_trace ds, trace_of_hits ds ?_⟩
  intro d _
  simpa [atTime] using hp d

end Hex473013.Portals



namespace Hex473013.Portals

def ccw : Dir → Dir
  | .e => .ne | .ne => .nw | .nw => .w
  | .w => .sw | .sw => .se | .se => .e

def cw : Dir → Dir
  | .e => .se | .ne => .e | .nw => .ne
  | .w => .nw | .sw => .w | .se => .sw

/-- In the positively oriented lattice basis, the left endpoint as seen
from the old centre looking towards its neighbour. -/
def left (c : Grid) (d : Dir) : Point :=
  let a : Point := match d with
    | .e => (2,2) | .ne => (-2,4) | .nw => (-4,2)
    | .w => (-2,-2) | .sw => (2,-4) | .se => (4,-2)
  (6*(c.1 : ℝ)+a.1, 6*(c.2 : ℝ)+a.2)

def right (c : Grid) (d : Dir) : Point := left c (cw d)

def detSide (p q x : Point) : ℝ :=
  (q.1-p.1)*(x.2-p.2) - (q.2-p.2)*(x.1-p.1)

def Split (p q : Point) (c : Grid) (d : Dir) : Prop :=
  0 < detSide p q (left c d) ∧ detSide p q (right c d) < 0

theorem det_difference (p q : Point) (c : Grid) (d : Dir) :
    detSide p q (left c d) - detSide p q (right c d) =
      2 * (level c d q - level c d p) := by
  cases d <;> simp [detSide, left, right, cw, level, step] <;> ring

theorem det_interp (p q a b : Point) (t : ℝ) :
    detSide p q (atTime a b t) = (1-t)*detSide p q a + t*detSide p q b := by
  simp only [detSide, atTime]
  ring

theorem det_on_line (p q : Point) (t : ℝ) : detSide p q (atTime p q t) = 0 := by
  simp only [detSide, atTime]
  ring

theorem exists_parameter {p q x : Point} (hn : p ≠ q) (hz : detSide p q x = 0) :
    ∃ t : ℝ, atTime p q t = x := by
  unfold detSide at hz
  by_cases hx : q.1 - p.1 = 0
  · have hy : q.2 - p.2 ≠ 0 := by
      intro he
      apply hn
      apply Prod.ext <;> linarith
    have hxp : q.1 = p.1 := by linarith
    rw [hxp, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hz
    have hx' : x.1 = p.1 := by rcases hz with hh | hh <;> first | contradiction | linarith
    refine ⟨(x.2-p.2)/(q.2-p.2), ?_⟩
    apply Prod.ext
    · simp [atTime, hxp, hx']; ring
    · change (1-_) * _ + _ * _ = _
      field_simp [hy]
      ring
  · refine ⟨(x.1-p.1)/(q.1-p.1), ?_⟩
    apply Prod.ext
    · change (1-_) * _ + _ * _ = _
      field_simp [hx]
      ring
    · change (1-_) * _ + _ * _ = _
      field_simp [hx]
      nlinarith only [hz]

theorem open_gate_at_fraction (c : Grid) (d : Dir) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    OpenGate c d (atTime (right c d) (left c d) s) := by
  constructor
  · cases d <;> simp [atTime, right, left, cw, level, step] <;> ring
  · intro e he
    cases d <;> cases e <;> norm_num [atTime, right, left, cw, level, step] at * <;> nlinarith

theorem fraction_of_open_gate {c : Grid} {d : Dir} {x : Point} (hg : OpenGate c d x) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ atTime (right c d) (left c d) s = x := by
  have hl := hg.2 (ccw d) (by cases d <;> decide)
  have hr := hg.2 (cw d) (by cases d <;> decide)
  have he := hg.1
  refine ⟨level c (ccw d) x / 6, ?_, ?_, ?_⟩
  · cases d <;> norm_num [level, ccw, cw, step] at * <;> linarith
  · linarith
  · apply Prod.ext <;> cases d <;>
      norm_num [atTime, right, left, level, ccw, cw, step] at * <;> nlinarith

theorem hit_iff_split (p q : Point) (c : Grid) (d : Dir) :
    (∃ t : ℝ, OpenGate c d (atTime p q t) ∧ level c d p < level c d q) ↔
      Split p q c d := by
  have hdiff := det_difference p q c d
  constructor
  · rintro ⟨t,gate,ho⟩
    obtain ⟨s,h0,h1,hs⟩ := fraction_of_open_gate gate
    have hh := congrArg (detSide p q) hs
    rw [det_interp, det_on_line] at hh
    have hpos : 0 < detSide p q (left c d) - detSide p q (right c d) := by linarith
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h1) hpos]
    · nlinarith [mul_pos h0 hpos]
  · rintro ⟨hl,hr⟩
    have hp : 0 < detSide p q (left c d) - detSide p q (right c d) := by linarith
    let s := - detSide p q (right c d) / (detSide p q (left c d)-detSide p q (right c d))
    have hs0 : 0 < s := div_pos (neg_pos.mpr hr) hp
    have hs1 : s < 1 := (div_lt_one hp).2 (by linarith)
    have hz : detSide p q (atTime (right c d) (left c d) s) = 0 := by
      rw [det_interp]
      dsimp [s]
      field_simp [ne_of_gt hp]
      ring
    have ho : level c d p < level c d q := by linarith
    have hn : p ≠ q := by intro h; subst q; exact (lt_irrefl _) ho
    obtain ⟨t,ht⟩ := exists_parameter hn hz
    exact ⟨t, ht ▸ open_gate_at_fraction c d hs0 hs1, ho⟩

end Hex473013.Portals



namespace HexEndpoints
open Hex473013

private theorem shift (c : Grid) (d : Dir) (p q : Point) (t h : ℝ) :
    level c d (atTime p q (t+h)) =
    level c d (atTime p q t) + h*(level c d q - level c d p) := by
  simp only [level, atTime]
  ring

private theorem small {x : ℝ} (m : ℝ) (hx : x < 6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, |h| < ε → x+h*m < 6 := by
  have hm : 0 < |m|+1 := by linarith [abs_nonneg m]
  refine ⟨(6-x)/(|m|+1), div_pos (by linarith) hm, ?_⟩
  intro h hh
  have hh' := (lt_div_iff₀ hm).mp hh
  have hb : h*m ≤ |h| * (|m|+1) := calc
    h*m ≤ |h*m| := le_abs_self _
    _ = |h| * |m| := abs_mul _ _
    _ ≤ |h| * (|m|+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

private theorem uniform {c : Grid} {d : Dir} {p q : Point} {t : ℝ}
    (gate : OpenGate c d (atTime p q t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, |h| < ε →
      ∀ e : Dir, e ≠ d → level c e (atTime p q (t+h)) < 6 := by
  have aux (ds : List Dir) : ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, |h| < ε →
      ∀ e ∈ ds, e ≠ d → level c e (atTime p q (t+h)) < 6 := by
    induction ds with
    | nil => exact ⟨1,by norm_num,by simp⟩
    | cons e ds ih =>
      obtain ⟨ε,hε,rest⟩ := ih
      by_cases he : e = d
      · subst e
        exact ⟨ε,hε,by simpa using rest⟩
      · obtain ⟨η,hη,one⟩ := small (level c e q-level c e p) (gate.2 e he)
        refine ⟨min ε η, lt_min hε hη, ?_⟩
        intro h hh f hf hfd
        rcases List.mem_cons.mp hf with rfl | hf
        · rw [shift]
          exact one h (lt_of_lt_of_le hh (min_le_right _ _))
        · exact rest h (lt_of_lt_of_le hh (min_le_left _ _)) f hf hfd
  obtain ⟨ε,hε,h⟩ := aux [.e,.ne,.nw,.w,.sw,.se]
  refine ⟨ε,hε,fun s hs f hf => h s hs f ?_ hf⟩
  cases f <;> simp

theorem before {c : Grid} {d : Dir} {p q : Point} {t : ℝ}
    (gate : OpenGate c d (atTime p q t)) (outward : level c d p < level c d q) :
    ∃ a : ℝ, a < t ∧ Inside c (atTime p q a) := by
  obtain ⟨ε,hε,h⟩ := uniform gate
  have hh : 0 < ε/2 := by linarith
  refine ⟨t + -(ε/2), by linarith, ?_⟩
  intro f
  by_cases he : f = d
  · subst f
    rw [shift,gate.1]
    linarith only [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) (sub_pos.mpr outward)]
  · exact h _ (by rw [abs_neg,abs_of_pos hh]; linarith) f he

theorem afterInward {c : Grid} {d : Dir} {p q : Point} {t : ℝ}
    (gate : OpenGate c d (atTime p q t)) (inward : level c d q < level c d p) :
    ∃ b : ℝ, t < b ∧ Inside c (atTime p q b) := by
  obtain ⟨ε,hε,h⟩ := uniform gate
  have hh : 0 < ε/2 := by linarith
  refine ⟨t + ε/2, by linarith, ?_⟩
  intro f
  by_cases he : f = d
  · subst f
    rw [shift,gate.1]
    linarith only [mul_neg_of_pos_of_neg hh (sub_neg.mpr inward)]
  · exact h _ (by rw [abs_of_pos hh]; linarith) f he

end HexEndpoints


namespace Hex473013.Portals

def lastCell (c : Grid) : List Dir → Grid
  | [] => c
  | d :: ds => lastCell (next c d) ds

/-- Strict side-of-line tests for a fixed gallery, with no endpoint or
crossing-time conditions. -/
def Splits (p q : Point) (c : Grid) : List Dir → Prop
  | [] => True
  | d :: ds => Split p q c d ∧ Splits p q (next c d) ds

theorem hits_iff_splits (p q : Point) (c : Grid) (ds : List Dir) :
    Hits p q c ds ↔ Splits p q c ds ∧ Inside (lastCell c ds) q := by
  induction ds generalizing c with
  | nil => simp [Hits, Splits, lastCell]
  | cons d ds ih => rw [Hits, Splits, lastCell, hit_iff_split, ih, and_assoc]

theorem det_reparam (p q x : Point) (a b : ℝ) :
    detSide (atTime p q a) (atTime p q b) x = (b-a) * detSide p q x := by
  simp only [detSide, atTime]
  ring

theorem splits_reparam {p q : Point} {a b : ℝ} (hab : a < b) (c : Grid) (ds : List Dir)
    (h : Splits p q c ds) : Splits (atTime p q a) (atTime p q b) c ds := by
  induction ds generalizing c with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨⟨hl,hr⟩,ht⟩ := h
    refine ⟨⟨?_,?_⟩, ih _ ht⟩
    · rw [det_reparam]
      exact mul_pos (sub_pos.mpr hab) hl
    · rw [det_reparam]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) hr

def BeforeProperty : Prop := ∀ {c : Grid} {d : Dir} {p q : Point} {t : ℝ},
  OpenGate c d (atTime p q t) → level c d p < level c d q →
  ∃ a : ℝ, a < t ∧ Inside c (atTime p q a)

def AfterInwardProperty : Prop := ∀ {c : Grid} {d : Dir} {p q : Point} {t : ℝ},
  OpenGate c d (atTime p q t) → level c d q < level c d p →
  ∃ b : ℝ, t < b ∧ Inside c (atTime p q b)

theorem extend_tail (afterInward : AfterInwardProperty)
    {p q : Point} (ds : List Dir) {c : Grid} {d : Dir} {t : ℝ}
    (hg : OpenGate c d (atTime p q t)) (ho : level c d p < level c d q)
    (hs : Splits p q (next c d) ds) :
    ∃ b : ℝ, t < b ∧ Inside (lastCell (next c d) ds) (atTime p q b) := by
  induction ds generalizing c d t with
  | nil =>
    apply afterInward (gate_reverse hg)
    rw [level_reverse, level_reverse]
    linarith
  | cons side ds ih =>
    obtain ⟨first,tail⟩ := hs
    obtain ⟨u,hu,hou⟩ := (hit_iff_split _ _ _ _).mpr first
    obtain ⟨b,hub,hb⟩ := ih hu hou tail
    exact ⟨b,lt_trans (ordered (entered_of_cross hg ho) hu hou) hub,hb⟩

theorem eq_lastCell {g : Element} {c : Grid} (hc : g.1 = c) (ds : List Dir) :
    (transport c g ds).1 = lastCell c ds := by
  induction ds generalizing c g with
  | nil => exact hc
  | cons d ds ih =>
    apply ih
    simp [applyMirror,mirror,next,hc]

private theorem gallery_iff_splits_aux (before : BeforeProperty) (afterInward : AfterInwardProperty)
    (c : Grid) (ds : List Dir) :
    (∃ p q : Point, Inside c p ∧ Trace p q c 0 ds) ↔ ∃ p q : Point, Splits p q c ds := by
  constructor
  · rintro ⟨p,q,hp,ht⟩
    exact ⟨p,q,((hits_iff_splits p q c ds).mp ((trace_iff_hits hp ds).mp ht)).1⟩
  · rintro ⟨p,q,hs⟩
    cases ds with
    | nil =>
      let x : Point := (6*(c.1 : ℝ),6*(c.2 : ℝ))
      have hx : Inside c x := by intro d; simp [level,x]
      exact ⟨x,x,hx,hx⟩
    | cons d ds =>
      obtain ⟨t,hg,ho⟩ := (hit_iff_split _ _ _ _).mpr hs.1
      obtain ⟨a,hat,ha⟩ := before hg ho
      obtain ⟨b,htb,hb⟩ := extend_tail afterInward ds hg ho hs.2
      refine ⟨atTime p q a, atTime p q b, ha, (trace_iff_hits ha _).mpr ?_⟩
      exact (hits_iff_splits _ _ c (d :: ds)).mpr
        ⟨splits_reparam (lt_trans hat htb) c (d :: ds) hs,hb⟩

theorem realized_iff_splits_of_endpoints (before : BeforeProperty)
    (afterInward : AfterInwardProperty) (w : Element) :
    Realized w ↔ ∃ ds : List Dir, transport (0,0) ident ds = w ∧
      ∃ p q : Point, Splits p q (0,0) ds := by
  constructor
  · rintro ⟨p,q,ds,hp,_,ht,hw⟩
    exact ⟨ds,hw,(gallery_iff_splits_aux before afterInward _ ds).mp ⟨p,q,hp,ht⟩⟩
  · rintro ⟨ds,hw,hs⟩
    obtain ⟨p,q,hp,ht⟩ := (gallery_iff_splits_aux before afterInward _ ds).mpr hs
    have hq := ((hits_iff_splits p q (0,0) ds).mp (hits_of_trace ds ht)).2
    have hc := eq_lastCell (g := ident) (c := (0,0)) rfl ds
    rw [hw] at hc
    exact ⟨p,q,ds,hp,hc ▸ hq,ht,hw⟩

/-- The very same word supplies both the geometric trace and the strict
portal constraints. The endpoints of the realized segment lie strictly
inside its initial and terminal rooms. -/
theorem gallery_iff_splits (c : Grid) (ds : List Dir) :
    (∃ p q : Point, Inside c p ∧ Inside (lastCell c ds) q ∧ Trace p q c 0 ds) ↔
      ∃ p q : Point, Splits p q c ds := by
  have h := gallery_iff_splits_aux (@HexEndpoints.before) (@HexEndpoints.afterInward) c ds
  constructor
  · rintro ⟨p,q,hp,_,ht⟩
    exact h.mp ⟨p,q,hp,ht⟩
  · intro hs
    obtain ⟨p,q,hp,ht⟩ := h.mpr hs
    exact ⟨p,q,hp,((hits_iff_splits _ _ _ _).mp (hits_of_trace ds ht)).2,ht⟩

theorem realized_iff_splits (w : Element) :
    Realized w ↔ ∃ ds : List Dir, transport (0,0) ident ds = w ∧
      ∃ p q : Point, Splits p q (0,0) ds :=
  realized_iff_splits_of_endpoints (@HexEndpoints.before) (@HexEndpoints.afterInward) w

end Hex473013.Portals



namespace Hex473013

private def eastSpeed (p q : Point) : ℝ := 2*(q.1-p.1) + (q.2-p.2)
private def northEastSpeed (p q : Point) : ℝ := (q.1-p.1) + 2*(q.2-p.2)

private def rising (A B : ℝ) : Dir → Prop
  | .e => 0 < A | .ne => 0 < B | .nw => A < B
  | .w => A < 0 | .sw => B < 0 | .se => B < A

private theorem level_rising {c : Grid} {p q : Point} {d : Dir}
    (h : level c d p < level c d q) : rising (eastSpeed p q) (northEastSpeed p q) d := by
  cases d <;> norm_num [rising, eastSpeed, northEastSpeed, level, step] at * <;> linarith


/-- Rank the three speeds 0,A,B. Tied speeds do not permit the tied direction. -/
private theorem rank_speeds (A B : ℝ) : ∃ a b : ℤ, |a| ≤ 2 ∧ |b| ≤ 2 ∧
    ∀ d : Dir, rising A B d → 1 ≤ a*(step d).1 + b*(step d).2 := by
  rcases le_total 0 A with ha | ha
  · rcases le_total A B with hab | hab
    · refine ⟨1,2,?_⟩
      refine ⟨by decide, by decide, ?_⟩
      intro d hd
      cases d <;> norm_num [rising, step] at * <;> linarith
    · rcases le_total 0 B with hb | hb
      · refine ⟨2,1,?_⟩
        refine ⟨by decide, by decide, ?_⟩
        intro d hd
        cases d <;> norm_num [rising, step] at * <;> linarith
      · refine ⟨1,-1,?_⟩
        refine ⟨by decide, by decide, ?_⟩
        intro d hd
        cases d <;> norm_num [rising, step] at * <;> linarith
  · rcases le_total 0 B with hb | hb
    · refine ⟨-1,1,?_⟩
      refine ⟨by decide, by decide, ?_⟩
      intro d hd
      cases d <;> norm_num [rising, step] at * <;> linarith
    · rcases le_total A B with hab | hab
      · refine ⟨-2,-1,?_⟩
        refine ⟨by decide, by decide, ?_⟩
        intro d hd
        cases d <;> norm_num [rising, step] at * <;> linarith
      · refine ⟨-1,-2,?_⟩
        refine ⟨by decide, by decide, ?_⟩
        intro d hd
        cases d <;> norm_num [rising, step] at * <;> linarith

theorem trace_potential (p q : Point) : ∃ a b : ℤ, |a| ≤ 2 ∧ |b| ≤ 2 ∧
    ∀ (c : Grid) (d : Dir), level c d p < level c d q →
    1 ≤ a*(step d).1 + b*(step d).2 := by
  obtain ⟨a,b,ha,hb,h⟩ := rank_speeds (eastSpeed p q) (northEastSpeed p q)
  exact ⟨a,b,ha,hb,fun _ d hd => h d (level_rising hd)⟩

private def height (a b : ℤ) (c : Grid) := a*c.1 + b*c.2

private theorem height_next (a b : ℤ) (c : Grid) (d : Dir) :
    height a b (next c d) = height a b c + (a*(step d).1 + b*(step d).2) := by
  unfold height next
  dsimp
  ring

theorem mirror_center {g : Element} {c : Grid} (hc : g.1 = c) (d : Dir) :
    (applyMirror c d g).1 = next c d := by simp [applyMirror,mirror,next,hc]

private theorem trace_telescope {p q : Point} {a b : ℤ}
    (h : ∀ (c : Grid) (d : Dir), level c d p < level c d q →
      1 ≤ a*(step d).1 + b*(step d).2)
    {ds : List Dir} {c : Grid} {g : Element} {lo : ℝ} (hc : g.1 = c)
    (ht : Trace p q c lo ds) : (ds.length : ℤ) ≤
      height a b (transport c g ds).1 - height a b c := by
  induction ds generalizing c g lo with
  | nil => simp [transport,hc]
  | cons d ds ih =>
    obtain ⟨t,_,_,_,hd,htail⟩ := ht
    have tail := ih (mirror_center hc d) htail
    have inc := h c d hd
    rw [height_next] at tail
    simp only [transport,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

/-- Trace length is bounded by the coordinate displacement of its two room centres. -/
theorem trace_length_bound {ds : List Dir} {c : Grid} {g : Element} {p q : Point} {lo : ℝ}
    (hc : g.1 = c) (ht : Trace p q c lo ds) : ds.length ≤ 2 *
    (((transport c g ds).1.1 - c.1).natAbs + ((transport c g ds).1.2 - c.2).natAbs) := by
  obtain ⟨a,b,ha,hb,hincr⟩ := trace_potential p q
  have hl := trace_telescope hincr hc ht
  let x := (transport c g ds).1.1 - c.1
  let y := (transport c g ds).1.2 - c.2
  have heq : height a b (transport c g ds).1 - height a b c = a*x + b*y := by
    dsimp [height,x,y]; ring
  rw [heq] at hl
  have hh : (ds.length : ℤ) ≤ 2*(|x|+|y|) := calc
    (ds.length : ℤ) ≤ a*x + b*y := hl
    _ ≤ |a*x + b*y| := le_abs_self _
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * |x| + 2 * |y| := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    _ = _ := by ring
  change ds.length ≤ 2 * (x.natAbs + y.natAbs)
  exact_mod_cast (show (ds.length : ℤ) ≤ 2 * ((x.natAbs : ℤ) + (y.natAbs : ℤ)) by
    simpa only [Int.natCast_natAbs] using hh)

theorem home_trace_length_bound {ds : List Dir} {p q : Point} {w : Element}
    (ht : Trace p q (0,0) 0 ds) (hg : transport (0,0) ident ds = w) :
    ds.length ≤ 2 * (w.1.1.natAbs + w.1.2.natAbs) := by
  have h := trace_length_bound (c := (0,0)) (g := ident) rfl ht
  simpa only [hg,sub_zero] using h

theorem realized_same_room {g : Element} (h : Realized g) (hc : g.1 = (0,0)) : g = ident := by
  obtain ⟨p,q,ds,_,_,ht,hg⟩ := h
  have hl := home_trace_length_bound ht hg
  rw [hc] at hl
  have hnil : ds = [] := List.length_eq_zero_iff.mp (by simpa using hl)
  subst ds
  exact hg.symm


end Hex473013


namespace HexDecision
open Hex473013 HexClassifier

def lefts (c : Grid) : List Dir → List Grid
  | [] => []
  | d :: ds => vertex c (gateOffsets d).1 :: lefts (next c d) ds

def rights (c : Grid) : List Dir → List Grid
  | [] => []
  | d :: ds => vertex c (gateOffsets d).2 :: rights (next c d) ds

def good (w : Element) (ds : List Dir) : Bool :=
  decide (transport (0,0) ident ds = w) && separated (lefts (0,0) ds) (rights (0,0) ds)

/-- Enumerate words of length at most n, returning early on success. -/
def boundedAny (n : ℕ) (f : List Dir → Bool) : Bool :=
  match n with
  | 0 => f []
  | k+1 => f [] || directions.any fun d => boundedAny k (fun ds => f (d :: ds))

theorem boundedAny_correct (n : ℕ) (f : List Dir → Bool) :
    boundedAny n f = true ↔ ∃ ds, ds.length ≤ n ∧ f ds = true := by
  induction n generalizing f with
  | zero =>
    simp [boundedAny]
  | succ n ih =>
    simp only [boundedAny, Bool.or_eq_true, List.any_eq_true, ih]
    constructor
    · rintro (hnil | ⟨d, _, ds, hl, hf⟩)
      · exact ⟨[], by simp, hnil⟩
      · exact ⟨d :: ds, by simpa using hl, hf⟩
    · rintro ⟨ds, hl, hf⟩
      cases ds with
      | nil => exact Or.inl hf
      | cons d ds =>
        exact Or.inr ⟨d, by cases d <;> simp [directions], ds, by simpa using hl, hf⟩

def test (w : Element) : Bool :=
  boundedAny (2*(w.1.1.natAbs+w.1.2.natAbs)) (good w)

end HexDecision


namespace HexDecision
open Hex473013 Hex473013.Portals HexClassifier HexArithmetic

def realPoint (z : Grid) : Point := ((z.1 : ℝ), (z.2 : ℝ))

theorem leftVertex (c : Grid) (d : Dir) :
    realPoint (vertex c (gateOffsets d).1) = left c d := by
  cases d <;> simp [realPoint,vertex,gateOffsets,left]

theorem rightVertex (c : Grid) (d : Dir) :
    realPoint (vertex c (gateOffsets d).2) = right c d := by
  cases d <;> simp [realPoint,vertex,gateOffsets,left,right,cw]

def marked (p q : Point) (c : Grid) (ds : List Dir) : Prop :=
  (∀ l ∈ lefts c ds, 0 < detSide p q (realPoint l)) ∧
  (∀ r ∈ rights c ds, detSide p q (realPoint r) < 0)

private theorem realizeForm (a b h : ℝ) (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ p q : Point, ∀ z : Point, detSide p q z = a*z.1+b*z.2-h := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := nz.resolve_left (by simp)
    refine ⟨(0,h/b), (b,h/b), fun z => ?_⟩
    simp only [detSide]
    field_simp [hb]
    ring
  · refine ⟨(h/a,0), (h/a+b,-a), fun z => ?_⟩
    simp only [detSide]
    field_simp [ha]
    ring

theorem separated_iff_marked (c : Grid) (ds : List Dir) :
    separated (lefts c ds) (rights c ds) = true ↔ ∃ p q, marked p q c ds := by
  rw [separated_iff_line]
  constructor
  · rintro ⟨a,b,h,hL,hR⟩
    cases ds with
    | nil => exact ⟨(0,0),(1,0),by simp [marked,lefts,rights]⟩
    | cons d ds =>
      have h1 := hL (vertex c (gateOffsets d).1) (by simp [lefts])
      have h2 := hR (vertex c (gateOffsets d).2) (by simp [rights])
      have hn : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! hz
        simp [hz.1,hz.2] at h1 h2
        linarith
      obtain ⟨p,q,hform⟩ := realizeForm a b h hn
      refine ⟨p,q, ?_, ?_⟩
      · intro l hl
        rw [hform]
        exact sub_pos.mpr (hL l hl)
      · intro r hr
        rw [hform]
        exact sub_neg.mpr (hR r hr)
  · rintro ⟨p,q,hL,hR⟩
    refine ⟨p.2-q.2, q.1-p.1, (p.2-q.2)*p.1+(q.1-p.1)*p.2, ?_, ?_⟩
    · intro l hl
      have hh := hL l hl
      simp only [detSide,realPoint] at hh
      linarith only [hh]
    · intro r hr
      have hh := hR r hr
      simp only [detSide,realPoint] at hh
      linarith only [hh]

end HexDecision


namespace HexDecision
open Hex473013 Hex473013.Portals HexClassifier

theorem marked_iff_splits (p q : Point) (c : Grid) (ds : List Dir) :
    marked p q c ds ↔ Splits p q c ds := by
  induction ds generalizing c with
  | nil => simp [marked,lefts,rights,Splits]
  | cons d ds ih =>
    rw [Splits, ← ih]
    simp only [marked,lefts,rights,List.forall_mem_cons,leftVertex,rightVertex,Split]
    tauto

/-- Correctness of the integer-only test for this *specified* gallery. -/
theorem good_correct (w : Element) (ds : List Dir) :
    good w ds = true ↔ ∃ p q : Point, Inside (0,0) p ∧ Inside w.1 q ∧
      Trace p q (0,0) 0 ds ∧ transport (0,0) ident ds = w := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,separated_iff_marked]
  constructor
  · rintro ⟨hg,p,q,hmark⟩
    have hs := (marked_iff_splits _ _ _ _).mp hmark
    obtain ⟨u,v,hu,hv,ht⟩ := (gallery_iff_splits (0,0) ds).mpr ⟨p,q,hs⟩
    have hc := eq_lastCell (c := (0,0)) (g := ident) rfl ds
    rw [hg] at hc
    exact ⟨u,v,hu,hc.symm ▸ hv,ht,hg⟩
  · rintro ⟨p,q,hp,hq,ht,hg⟩
    have hc := eq_lastCell (c := (0,0)) (g := ident) rfl ds
    rw [hg] at hc
    obtain ⟨u,v,hs⟩ := (gallery_iff_splits (0,0) ds).mp ⟨p,q,hp,hc ▸ hq,ht⟩
    exact ⟨hg,u,v,(marked_iff_splits _ _ _ _).mpr hs⟩

/-- The finite executable test recognizes exactly the frozen geometric predicate. -/
theorem test_correct (w : Element) : test w = true ↔ Realized w := by
  rw [test,boundedAny_correct]
  constructor
  · rintro ⟨ds,_,hg⟩
    obtain ⟨p,q,hp,hq,ht,hw⟩ := (good_correct w ds).mp hg
    exact ⟨p,q,ds,hp,hq,ht,hw⟩
  · rintro ⟨p,q,ds,hp,hq,ht,hw⟩
    exact ⟨ds,home_trace_length_bound ht hw,(good_correct w ds).mpr ⟨p,q,hp,hq,ht,hw⟩⟩

/-- A total function on precisely the encoding used in the reviewed statement. -/
def encodedTest (n : ℕ) : Bool :=
  match Encodable.decode (α := Element) n with
  | none => false
  | some w => test w

theorem encoded_correct (w : Element) :
    encodedTest (Encodable.encode w) = true ↔ Realized w := by
  unfold encodedTest
  rw [Encodable.encodek]
  exact test_correct w

theorem statement_of_computable (h : Computable encodedTest) : Statement :=
  ⟨⟨encodedTest,h,fun w _ => encoded_correct w⟩⟩

end HexDecision


namespace Hex473013.Effective

/-- Read both coordinates of the destination centre from the exact frozen encoding. -/
def encodedFuel (n : ℕ) : ℕ :=
  let c := n.unpair.1.unpair
  2 * (Nat.div2 (c.1+1) + Nat.div2 (c.2+1))

private theorem size_decode (z : ℤ) : Nat.div2 (Encodable.encode z + 1) = z.natAbs := by
  cases z with
  | ofNat n => change Nat.div2 (2*n+1) = n; rw [Nat.div2_val]; omega
  | negSucc n => change Nat.div2 (2*n+1+1) = n+1; rw [Nat.div2_val]; omega

theorem encodedFuel_eq (w : Element) : encodedFuel (Encodable.encode w) =
    2 * (w.1.1.natAbs + w.1.2.natAbs) := by
  rcases w with ⟨⟨x,y⟩,rest⟩
  simp only [encodedFuel, Encodable.encode_prod_val, Nat.unpair_pair, size_decode]

theorem computable_encodedFuel : Computable encodedFuel := by
  have centre : Primrec (fun n : ℕ => n.unpair.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have x := Primrec.nat_div2.comp (Primrec.succ.comp (Primrec.fst.comp centre))
  have y := Primrec.nat_div2.comp (Primrec.succ.comp (Primrec.snd.comp centre))
  exact (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp x y)).to_comp

def digit : Dir → ℕ
  | .e => 1 | .ne => 2 | .nw => 3 | .w => 4 | .sw => 5 | .se => 6

def wordCode : List Dir → ℕ
  | [] => 0
  | d :: ds => 6 * wordCode ds + digit d

def wordBound (length : ℕ) : ℕ := Nat.rec 0 (fun _ z => 6*z+6) length

private theorem digit_bounds (d : Dir) : 1 ≤ digit d ∧ digit d ≤ 6 := by cases d <;> decide

private theorem digit_injective : Function.Injective digit := by
  intro d e h; cases d <;> cases e <;> simp_all [digit]

theorem wordCode_injective : Function.Injective wordCode := by
  intro l
  induction l with
  | nil =>
    intro r hr
    cases r with
    | nil => rfl
    | cons e es => have he := digit_bounds e; simp only [wordCode] at hr; omega
  | cons d ds ih =>
    intro r hr
    have hd := digit_bounds d
    cases r with
    | nil => simp only [wordCode] at hr; omega
    | cons e es =>
      have he := digit_bounds e
      simp only [wordCode] at hr
      exact congrArg₂ List.cons (digit_injective (by omega)) (ih (by omega))

theorem wordCode_le {ds : List Dir} {n : ℕ} (h : ds.length ≤ n) : wordCode ds ≤ wordBound n := by
  induction n generalizing ds with
  | zero => have hd : ds = [] := List.length_eq_zero_iff.mp (by omega); subst ds; rfl
  | succ n ih =>
    cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds =>
      have hi := ih (ds := ds) (by simpa using h)
      have hd := digit_bounds d
      change 6 * wordCode ds + digit d ≤ 6 * wordBound n + 6
      omega

theorem computable_wordBound : Computable wordBound := by
  apply Primrec.to_comp
  apply Primrec.nat_rec₁
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd) (Primrec.const 6)

/-- Scan the inclusive interval of word codes, taking the disjunction of its Boolean tests. -/
def scan (test : ℕ → ℕ → Bool) (x n : ℕ) : Bool :=
  Nat.rec (test x 0) (fun k old => bif old then true else test x (k+1)) n

theorem scan_iff (test : ℕ → ℕ → Bool) (x n : ℕ) :
    scan test x n = true ↔ ∃ k ≤ n, test x k = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change (bif scan test x n then true else test x (n+1)) = true ↔ _
    cases h : scan test x n with
    | true =>
      simp only [Bool.cond_true, true_iff]
      obtain ⟨k,hk,hv⟩ := ih.mp h
      exact ⟨k,by omega,hv⟩
    | false =>
      simp only [Bool.cond_false]
      constructor
      · intro hv; exact ⟨n+1,le_rfl,hv⟩
      · rintro ⟨k,hk,hv⟩
        by_cases he : k = n+1
        · simpa [he] using hv
        · have hf := ih.mpr ⟨k, by omega, hv⟩
          simp_all

def boundedTest (test : ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  scan test x (wordBound (encodedFuel x))

theorem computable_boundedTest {test : ℕ → ℕ → Bool} (ht : Computable₂ test) :
    Computable (boundedTest test) := by
  apply Computable.nat_rec (h := fun a (z : ℕ × Bool) => bif z.2 then true else test a (z.1+1))
      (computable_wordBound.comp computable_encodedFuel)
      (ht.comp Computable.id (Computable.const 0))
  exact Computable.cond (Computable.snd.comp Computable.snd) (Computable.const true)
    (ht.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))

/-- The prescribed gallery realizes this particular group element. -/
def Gallery (w : Element) (ds : List Dir) : Prop :=
  ∃ p q : Point, Inside (0,0) p ∧ Inside w.1 q ∧ Trace p q (0,0) 0 ds ∧
    transport (0,0) ident ds = w

/-- A correct computable test for one *prescribed* word suffices; the finite outer
search and the encoding of the destination-dependent search bound are certified. -/
theorem statement_of_gallery_test (test : ℕ → ℕ → Bool) (ht : Computable₂ test)
    (correct : ∀ w : Element, InW w → ∀ k : ℕ,
      test (Encodable.encode w) k = true ↔ ∃ ds, wordCode ds = k ∧ Gallery w ds) :
    Statement := by
  refine ⟨⟨boundedTest test, computable_boundedTest ht, ?_⟩⟩
  intro w hw
  change scan test _ _ = true ↔ Realized w
  rw [scan_iff]
  constructor
  · rintro ⟨k,_,hk⟩
    obtain ⟨ds,_,p,q,hp,hq,htr,hg⟩ := (correct w hw k).mp hk
    exact ⟨p,q,ds,hp,hq,htr,hg⟩
  · rintro ⟨p,q,ds,hp,hq,htr,hg⟩
    refine ⟨wordCode ds,wordCode_le ?_,(correct w hw _).mpr ⟨ds,rfl,p,q,hp,hq,htr,hg⟩⟩
    rw [encodedFuel_eq]
    exact home_trace_length_bound htr hg


end Hex473013.Effective


namespace HexDecision
open Hex473013 Hex473013.Effective HexClassifier

private def grow (ws : List (List Dir)) : List (List Dir) :=
  [] :: directions.flatMap fun d => ws.map (d :: ·)

private def words : ℕ → List (List Dir) :=
  Nat.rec [[]] (fun _ ws => grow ws)

private theorem mem_words (n : ℕ) (ds : List Dir) :
    ds ∈ words n ↔ ds.length ≤ n := by
  induction n generalizing ds with
  | zero => simp [words]
  | succ n ih =>
    change ds ∈ grow (words n) ↔ ds.length ≤ n+1
    cases ds with
    | nil => simp [grow]
    | cons d ds =>
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with he | hm
        · cases he
        obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hm
        obtain ⟨u, hu, heq⟩ := List.mem_map.mp he
        cases heq
        exact Nat.succ_le_succ ((ih _).mp hu)
      · intro hl
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        exact ⟨d, by cases d <;> simp [directions],
          List.mem_map.mpr ⟨ds,(ih _).mpr (by simpa using hl),rfl⟩⟩

private def scanWords (w : Element) (ws : List (List Dir)) : Bool :=
  ws.foldr (fun ds b => good w ds || b) false

private theorem scanWords_ok (w : Element) (ws : List (List Dir)) :
    scanWords w ws = true ↔ ∃ ds ∈ ws, good w ds = true := by
  induction ws with
  | nil => simp [scanWords]
  | cons ds ws ih =>
    change (good w ds || scanWords w ws) = true ↔ _
    simp [ih]

private def poolTest (w : Element) : Bool :=
  scanWords w (words (2*(w.1.1.natAbs+w.1.2.natAbs)))

private theorem pool_eq (w : Element) : poolTest w = test w := by
  have h : poolTest w = true ↔ test w = true := by
    simp only [poolTest, test, boundedAny_correct, scanWords_ok, mem_words]
  simpa using h

section
variable [Primcodable Dir]

private theorem prim_grow : Primrec grow := by
  have hm : Primrec₂ (fun (ws : List (List Dir)) (d : Dir) => ws.map (d :: ·)) :=
    Primrec.list_map (f := Prod.fst) (g := fun a ds => a.2 :: ds) Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_cons.comp (Primrec.const ([] : List Dir))
    (Primrec.list_flatMap (Primrec.const directions) hm)

private theorem prim_words : Primrec words :=
  Primrec.nat_rec₁ [[]] (prim_grow.comp Primrec.snd)

private theorem prim_scanWords (hg : Primrec₂ good) : Primrec₂ scanWords :=
  Primrec.list_foldr (f := Prod.snd) (g := fun _ => false)
    (h := fun a z => good a.1 z.1 || z.2)
    Primrec.snd (Primrec.const false)
    (Primrec.or.comp (hg.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

theorem test_effective (hg : Primrec₂ good) : Computable test := by
  have hf : Computable (fun w : Element => 2*(w.1.1.natAbs+w.1.2.natAbs)) :=
    (computable_encodedFuel.comp Computable.encode).of_eq encodedFuel_eq
  have hp : Computable poolTest :=
    (prim_scanWords hg).to_comp.comp Computable.id (prim_words.to_comp.comp hf)
  exact hp.of_eq pool_eq

theorem encoded_effective (hg : Primrec₂ good) :
    Computable (fun n : ℕ => match Encodable.decode (α := Element) n with
      | none => false | some w => test w) := by
  have hg' : Computable₂ (fun (_ : ℕ) (w : Element) => test w) :=
    ((test_effective hg).comp Computable.snd).to₂
  apply (Computable.option_casesOn (o := Encodable.decode (α := Element))
    (f := fun _ => false) (g := fun (_ : ℕ) (w : Element) => test w)
    Computable.decode (Computable.const false) hg').of_eq
  intro n
  cases Encodable.decode (α := Element) n <;> rfl
end

end HexDecision


namespace Hex473013.Effective

private theorem prim_view : Primrec (fun z : ℤ => Equiv.intEquivNatSumNat z) := by
  apply Primrec.encode_iff.1
  exact (@Primrec.encode ℤ _).of_eq (by intro z; cases z <;> rfl)

private theorem prim_ofNat : Primrec Int.ofNat := by
  apply Primrec.encode_iff.1
  exact Primrec.nat_double.of_eq (by intro n; rfl)

private theorem prim_negSucc : Primrec Int.negSucc := by
  apply Primrec.encode_iff.1
  exact Primrec.nat_double_succ.of_eq (by intro n; rfl)

private theorem prim_positive : Primrec Int.toNat := by
  apply (Primrec.sumCasesOn (g := fun (_ : ℤ) (n : ℕ) => n) (h := fun _ _ => 0)
    prim_view Primrec.snd (Primrec.const 0)).of_eq
  intro z; cases z <;> rfl

private theorem prim_negative : Primrec (fun z : ℤ => (-z).toNat) := by
  apply (Primrec.sumCasesOn (g := fun (_ : ℤ) (_ : ℕ) => 0) (h := fun _ n => n+1)
    prim_view (Primrec.const 0) (Primrec.succ.comp Primrec.snd).to₂).of_eq
  intro z; cases z with
  | ofNat n => change 0 = (-(n : ℤ)).toNat; omega
  | negSucc n => rfl

private theorem prim_diffNat : Primrec₂ fun x y : ℕ => (x : ℤ) - (y : ℤ) := by
  apply (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (prim_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (prim_negSucc.comp (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).of_eq
  rintro ⟨x,y⟩
  change (if y ≤ x then Int.ofNat (x-y) else Int.negSucc ((y-x).pred)) = (x : ℤ)-y
  split
  · change ((x-y : ℕ) : ℤ) = _; omega
  · rw [Int.negSucc_eq, Nat.pred_eq_sub_one]; omega

private theorem expand_signed (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega

theorem prim_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  apply (prim_diffNat.comp
    (Primrec.nat_add.comp (prim_positive.comp Primrec.fst) (prim_positive.comp Primrec.snd))
    (Primrec.nat_add.comp (prim_negative.comp Primrec.fst) (prim_negative.comp Primrec.snd))).of_eq
  rintro ⟨x,y⟩
  change (((x.toNat + y.toNat : ℕ) : ℤ) - (((-x).toNat+(-y).toNat : ℕ) : ℤ)) = x + y
  omega

theorem prim_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  apply (prim_diffNat.comp
    (Primrec.nat_add.comp (prim_positive.comp Primrec.fst) (prim_negative.comp Primrec.snd))
    (Primrec.nat_add.comp (prim_negative.comp Primrec.fst) (prim_positive.comp Primrec.snd))).of_eq
  rintro ⟨x,y⟩
  change (((x.toNat + (-y).toNat : ℕ) : ℤ) - (((-x).toNat+y.toNat : ℕ) : ℤ)) = x - y
  omega

theorem prim_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  apply (prim_diffNat.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prim_positive.comp Primrec.fst) (prim_positive.comp Primrec.snd))
      (Primrec.nat_mul.comp (prim_negative.comp Primrec.fst) (prim_negative.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prim_positive.comp Primrec.fst) (prim_negative.comp Primrec.snd))
      (Primrec.nat_mul.comp (prim_negative.comp Primrec.fst) (prim_positive.comp Primrec.snd)))).of_eq
  rintro ⟨x,y⟩
  change (((x.toNat*y.toNat + (-x).toNat*(-y).toNat : ℕ) : ℤ) -
    ((x.toNat*(-y).toNat + (-x).toNat*y.toNat : ℕ) : ℤ)) = x*y
  push_cast
  calc _ = ((x.toNat : ℤ) - (-x).toNat) * ((y.toNat : ℤ) - (-y).toNat) := by ring
       _ = _ := by rw [expand_signed, expand_signed]

theorem prim_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  apply (Primrec.nat_lt.comp
    (Primrec.nat_add.comp (prim_positive.comp Primrec.fst) (prim_negative.comp Primrec.snd))
    (Primrec.nat_add.comp (prim_negative.comp Primrec.fst) (prim_positive.comp Primrec.snd))).of_eq
  rintro ⟨x,y⟩
  change x.toNat+(-y).toNat < (-x).toNat+y.toNat ↔ x < y
  omega


end Hex473013.Effective


namespace Hex473013.Effective

def dirEquiv : Dir ≃ Fin 6 where
  toFun
    | .e => 0 | .ne => 1 | .nw => 2 | .w => 3 | .sw => 4 | .se => 5
  invFun i := match i.val with
    | 0 => .e | 1 => .ne | 2 => .nw | 3 => .w | 4 => .sw | _ => .se
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance primDir : Primcodable Dir := Primcodable.ofEquiv (Fin 6) dirEquiv
instance finiteDir : Finite Dir := Finite.of_injective _ dirEquiv.injective


end Hex473013.Effective


namespace Hex473013.Effective
open HexDecision HexClassifier

variable {α : Type*} [Primcodable α]

private theorem prim_next {c : α → Grid} {d : α → Dir} (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun x => next (c x) (d x)) := by
  have hu := (Primrec.dom_finite step).comp hd
  exact (prim_int_add.comp (Primrec.fst.comp hc) (Primrec.fst.comp hu)).pair
    (prim_int_add.comp (Primrec.snd.comp hc) (Primrec.snd.comp hu))

private theorem prim_mirror {c p : α → Grid} {d : α → Dir}
    (hc : Primrec c) (hd : Primrec d) (hp : Primrec p) :
    Primrec (fun x => mirror (c x) (d x) (p x)) := by
  have hu := (Primrec.dom_finite step).comp hd
  have ux := Primrec.fst.comp hu
  have uy := Primrec.snd.comp hu
  have px := Primrec.fst.comp hp
  have py := Primrec.snd.comp hp
  have dx := prim_int_sub.comp px (Primrec.fst.comp hc)
  have dy := prim_int_sub.comp py (Primrec.snd.comp hc)
  have a := prim_int_add.comp (prim_int_mul.comp (Primrec.const 2) ux) uy
  have b := prim_int_add.comp ux (prim_int_mul.comp (Primrec.const 2) uy)
  have k := prim_int_sub.comp (Primrec.const 1)
    (prim_int_add.comp (prim_int_mul.comp a dx) (prim_int_mul.comp b dy))
  exact (prim_int_add.comp px (prim_int_mul.comp k ux)).pair
    (prim_int_add.comp py (prim_int_mul.comp k uy))

private theorem prim_reflect {c : α → Grid} {d : α → Dir} {g : α → Element}
    (hc : Primrec c) (hd : Primrec d) (hg : Primrec g) :
    Primrec (fun x => applyMirror (c x) (d x) (g x)) :=
  (prim_mirror hc hd (Primrec.fst.comp hg)).pair
    ((prim_mirror hc hd (Primrec.fst.comp (Primrec.snd.comp hg))).pair
    (prim_mirror hc hd (Primrec.snd.comp (Primrec.snd.comp hg))))

private theorem prim_vertex {c offset : α → Grid} (hc : Primrec c) (ho : Primrec offset) :
    Primrec (fun x => vertex (c x) (offset x)) :=
  (prim_int_add.comp (prim_int_mul.comp (Primrec.const 6) (Primrec.fst.comp hc)) (Primrec.fst.comp ho)).pair
  (prim_int_add.comp (prim_int_mul.comp (Primrec.const 6) (Primrec.snd.comp hc)) (Primrec.snd.comp ho))

private abbrev WalkState := Grid × Element × List Grid × List Grid

private def advance (s : WalkState) (d : Dir) : WalkState :=
  (next s.1 d, applyMirror s.1 d s.2.1, vertex s.1 (gateOffsets d).1 :: s.2.2.1,
   vertex s.1 (gateOffsets d).2 :: s.2.2.2)

private theorem prim_advance : Primrec₂ advance := by
  let c : WalkState × Dir → Grid := fun z => z.1.1
  have hc : Primrec c := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun z : WalkState × Dir => z.2) := Primrec.snd
  have hg : Primrec (fun z : WalkState × Dir => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hls : Primrec (fun z : WalkState × Dir => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hrs : Primrec (fun z : WalkState × Dir => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ho := (Primrec.dom_finite gateOffsets).comp hd
  exact (prim_next hc hd).pair ((prim_reflect hc hd hg).pair
    ((Primrec.list_cons.comp (prim_vertex hc (Primrec.fst.comp ho)) hls).pair
     (Primrec.list_cons.comp (prim_vertex hc (Primrec.snd.comp ho)) hrs)))

private theorem walk_spec (c : Grid) (g : Element) (ls rs : List Grid) (ds : List Dir) :
    let s := ds.foldl advance (c,g,ls,rs)
    s.2.1 = transport c g ds ∧ s.2.2.1 = (lefts c ds).reverse ++ ls ∧
      s.2.2.2 = (rights c ds).reverse ++ rs := by
  induction ds generalizing c g ls rs with
  | nil => simp [transport,lefts,rights]
  | cons d ds ih =>
    simpa [advance, transport, lefts, rights, List.reverse_cons, List.append_assoc] using
      ih (next c d) (applyMirror c d g) (vertex c (gateOffsets d).1 :: ls)
        (vertex c (gateOffsets d).2 :: rs)

/-- A single left fold computes the group action and the two chronological gate lists. -/
theorem prim_good (hsep : Primrec₂ separated) : Primrec₂ good := by
  let walk : Element × List Dir → WalkState := fun z => z.2.foldl advance ((0,0),ident,[],[])
  have hw : Primrec walk := Primrec.list_foldl (h := fun _ p => advance p.1 p.2)
    Primrec.snd (Primrec.const ((0,0),ident,[],[])) (prim_advance.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hge := Primrec.fst.comp (Primrec.snd.comp hw)
  have hls := Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw)))
  have hrs := Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw)))
  apply (Primrec.and.comp (Primrec.eq.decide.comp hge Primrec.fst) (hsep.comp hls hrs)).of_eq
  rintro ⟨w,ds⟩
  obtain ⟨hg,hl,hr⟩ := walk_spec (0,0) ident [] [] ds
  change (decide ((ds.foldl advance ((0,0),ident,[],[])).2.1 = w) && separated
      (ds.foldl advance ((0,0),ident,[],[])).2.2.1.reverse
      (ds.foldl advance ((0,0),ident,[],[])).2.2.2.reverse) = good w ds
  simp [good,hg,hl,hr]


end Hex473013.Effective


namespace Hex473013.Effective
open HexClassifier

private theorem all_fold {β : Type*} (l : List β) (f : β → Bool) :
    l.foldr (fun b s => f b && s) true = l.all f := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

/-- Boolean universal check over an input-dependent finite list and predicate. -/
theorem prim_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {rows : α → List β} {test : α → β → Bool}
    (hr : Primrec rows) (ht : Primrec₂ test) :
    Primrec fun a => (rows a).all (test a) := by
  refine (Primrec.list_foldr (h := fun a bs => test a bs.1 && bs.2)
    hr (Primrec.const true) ?_).of_eq (fun a => all_fold _ _)
  exact (Primrec.and.comp (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂

private theorem prim_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x := by
  apply (hp.not.or hq).of_eq
  intro x
  by_cases hx : p x <;> simp [hx]

private theorem prim_chart_of (k : ℤ)
    (hm : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    (hlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop)) : Primrec (chart k) := by
  have hz : Primrec (fun r : Grid => decide (r.2 = 0 → 0 < k*r.1)) := by
    apply PrimrecPred.decide
    exact prim_imp (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (hlt.comp (Primrec.const 0) (hm.comp (Primrec.const k) Primrec.fst))
  have hp : Primrec₂ (fun p n : Grid =>
      decide (0 < p.2 → n.2 < 0 → (k*p.1)*n.2 < (k*n.1)*p.2)) := by
    change Primrec (fun x : Grid × Grid =>
      decide (0 < x.1.2 → x.2.2 < 0 → (k*x.1.1)*x.2.2 < (k*x.2.1)*x.1.2))
    apply PrimrecPred.decide
    have px : Primrec (fun a : Grid × Grid => a.1.1) := Primrec.fst.comp Primrec.fst
    have py : Primrec (fun a : Grid × Grid => a.1.2) := Primrec.snd.comp Primrec.fst
    have nx : Primrec (fun a : Grid × Grid => a.2.1) := Primrec.fst.comp Primrec.snd
    have ny : Primrec (fun a : Grid × Grid => a.2.2) := Primrec.snd.comp Primrec.snd
    exact prim_imp (hlt.comp (Primrec.const 0) py)
      (prim_imp (hlt.comp ny (Primrec.const 0))
        (hlt.comp (hm.comp (hm.comp (Primrec.const k) px) ny)
          (hm.comp (hm.comp (Primrec.const k) nx) py)))
  unfold chart
  apply Primrec.and.comp
  · exact prim_list_all Primrec.id (hz.comp Primrec.snd).to₂
  · apply prim_list_all Primrec.id
    change Primrec fun x : List Grid × Grid => x.1.all fun n =>
      decide (0 < x.2.2 → n.2 < 0 → (k*x.2.1)*n.2 < (k*n.1)*x.2.2)
    exact prim_list_all Primrec.fst (hp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private theorem prim_differences_of (hs : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ)) :
    Primrec₂ differences := by
  change Primrec fun a : List Grid × List Grid =>
    a.1.flatMap fun l => a.2.map fun r => (l.1-r.1,l.2-r.2)
  apply Primrec.list_flatMap Primrec.fst
  change Primrec fun x : (List Grid × List Grid) × Grid =>
    x.1.2.map fun r => (x.2.1-r.1,x.2.2-r.2)
  apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
  exact (Primrec.pair
    (hs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
    (hs.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))).to₂

theorem prim_separated_of (hs : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ))
    (hm : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    (hlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop)) : Primrec₂ separated := by
  have hh : Primrec halfplane := Primrec.or.comp
    (Primrec.or.comp (prim_chart_of 1 hm hlt) (prim_chart_of (-1) hm hlt))
    (prim_chart_of 0 hm hlt)
  exact hh.comp₂ (prim_differences_of hs)

theorem prim_separated : Primrec₂ separated :=
  prim_separated_of prim_int_sub prim_int_mul prim_int_lt

end Hex473013.Effective



namespace Hex473013

/-- Local answer for transverse crossings and interior endpoints. -/
theorem solution : Statement :=
  HexDecision.statement_of_computable
    (HexDecision.encoded_effective (Effective.prim_good Effective.prim_separated))

end Hex473013

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := by
  exact Hex473013.solution
