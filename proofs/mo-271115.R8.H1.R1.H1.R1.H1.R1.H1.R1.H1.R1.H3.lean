import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Basic
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Pack all side-49 pair and triple row inventories in the required range.
Credit: @Katsurado
-/

namespace ToroidalSide49PairVectors
abbrev vec0 : List ℕ := [0,0,0,0,0,0,2]
abbrev vec1 : List ℕ := [0,0,0,0,0,1,1]
abbrev vec2 : List ℕ := [0,0,0,0,0,2,0]
abbrev vec3 : List ℕ := [0,0,0,0,1,0,1]
abbrev vec4 : List ℕ := [0,0,0,0,1,1,0]
abbrev vec5 : List ℕ := [0,0,0,0,2,0,0]
abbrev vec6 : List ℕ := [0,0,0,1,0,0,1]
abbrev vec7 : List ℕ := [0,0,0,1,0,1,0]
abbrev vec8 : List ℕ := [0,0,0,1,1,0,0]
abbrev vec9 : List ℕ := [0,0,0,2,0,0,0]
abbrev vec10 : List ℕ := [0,0,1,0,0,0,1]
abbrev vec11 : List ℕ := [0,0,1,0,0,1,0]
abbrev vec12 : List ℕ := [0,0,1,0,1,0,0]
abbrev vec13 : List ℕ := [0,0,1,1,0,0,0]
abbrev vec14 : List ℕ := [0,0,2,0,0,0,0]
abbrev vec15 : List ℕ := [0,1,0,0,0,0,1]
abbrev vec16 : List ℕ := [0,1,0,0,0,1,0]
abbrev vec17 : List ℕ := [0,1,0,0,1,0,0]
abbrev vec18 : List ℕ := [0,1,0,1,0,0,0]
abbrev vec19 : List ℕ := [0,1,1,0,0,0,0]
abbrev vec20 : List ℕ := [0,2,0,0,0,0,0]
abbrev vec21 : List ℕ := [1,0,0,0,0,0,1]
abbrev vec22 : List ℕ := [1,0,0,0,0,1,0]
abbrev vec23 : List ℕ := [1,0,0,0,1,0,0]
abbrev vec24 : List ℕ := [1,0,0,1,0,0,0]
abbrev vec25 : List ℕ := [1,0,1,0,0,0,0]
abbrev vec26 : List ℕ := [1,1,0,0,0,0,0]
abbrev vec27 : List ℕ := [2,0,0,0,0,0,0]
end ToroidalSide49PairVectors

open ToroidalSide49PairVectors

namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]
def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j →
  Disjoint (shift (R i) (h i)) (shift (R j) (h j))
end ToroidalLinkedPairs

namespace ShufflePrime.Difference

variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x

/-- All mixed forward differences of the specified order vanish. -/
def vanishes : Nat → (V → K) → Prop
  | 0, f => ∀ x, f x=0
  | n+1, f => ∀ h, vanishes n (delta h f)

theorem zero (n : Nat) : vanishes n (fun _ : V => (0 : K)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro h; change vanishes n (fun _ : V => (0:K)-0); simpa using ih

private theorem plus {n : Nat} {f g : V → K} (hf : vanishes n f) (hg : vanishes n g) :
    vanishes n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; change f x+g x=0; rw [hf x,hg x,add_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => f x+g x) = fun x => delta h f x+delta h g x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale (b : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes n (fun x => b*f x) := by
  induction n generalizing f with
  | zero => intro x; change b*f x=0; rw [hf x,mul_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => b*f x) = fun x => b*delta h f x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h)

private theorem affine (l : V →+ K) (a : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes (n+1) (fun x => (l x+a)*f x) := by
  induction n generalizing a f with
  | zero =>
    intro h x
    simp [delta,hf x,hf (x+h)]
  | succ n ih =>
    intro h
    have e : delta h (fun x => (l x+a)*f x) =
        fun x => (l x+(a+l h))*delta h f x + l h*f x := by
      funext x; simp only [delta,map_add]; ring
    rw [e]
    exact plus (ih (a:=a+l h) (hf h)) (scale (l h) hf)

/-- A common list of linear parts with two choices of constant term. -/
structure Factor (V K : Type*) [AddCommMonoid V] [CommRing K] where
  linear : V →+ K
  a : K
  b : K

def product (right : Bool) : List (Factor V K) → V → K
  | [], _ => 1
  | q::qs, x => (q.linear x + (if right then q.b else q.a)) * product right qs x

theorem above (side : Bool) (fs : List (Factor V K)) :
    vanishes (fs.length+1) (product side fs) := by
  induction fs with
  | nil => intro h x; exact sub_self _
  | cons q fs ih => exact affine q.linear _ ih

theorem transfer (fs : List (Factor V K)) :
    vanishes fs.length (fun x => product false fs x - product true fs x) := by
  induction fs with
  | nil => intro x; exact sub_self _
  | cons q fs ih =>
    have e : (fun x => product false (q::fs) x-product true (q::fs) x) =
        fun x => (q.linear x+q.a)*(product false fs x-product true fs x) +
          (q.a-q.b)*product true fs x := by
      funext x; simp only [product, Bool.false_eq_true,if_false,if_true]; ring
    rw [e]
    exact plus (affine q.linear q.a ih) (scale (q.a-q.b) (above true fs))

end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [Field K]

structure Axis (V : Type*) where
  dir : V
  degree : Nat
  special : Nat
  within : special ≤ degree

def order : List (Axis V) → Nat
  | [] => 0
  | a::rest => a.degree + order rest

def test : List (Axis V) → (V → K) → V → K
  | [], f => f
  | a::rest, f => (fwdDiff a.dir)^[a.degree] (test rest f)

/-- On the integer grid there is at most one nonzero value, of amplitude c. -/
def spike : List (Axis V) → (V → K) → V → K → Prop
  | [], f, x, c => f x=c
  | a::rest, f, x, c => ∀ k ≤ a.degree, spike rest f (x+k • a.dir) (if k=a.special then c else 0)

private theorem consume (v : V) (m d : Nat) (f : V → K) (hf : vanishes (m+d) f) :
    vanishes m ((fwdDiff v)^[d] f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fwdDiff v f) (hf v)

private theorem consumes (axes : List (Axis V)) (m : Nat) (f : V → K)
    (hf : vanishes (m+order axes) f) : vanishes m (test axes f) := by
  induction axes generalizing m with
  | nil => exact hf
  | cons a rest ih =>
    apply consume a.dir m a.degree
    apply ih
    simpa only [order,Nat.add_assoc] using hf

def factor (a : Axis V) (K : Type*) [Field K] : K :=
  ((-1 : K)^(a.degree-a.special)) * (a.degree.choose a.special : K)

def amplitude (K : Type*) [Field K] : List (Axis V) → K
  | [] => 1
  | a::rest => factor a K * amplitude K rest

theorem test_spike (axes : List (Axis V)) (f : V → K) (x : V) (c : K) (h : spike axes f x c) :
    test axes f x = amplitude K axes * c := by
  induction axes generalizing x c with
  | nil => simpa only [test,amplitude,one_mul,spike] using h
  | cons a rest ih =>
    change ((fwdDiff a.dir)^[a.degree] (test rest f)) x = _
    rw [fwdDiff_iter_eq_sum_shift]
    rw [Finset.sum_eq_single a.special]
    · rw [ih _ _ (h a.special a.within)]
      simp [factor,amplitude,zsmul_eq_mul,mul_assoc]
    · intro k hk hn
      rw [ih _ _ (h k (by simpa using hk))]
      simp [hn]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr (by have := a.within; omega)))

theorem special_zero (axes : List (Axis V)) (f : V → K) (x : V) (c : K)
    (onlyOne : spike axes f x c) (hf : vanishes (order axes) f)
    (units : amplitude K axes ≠ 0) : c=0 := by
  have hz := consumes axes 0 f (by simpa only [Nat.zero_add] using hf)
  have e := (test_spike axes f x c onlyOne).symm.trans (hz x)
  exact (mul_eq_zero.mp e).resolve_left units

omit [AddCommMonoid V] in
theorem prime_factors {p : Nat} [Fact p.Prime] (axes : List (Axis V))
    (bound : ∀ a ∈ axes, a.degree < p) : amplitude (ZMod p) axes ≠ 0 := by
  induction axes with
  | nil => exact one_ne_zero
  | cons a rest ih =>
    change factor a (ZMod p) * amplitude (ZMod p) rest ≠ 0
    apply mul_ne_zero _ (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hp : p.Prime := Fact.out
    have cop := hp.coprime_choose_of_lt (bound a (List.mem_cons_self)) a.within
    exact fun h => (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i ≤ d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i ≤ d i) → (∀ i ∉ ids, t i=origin i) →
      f t = (@ite _ (agreesOn ids t u) (Classical.propDecidable _) c 0)) :
    spike (axesOf ids d u hu) f origin c := by
  classical
  induction ids generalizing origin c with
  | nil =>
    have eq := values origin (by simp) (by simp)
    simpa [spike,axesOf,agreesOn] using eq
  | cons i rest ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    intro k hk
    let next := origin + k • direction i
    have same (j : I) (hj : j ≠ i) : next j=origin j := by simp [next, direction, hj]
    have selected : next i=k := by simp [next,direction, fresh i List.mem_cons_self]
    apply ih nd' next (if k=u i then c else 0)
    · intro j hj
      rw [same j (by intro e; exact away (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem i hj)
    · intro t small outside
      have index : t i=k := (outside i away).trans selected
      have within : ∀ j ∈ i::rest, t j ≤ d j := by
        intro j h
        rcases List.mem_cons.mp h with rfl|later
        · exact index ▸ hk
        · exact small j later
      have agree : ∀ j ∉ i::rest, t j=origin j := by
        intro j hj
        have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hr : j ∉ rest := fun m => hj (List.mem_cons_of_mem i m)
        exact (outside j hr).trans (same j ne)
      rw [values t within agree]
      by_cases ek : k=u i <;> by_cases tail : agreesOn rest t u
      all_goals simp_all [agreesOn]

theorem box_nonzero {p : Nat} [Fact p.Prime] (ids : List I) (nd : ids.Nodup)
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) (bound : ∀ i, d i < p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i ≤ d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
    (kill : vanishes (ids.map d).sum f) : c=0 := by
  classical
  let axes := axesOf ids d u hu
  apply special_zero axes f 0 c
  · apply box_spike ids nd d u hu f 0 c (by simp)
    intro t within _
    have eq : agreesOn ids t u ↔ t=u := ⟨fun h => funext (fun i => h i (full i)),by rintro rfl; simp [agreesOn]⟩
    simpa only [eq] using values t (fun i => within i (full i))
  · simpa only [axes,box_order] using kill
  · apply prime_factors
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bound i

end ShufflePrime.Difference

namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width ≤ b.start ∨ b.start+b.width < a.start

def volume (ts : List Tile) : Nat := (ts.map Tile.width).sum

def covers : List Tile → Finset Nat
  | [] => ∅
  | a::ts => Finset.Ico a.start (a.start+a.width) ∪ covers ts

theorem mem_covers (ts : List Tile) (k : Nat) :
    k ∈ covers ts ↔ ∃ a ∈ ts, a.start ≤ k ∧ k < a.start+a.width := by
  induction ts with
  | nil => simp [covers]
  | cons a ts ih =>
    simp only [covers,Finset.mem_union,Finset.mem_Ico,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,eq⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,eq⟩
    · rintro ⟨b,rfl|hb,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨b,hb,eq⟩

private theorem card (ts : List Tile) (h : ts.Pairwise separated) : (covers ts).card = volume ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have ds : Disjoint (Finset.Ico a.start (a.start+a.width)) (covers ts) := by
      apply Finset.disjoint_left.mpr
      intro k hk hrest
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
      obtain ⟨b,hb,lo,hi⟩ := (mem_covers ts k).mp hrest
      rcases hh.1 b hb with h|h <;> omega
    rw [covers,Finset.card_union_of_disjoint ds,ih hh.2,Nat.card_Ico]
    simp [volume]

def aligned : Nat → List Tile → Prop
  | _, [] => True
  | lo, a::ts => a.start=lo ∧ aligned (lo+a.width) ts

theorem unique (ts : List Tile) (lo : Nat) (h : ts.Pairwise separated)
    (pos : ∀ a ∈ ts, 0 < a.width)
    (fits : ∀ a ∈ ts, lo ≤ a.start ∧ a.start+a.width ≤ lo+volume ts) : aligned lo ts := by
  induction ts generalizing lo with
  | nil => trivial
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have cover : covers (a::ts) = Finset.Ico lo (lo+volume (a::ts)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp hk
        have := fits b hb
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [card _ h,Nat.card_Ico]; omega
    have headFit := fits a List.mem_cons_self
    have start : a.start=lo := by
      by_contra ne
      have e : a.start-1 ∈ covers (a::ts) := by
        rw [cover]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp e
      rcases List.mem_cons.mp hb with eq|later
      · subst b; omega
      · rcases hh.1 b later with z|z <;> omega
    refine ⟨start,ih (lo+a.width) hh.2 (fun b hb => pos b (List.mem_cons_of_mem a hb)) ?_⟩
    intro b hb
    have input := fits b (List.mem_cons_of_mem a hb)
    have width : volume (a::ts) = a.width+volume ts := rfl
    rcases hh.1 b hb with first|second
    · constructor <;> omega
    · omega

end ShufflePrime.Tiles

namespace ShufflePrime.Layout
variable {I : Type*} [DecidableEq I]

def total (w : I→Nat) (ids : List I) := (ids.map w).sum

def before (w : I→Nat) : List I → I → Nat
  | [], _ => 0
  | i::ids, j => if j=i then 0 else w i+before w ids j

def tiles (w t : I→Nat) (ids : List I) : List Tiles.Tile :=
  ids.map fun i => ⟨t i,w i⟩

theorem bound (w : I→Nat) (ids : List I) (i : I) (hi : i∈ids) :
    before w ids i + w i ≤ total w ids := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with eq|later
    · subst i; simp [before,total]
    · by_cases eq : i=j
      · subst i; simp [before,total]
      · rw [before,if_neg eq]
        have z := ih later
        change _ ≤ w j+total w ids
        omega

theorem aligned_iff (w t : I→Nat) (ids : List I) (nd : ids.Nodup) (lo : Nat) :
    Tiles.aligned lo (tiles w t ids) ↔ ∀ i ∈ ids, t i=lo+before w ids i := by
  induction ids generalizing lo with
  | nil => simp [tiles,Tiles.aligned]
  | cons i ids ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    change (t i=lo ∧ Tiles.aligned (lo+w i) (tiles w t ids)) ↔ _
    rw [ih nd' (lo+w i)]
    simp only [List.forall_mem_cons, before]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj

theorem aligned_sep (ts : List Tiles.Tile) (lo : Nat) (h : Tiles.aligned lo ts) :
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo ≤ a.start := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨eq,tail⟩ := h
    obtain ⟨pairs,lower⟩ := ih _ tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro b hb; exact Or.inl (eq ▸ lower b hb)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|later
      · omega
      · have := lower b later; omega

theorem numbered (w t : I→Nat) (ids : List I) (nd : ids.Nodup)
    (pos : ∀ i ∈ ids, 0 < w i) (fit : ∀ i ∈ ids, t i+w i ≤ total w ids) :
    (tiles w t ids).Pairwise Tiles.separated ↔ ∀ i∈ids, t i=before w ids i := by
  have aligned := aligned_iff w t ids nd 0
  simp only [Nat.zero_add] at aligned
  constructor
  · intro pairs
    apply aligned.mp
    apply Tiles.unique _ _ pairs
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact pos i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      refine ⟨Nat.zero_le _,?_⟩
      simpa [Tiles.volume,tiles,total,Function.comp_def] using fit i hi
  · intro h
    exact (aligned_sep _ _ (aligned.mpr h)).1

end ShufflePrime.Layout

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

def form (i j : I) : (I → Nat) →+ ZMod p where
  toFun x := (x j : ZMod p) - (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp; ring

def block (w : I → Nat) (bad : I → I → List (ZMod p)) (i j : I) :
    List (Factor (I→Nat) (ZMod p)) :=
  (List.range (w i + w j)).map (fun (k : Nat) => ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-k⟩)

def factors (w : I → Nat) (bad : I → I → List (ZMod p)) : List I → List (Factor (I→Nat) (ZMod p))
  | [] => []
  | i::ids => (ids.flatMap (block w bad i)) ++ factors w bad ids

omit [DecidableEq I] in
private theorem length_first (w : I→Nat) (bad : I → I → List (ZMod p)) (i : I) (ids : List I) :
    (ids.flatMap (block w bad i)).length = ids.length*w i + total w ids := by
  induction ids with
  | nil => simp [total]
  | cons j ids ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,block,List.length_map,List.length_range]
    change _ = (ids.length+1)*w i + (w j+total w ids)
    ring

private theorem length_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length + total w ids = ids.length * total w ids := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    rw [factors,List.length_append,length_first]
    change ids.length*w i+total w ids + (factors w bad ids).length + (w i+total w ids) =
      (ids.length+1)*(w i+total w ids)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,← ih]
    omega

omit [DecidableEq I] in
private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [total]
  | cons i ids ih =>
    specialize ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
    have hi := hs i List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ + (w i + total w ids) = _
    omega

theorem number_of_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length = (ids.map (fun i => total w ids - w i)).sum := by
  apply Nat.add_right_cancel (m:=total w ids)
  rw [length_factors, degree_sum]
  intro i hi; have h := bound w ids i hi; omega

def evalFactor (right : Bool) (x : I→Nat) (q : Factor (I→Nat) (ZMod p)) :=
  q.linear x + if right then q.b else q.a

omit [DecidableEq I] in
private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k < w i+w j, (form (p:=p) i j x +
        (if right then (w j : ZMod p)-k else -((bad i j)[k]?.getD 0)))≠0) := by
  rw [nonzero_product]
  induction ids with
  | nil => simp [factors]
  | cons i ids ih =>
    simp only [factors,List.forall_mem_append,List.pairwise_cons]
    rw [← ih]
    apply and_congr_left
    intro _
    constructor
    · intro h j hj k hk
      apply h ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-(k : ZMod p)⟩
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
    · intro h q hq
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact h j hj k (List.mem_range.mp hk)

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj ≤ S) (ha : ti+wi ≤ S)
    (hk : k < wi+wj) (hs : S < p) :
    ((tj : ZMod p) - ti + ((wj : ZMod p) - k) = 0) ↔ tj+wj=ti+k := by
  let z : Int := (tj : Int) - ti + (wj-k)
  have equiv : ((tj : ZMod p) - ti + ((wj : ZMod p)-k)=0) ↔ (z : ZMod p)=0 := by simp [z]
  rw [equiv,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro div
    have small : |z| < (p : Int) := by rw [abs_lt]; dsimp [z]; omega
    have := Int.eq_zero_of_abs_lt_dvd div small
    dsimp [z] at this; omega
  · intro eq
    have ez : z=0 := by dsimp [z]; omega
    simp [ez]

theorem auxiliary_iff (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I)
    (hs : total w ids < p) (fit : ∀ i ∈ ids, x i+w i ≤ total w ids) :
    product true (factors w bad ids) x ≠ 0 ↔ (tiles w x ids).Pairwise Tiles.separated := by
  rw [blocks_iff,tiles,List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro i j hi hj
  change (∀ k < w i + w j, (form (p:=p) i j x + ((w j : ZMod p)-(k:ZMod p)))≠0) ↔
    x i+w i ≤ x j ∨ x j+w j < x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k < w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

theorem exists_eval (ids : List I) (nd : ids.Nodup) (full : ∀ i, i ∈ ids)
    (w : I→Nat) (pos : ∀ i, 0 < w i) (hs : total w ids < p) (bad : I→I→List (ZMod p)) :
    ∃ t : I→Nat, product false (factors w bad ids) t ≠ 0 := by
  classical
  let S := total w ids
  let d := fun i => S-w i
  let u := before w ids
  let F := factors w bad ids
  have hfit (i : I) : u i+w i ≤ S := bound w ids i (full i)
  have hu (i : I) : u i ≤ d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i < p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i ≤ d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i ≤ total w ids := by
      have h := small i; have := hfit i; change t i ≤ total w ids-w i at h
      change u i+w i ≤ total w ids at this; omega
    rw [show F=factors w bad ids by rfl,auxiliary_iff t w bad ids hs fits,
      numbered w t ids nd (fun i _ => pos i) fits]
    exact ⟨fun h => funext (fun i => h i (full i)), by rintro rfl; intro i _; rfl⟩
  have anchor := (unique u hu).mpr rfl
  by_contra! allzero
  have grade : vanishes (ids.map d).sum (fun x => product false F x-product true F x) := by
    rw [show (ids.map d).sum=F.length from (number_of_factors w bad ids).symm]
    exact transfer F
  have out := box_nonzero ids nd full d u hu hb
    (fun x => product false F x-product true F x) (-product true F u) (by
      intro t small
      rw [show product false F t=0 from allzero t,zero_sub]
      by_cases e : t=u
      · simp [e]
      · have off : product true F t=0 := by
          by_contra hn; exact e ((unique t small).mp hn)
        simp [e,off]) grade
  exact anchor (neg_eq_zero.mp out)

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0 < w i) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let ids := (univ : Finset I).toList
  let bad (i j : I) := (D i j).toList
  have nd : ids.Nodup := nodup_toList _
  have full (i : I) : i∈ids := by simp [ids]
  have total : Layout.total w ids = ∑i,w i := by
    rw [Layout.total,←List.sum_toFinset _ nd]; simp [ids]
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos (total ▸ room) bad
  let t (i : I) : ZMod p := x i
  let clean (i j : I) := t j-t i∉D i j
  have pairs : ids.Pairwise clean := by
    apply List.Pairwise.imp₂ _ ((blocks_iff false x w bad ids).mp hx) nd
    intro i j all ne hit
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (show t j-t i∈bad i j from mem_toList.mpr hit)
    have cap : (bad i j).length ≤ w i+w j := by simpa [bad] using cost i j ne
    have avoid := all k (hk.trans_le cap)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at avoid
    apply avoid
    change (t j-t i) + -(bad i j)[k] = 0
    rw [e,add_neg_cancel]
  refine ⟨t,?_⟩
  let _ : Std.Symm clean := ⟨fun i j ok clash=>ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=>pairs.forall (full i) (full j) ne

/-- Zero-weight vertices do not constrain each other. Each excludes at most
the total positive weight when it is added after the positive vertices. -/
private theorem free (w : I→ℕ) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0 < w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0 < w i) w
    dsimp only [P]
    rw [←eq]
    exact Nat.le_add_right _ _
  obtain ⟨t,ok⟩ := free_pos (fun j:P=>w j.val) (fun j=>j.property) (mass.trans_lt room)
    (fun a b:P=>D a.val b.val) (fun i j ne=>cost _ _ (fun eq=>ne (Subtype.ext eq)))
    (fun i j=>rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=>t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=>by have := j.property; rw [eq,z] at this; omega
      exact card_image_le.trans (by simpa [z] using cost _ _ ne)
    obtain ⟨x,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (ban i).card < (univ : Finset (ZMod p)).card by simpa only [card_univ,ZMod.card] using cnt.trans_lt (mass.trans_lt room))
    exact ⟨x,no⟩
  let u (i : I) : ZMod p := if hp:0 < w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0 < w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0 < w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0 < w i) (hj : ¬0 < w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0 < w i <;> by_cases hj : 0 < w j
  · rw [atP i hi,atP j hj]
    exact ok _ _ (fun eq=>ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=>cross j i hj hi (by simpa using rev i j _ hit)
  · have lim := cost i j ne
    have zero : D i j=∅ := card_eq_zero.mp (by omega)
    simp [zero]

/-- A forbidden set for an individual offset is a difference constraint with
one extra vertex. Give that vertex all spare weight and then place it at zero. -/
private theorem lists_symm (w : I→ℕ) (B : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (one : ∀i,(B i).card+((∑j,w j)-w i) < p)
    (two : ∀i j,i≠j→(D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p,(∀i,t i∉B i) ∧ ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let m := p-1-(∑i,w i)
  let W : Option I→ℕ := fun i => i.elim m w
  let F : Option I→Option I→Finset (ZMod p)
    | none, none => ∅
    | none, some i => B i
    | some i, none => (B i).image Neg.neg
    | some i, some j => D i j
  have budget : (∑i,W i) < p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i) < p
    dsimp [m]; omega
  have unary (i : I) : (B i).card ≤ m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card ≤ W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card ≤ w i+m
        exact card_image_le.trans (by simpa only [Nat.add_comm] using unary i)
      | some j => exact two i j (fun eq=>ne (congrArg some eq))
  have swap (i j : Option I) (x : ZMod p) (hx:x∈F i j) : -x∈F j i := by
    cases i with
    | none =>
      cases j with
      | none => exact (notMem_empty _ hx).elim
      | some j => exact mem_image_of_mem _ hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [F] using hy
      | some j => exact rev i j _ hx
  obtain ⟨t,ok⟩ := free W budget F cap swap
  refine ⟨fun i=>t (some i)-t none,fun i=>ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=>ne (Option.some.inj eq))

/-- Prime packing with arbitrary allowed lists and pairwise forbidden differences.
Only the listed orientation i < j is constrained. Zero weights and empty families are allowed. -/
theorem forbidden_lists [LinearOrder I] (w : I→ℕ) (L : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card ≤ w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card ≤ w i+w j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [F,lt] using pairs i j lt
    · simp only [F,if_neg gt.not_gt,if_pos gt]
      exact card_image_le.trans (by simpa only [Nat.add_comm] using pairs j i gt)
  have rev (i j : I) (x : ZMod p) (hx : x∈F i j) : -x∈F j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp only [F,if_pos lt,if_neg lt.not_gt] at hx ⊢
      exact mem_image_of_mem _ hx
    · simp [F] at hx
    · simp only [F,if_pos gt,if_neg gt.not_gt] at hx ⊢
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i) < p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=>by simpa using allowed i,fun i j lt=>by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing

namespace ToroidalPrimeFibers
open Finset ToroidalThreeHorizontal

variable (L p : ℕ) [NeZero L] [Fact (Nat.Prime p)]
abbrev Board (L p : ℕ) := Fin (L*p)

def residue (x : Board L p) : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
def field (x : Board L p) : ZMod p := (x.val/L : ℕ)
def lift (t : ZMod p) : Board L p := ⟨L*t.val,Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (NeZero.pos L)⟩
def layer (A : Finset (Board L p)) (r : Fin L) := A.filter (fun x=>residue L p x=r)
def counts (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).card
def dot (a b : Fin L→ℕ) := ∑r,a r*b r

theorem lift_coords (x : Board L p) (t : ZMod p) :
    residue L p (x+lift L p t)=residue L p x ∧ field L p (x+lift L p t)=field L p x+t := by
  constructor
  · apply Fin.ext
    change ((x.val+L*t.val)%(L*p))%L=x.val%L
    rw [Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left]
  · change (((x.val+L*t.val)%(L*p)/L : ℕ) : ZMod p)=(x.val/L : ℕ)+t
    rw [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (NeZero.pos L),ZMod.natCast_mod,
      Nat.cast_add,ZMod.natCast_zmod_val]

theorem counts_fixed (A : Finset (Board L p)) (t : ZMod p) :
    counts L p (shift A (lift L p t))=counts L p A := by
  funext r
  have eq : layer L p (shift A (lift L p t)) r=shift (layer L p A r) (lift L p t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨az,rz⟩ := mem_filter.mp hz
      obtain ⟨x,hx,e⟩ := mem_map.mp az
      change x+lift L p t=z at e
      refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,e⟩
      exact (lift_coords L p x t).1.symm.trans (e.symm ▸ rz)
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_map.mp hz
      change x+lift L p t=z at e
      refine mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,?_⟩
      exact e ▸ (lift_coords L p x t).1.trans (mem_filter.mp hx).2
  unfold counts
  rw [eq]
  exact card_map _

private def bad (A B : Fin L→Finset (ZMod p)) :=
  univ.biUnion (fun r=>(A r ×ˢ B r).image (fun z=>z.1-z.2))

omit [NeZero L] in
private theorem cost (A B : Fin L→Finset (ZMod p)) :
    (bad L p A B).card≤∑r,(A r).card*(B r).card := by
  exact card_biUnion_le.trans (sum_le_sum (fun r _=>card_image_le.trans_eq (card_product ..)))

omit [NeZero L] in
private theorem clash {A B : Fin L→Finset (ZMod p)} (r : Fin L) {a b : ZMod p}
    (ha:a∈A r) (hb:b∈B r) : a-b∈bad L p A B :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:ZMod p×ZMod p=>z.1-z.2)
    (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A r ×ˢ B r)⟩

/-- Independently weighted rows on prime fibers. The allowed shifts are all
multiples of L, so each row keeps all its residue counts. -/
theorem weighted_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (w : I→ℕ)
    (room : (∑i∈ids,w i) < p)
    (available : ∀i∈ids,dot L (counts L p occupied) (counts L p (R i)) +
      ((∑j∈ids,w j)-w i) < p)
    (pair : ∀i∈ids,∀j∈ids,i < j → dot L (counts L p (R i)) (counts L p (R j)) ≤ w i+w j) :
    ∃h:I→Board L p, (∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=counts L p (R i) := by
  classical
  let S (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).image (field L p)
  have charge (A B : Finset (Board L p)) :
      (bad L p (S A) (S B)).card ≤ dot L (counts L p A) (counts L p B) :=
    (cost L p _ _).trans (sum_le_sum (fun r _=>Nat.mul_le_mul card_image_le card_image_le))
  let allowed (i : ids) := (bad L p (S occupied) (S (R i.val)))ᶜ
  have total : (∑i:ids,w i.val)=∑i∈ids,w i := Finset.sum_coe_sort ids w
  have enough (i : ids) : (∑j:ids,w j.val)-w i.val<(allowed i).card := by
    rw [total,show (allowed i).card=p-(bad L p (S occupied) (S (R i.val))).card by
      simp [allowed,card_compl,ZMod.card]]
    have := charge occupied (R i.val)
    have := available i.val i.property
    omega
  have rel (i j : ids) (lt : i < j) : (bad L p (S (R i.val)) (S (R j.val))).card ≤ w i.val+w j.val :=
    (charge _ _).trans (pair i.val i.property j.val j.property lt)
  obtain ⟨t,on,apart⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun i:ids=>w i.val) allowed
    (fun i j=>bad L p (S (R i.val)) (S (R j.val))) (total ▸ room) enough rel
  let h (i : I) := if hi:i∈ids then lift L p (t ⟨i,hi⟩) else 0
  have mv (i : ids) : h i.val=lift L p (t i) := by simp [h,i.property]
  have seen (i : ids) (z : Board L p) (hz:z∈shift (R i.val) (h i.val)) :
      field L p z-t i∈S (R i.val) (residue L p z) := by
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h i.val=z at e
    rw [←e,mv,(lift_coords L p x (t i)).1,(lift_coords L p x (t i)).2,add_sub_cancel_right]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have sep (i j : ids) (lt:i < j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
    refine disjoint_left.mpr (fun z hi hj=>?_)
    have hit := clash L p (residue L p z) (seen i z hi) (seen j z hj)
    apply apart i j lt
    convert hit using 1; abel
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    let a : ids := ⟨i,hi⟩
    apply disjoint_left.mpr
    intro z old here
    have hit := clash L p (A:=S occupied) (residue L p z)
      (mem_image_of_mem (field L p) (mem_filter.mpr ⟨old,rfl⟩)) (seen a z here)
    apply mem_compl.mp (on a)
    convert hit using 1; abel
  · intro i hi j hj ne
    let a : ids := ⟨i,hi⟩
    let b : ids := ⟨j,hj⟩
    rcases lt_or_gt_of_ne (show a≠b from fun e=>ne (congrArg Subtype.val e)) with lt|gt
    · exact sep a b lt
    · exact (sep b a gt).symm
  · intro i hi
    rw [mv ⟨i,hi⟩,counts_fixed]

/-- Equal oriented counts give the constant-weight batch test. For a singleton,
the pair bound is vacuous and the row can be assigned weight zero. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (R i)=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w)
    (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  have fee : dot L (counts L p occupied) t=dot L t (counts L p occupied) := by
    unfold dot
    apply sum_congr rfl
    intro r _
    exact Nat.mul_comm _ _
  have total : (∑_j∈ids,w)=ids.card*w := by simp
  have avail (i) (hi:i∈ids) : dot L (counts L p occupied) (counts L p (R i))+
      ((∑_j∈ids,w)-w) < p := by
    rw [shape i hi,fee,total]
    simpa only [Nat.sub_mul,Nat.one_mul] using available
  have pair (i) (hi:i∈ids) (j) (hj:j∈ids) (lt:i < j) :
      dot L (counts L p (R i)) (counts L p (R j)) ≤ w+w := by
    have two := card_le_card (show {i,j}⊆ids from insert_subset hi (singleton_subset_iff.mpr hj))
    rw [card_pair lt.ne] at two
    rw [shape i hi,shape j hj,←two_mul]
    exact factor.resolve_left (by omega)
  obtain ⟨h,away,apart,size⟩ := weighted_batch L p R ids occupied (fun _=>w)
    (by simpa only [total] using room) avail pair
  exact ⟨h,away,apart,fun i hi=>(size i hi).trans (shape i hi)⟩

private theorem double_shift (A : Finset (Board L p)) (x y : Board L p) :
    shift (shift A x) y=shift A (x+y) := by
  ext z
  simp only [shift,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addRight]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(add_assoc ..).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+x,⟨u,hu,rfl⟩,add_assoc ..⟩

/-- An independent preliminary translation can orient each row before the
equal-vector prime-fiber bound is applied. -/
theorem oriented_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (o : I→Board L p) (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (shift (R i) (o i))=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w) (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=>shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=>o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers

namespace ToroidalSide49Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 49
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=>x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=>min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=>x+k*y) e t

/-- At seven residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=7 ∧ dot t e+(k-1)*w<7 ∧ (k=1 ∨ k*w<7))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=>List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=>layer L (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer L old r) (s.biUnion (fun i=>layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=>layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide49Layers

namespace ToroidalSide49Layers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=>x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=>x.val%L)]
  simp [Nat.mod_lt _ hL]

/-- The occupied counts increase coordinate by coordinate by the batch size
times its common count vector. -/
theorem counts_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (t : List ℕ) (len : t.length=L)
    (away : ∀i∈s,Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (A i) (A j)) (shape : ∀i∈s,counts L (A i)=t) :
    counts L (old∪s.biUnion A)=advance (counts L old) t s.card := by
  apply List.ext_getElem
  · simp [advance,counts_length,len]
  · intro r hr ht
    have lo : r < L := by simpa only [counts_length] using hr
    have tr : r < t.length := by omega
    have atR (i) (hi:i∈s) : (layer L (A i) r).card=t[r] := calc
      _ = (counts L (A i))[r]'(by simpa only [counts_length] using lo) := by simp [counts]
      _ = t[r] := List.getElem_of_eq (shape i hi) _
    simp only [advance,List.getElem_zipWith,counts,List.getElem_map,List.getElem_range]
    rw [layer_grow L old s A away apart r,sum_congr rfl atR,sum_const,nsmul_eq_mul]
    simp

/-- Each permitted batch can be placed with the requested final orientation.
The executor handles the order and all occupied classes across batches. -/
def Batches (L : ℕ) (R : K→Finset K) := ∀(s : Finset K) (old : Finset K) (t : List ℕ),
  (∀i∈s,canon (counts L (R i))=canon t) →
  permitted L (counts L old) t s.card=true →
  ∃h : K→K, (∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=>shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=>if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=>disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (moves : List Move) (ids : List K) (old : Finset K) (nd : ids.Nodup)
    (shape : ids.map (fun i=>canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=>canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=>canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=>shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=>separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=>canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=>canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=>ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide49Layers

namespace ToroidalSide49Layers
open Finset ToroidalThreeHorizontal

/-- Translate a filter through a bijective rotation using its residue formula. -/
theorem layer_card (L : ℕ) (A : Finset K) (h : K) (r q : ℕ)
    (formula : ∀x:K,(x+h).val%L=r ↔ x.val%L=q) :
    (layer L (shift A h) r).card=(layer L A q).card := by
  have eq : layer L (shift A h) r=shift (layer L A q) h := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,pr⟩:=mem_filter.mp hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(formula x).mp (e.symm ▸ pr)⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,e ▸ (formula x).mpr (mem_filter.mp hx).2⟩
  rw [eq]; exact card_map _

private theorem negative_coords (L : ℕ) (good : L=7) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 49 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=7) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 49 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 49 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=>min best (v.rotateLeft k)) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons k ks ih =>
      apply ih
      change v.IsRotated (min b (v.rotateLeft k))
      rcases min_choice b (v.rotateLeft k) with e|e
      · rwa [e]
      · rw [e,rotate]; exact ⟨k,rfl⟩
  exact go _ _ (.refl _)

/-- Matching canonical vectors determines an actual row rotation. -/
theorem orient_to (L : ℕ) (good : L=7) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1 < L := by omega
  have length : (counts L A).length=L := by simp [counts]
  have a := canon_rotation (counts L A) (by omega)
  have b := canon_rotation t (by omega)
  rw [eq] at a
  obtain ⟨k,rot⟩ := a.trans b.symm
  let q : Fin L := ⟨k%L,Nat.mod_lt _ (by omega)⟩
  refine ⟨_,(counts_rotate L good A q).trans ?_⟩
  change (counts L A).rotate (k%L)=t
  have e := List.rotate_mod (counts L A) k
  rw [length] at e
  exact e.trans rot

end ToroidalSide49Layers

namespace ToroidalSide49Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 7 7 A)=counts 7 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<7 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 7→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 7 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=7) :
    List.ofFn (fun r:Fin 7=>t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 7 (R i))=canon t)
    (ok : permitted 7 (counts 7 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 7 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 7) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 7 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 7 a (ToroidalPrimeFibers.counts 7 7 old)=dot t (counts 7 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 7 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 7 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=>hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 7 7 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 7 a a ≤ 2*u) ∧ s.card*u<7 ∧
      ToroidalPrimeFibers.dot 7 a (ToroidalPrimeFibers.counts 7 7 old)+(s.card-1)*u<7 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 7 7 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 7 R := fun s old t same ok=>batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=>canon (counts 7 (R i)))))
    (ok : run 7 (List.replicate 7 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 7 R (batches R) ids nd moves shapes ok

end ToroidalSide49Layers

namespace ToroidalSide49Layers
open List

theorem dot_le (t : List ℕ) {a b : List ℕ} (sub : Forall₂ (·≤·) a b) :
    dot t a ≤ dot t b := by
  induction sub generalizing t with
  | nil => cases t <;> simp [dot]
  | @cons x y a b xy ab ih =>
    cases t with
    | nil => simp [dot]
    | cons z zs => exact Nat.add_le_add (Nat.mul_le_mul_left z xy) (ih zs)

theorem advance_le (t : List ℕ) {a b : List ℕ} {m k : ℕ}
    (sub : Forall₂ (·≤·) a b) (mk : m ≤ k) :
    Forall₂ (·≤·) (advance a t m) (advance b t k) := by
  induction sub generalizing t with
  | nil => exact .nil
  | @cons x y a b xy ab ih =>
    cases t with
    | nil => exact .nil
    | cons z zs => exact .cons (Nat.add_le_add xy (Nat.mul_le_mul_right z mk)) (ih zs)

private theorem advance_zero (a t : List ℕ) (len : a.length=t.length) : advance a t 0=a := by
  induction a generalizing t with
  | nil => rfl
  | cons x a ih =>
    cases t with
    | nil => simp at len
    | cons y ys => simpa only [advance,zipWith_cons_cons,Nat.zero_mul,Nat.add_zero] using
                     congrArg (x::·) (ih ys (by simpa using len))

theorem permissible {L m k : ℕ} {a b t : List ℕ} (le : Forall₂ (·≤·) a b)
    (lo : 0 < m) (hi : m ≤ k) (ok : permitted L b t k=true) : permitted L a t m=true := by
  obtain ⟨dim,pos,hL,room,last⟩ := of_decide_eq_true ok
  apply decide_eq_true
  refine ⟨dim,lo,hL,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.add_le_add (dot_le t le) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hi 1))) room
  · rcases last with eq|lt
    · exact Or.inl (by omega)
    · exact Or.inr ((Nat.mul_le_mul_right _ hi).trans_lt lt)

/-- Deleting any chosen occurrences from a valid schedule preserves physical feasibility. -/
theorem clip_from (L : ℕ) (moves : List Move) (a b : List ℕ) (dim : a.length=L)
    (le : Forall₂ (·≤·) a b) (desired : List (List ℕ)) (inside : desired.Sublist (inventory moves))
    (ok : run L b moves=true) :
    ∃ms, inventory ms=desired ∧ run L a ms=true := by
  induction moves generalizing a b desired with
  | nil =>
    have e : desired=[] := List.sublist_nil.mp inside
    exact ⟨[],e.symm,rfl⟩
  | cons m rest ih =>
    obtain ⟨t,k⟩ := m
    obtain ⟨allowed,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ht : t.length=L := (of_decide_eq_true allowed).1
    change desired.Sublist (replicate k (canon t) ++ inventory rest) at inside
    obtain ⟨u,v,uv,ut,vt⟩ := List.sublist_append_iff.mp inside
    obtain ⟨n,nk,e⟩ := List.sublist_replicate_iff.mp ut
    have small := advance_le t le nk
    have len : (advance a t n).length=L := by simp [advance,dim,ht]
    obtain ⟨ms,eq,runTail⟩ := ih (advance a t n) (advance b t k) len small v vt tail
    subst desired
    subst u
    by_cases z : n=0
    · subst n
      rw [advance_zero a t (dim.trans ht.symm)] at runTail
      exact ⟨ms,by simpa using eq,runTail⟩
    · exact ⟨(t,n)::ms,by simp [inventory] at eq ⊢; rw [eq],
             Bool.and_eq_true_iff.mpr ⟨permissible le (by omega) nk allowed,runTail⟩⟩

theorem clip (L : ℕ) (moves : List Move) (desired : List (List ℕ))
    (small : desired.Subperm (inventory moves))
    (ok : run L (List.replicate L 0) moves=true) :
    ∃ms, (inventory ms).Perm desired ∧ run L (List.replicate L 0) ms=true := by
  obtain ⟨l,perm,sub⟩ := small
  obtain ⟨ms,eq,run⟩ := clip_from L moves _ _ (List.length_replicate ..) (List.forall₂_refl _) l sub ok
  exact ⟨ms,eq ▸ perm,run⟩

end ToroidalSide49Layers

namespace ToroidalSide49Pairs
open ToroidalSide49Layers

abbrev Shape := List ℕ
def mono : Shape := [0,0,0,0,0,0,2]
def one : Shape := [0,0,0,0,0,1,1]
def two : Shape := [0,0,0,0,1,0,1]
def three : Shape := [0,0,0,1,0,0,1]
def shapes : List Shape := [mono,one,two,three]

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem pairShape (A : Finset K) (pair : A.card=2) : canon (counts 7 A)∈shapes := by
  have known : (parts 7 2).all (fun p=>decide (canon p∈shapes))=true := by decide +kernel
  have mem := parts_mem (counts 7 A)
  rw [counts_length,counts_sum 7 (by decide),pair] at mem
  exact of_decide_eq_true (List.all_eq_true.mp known _ mem)

local instance : BEq Shape := instBEqOfDecidableEq

def freq (l : List Shape) : List ℕ := [l.count mono,l.count one,l.count two,l.count three]

theorem freq_sum (l : List Shape) (known : ∀s∈l,s∈shapes) : (freq l).sum=l.length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have m := known r (by simp)
    have earlier := ih (fun s hs=>known s (List.mem_cons_of_mem _ hs))
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      simp [freq,mono,one,two,three] at earlier ⊢ <;> omega

theorem sub_of_freq (l u : List Shape) (known : ∀s∈l,s∈shapes)
    (sub : List.Forall₂ (·≤·) (freq l) (freq u)) : l.Subperm u := by
  apply List.subperm_iff_count.mpr
  intro t
  by_cases mem : t∈l
  · have h := known t mem
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [freq,List.forall₂_cons] at sub
    rcases h with rfl|rfl|rfl|rfl
    · exact sub.1
    · exact sub.2.1
    · exact sub.2.2.1
    · exact sub.2.2.2.1
  · simp [List.count_eq_zero.mpr mem]

abbrev Policy := List ℕ × List Move

/-- A collection of valid schedules covers arbitrary pairs when its four
class counts dominate every distribution at the stated size. -/
theorem of_cover (n : ℕ) (plans : List Policy)
    (valid : ∀p∈plans, freq (inventory p.2)=p.1 ∧ run 7 (List.replicate 7 0) p.2=true)
    (cover : ∀v∈parts 4 n,∃p∈plans,List.Forall₂ (·≤·) v p.1)
    (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (bound : ids.length ≤ n)
    (pair : ∀i∈ids,(R i).card=2) : ToroidalLinkedPairs.joint R ids.toFinset := by
  let raw := ids.map (fun i=>canon (counts 7 (R i)))
  have known (s) (hs : s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact pairShape _ (pair i hi)
  let v := [raw.count mono+(n-ids.length),raw.count one,raw.count two,raw.count three]
  have mass := freq_sum raw known
  have len : raw.length=ids.length := by simp [raw]
  have sum : v.sum=n := by simp [v,freq] at mass ⊢; omega
  have mem := parts_mem v
  rw [sum] at mem
  obtain ⟨p,hp,sub⟩ := cover v mem
  have ⟨size,ok⟩ := valid p hp
  have less : List.Forall₂ (·≤·) (freq raw) v := by
    simp [freq,v,List.forall₂_cons]
  have both : List.Forall₂ (·≤·) (freq raw) (freq (inventory p.2)) := by
    rw [←size] at sub
    simp only [freq,v,List.forall₂_cons] at sub ⊢
    exact ⟨by omega,sub.2⟩
  obtain ⟨ms,perm,run⟩ := clip 7 p.2 raw (sub_of_freq raw _ known both) ok
  exact execute R ids nd ms perm run

end ToroidalSide49Pairs

namespace ToroidalSide49Mixed
open List ToroidalSide49Layers ToroidalSide49Pairs

abbrev Zero : List ℕ := List.replicate 7 0

def tripleTypes : List Shape := ((parts 7 3).map canon).eraseDups

theorem triple_type (A : Finset K) (size : A.card=3) : canon (counts 7 A)∈tripleTypes := by
  have mem:=parts_mem (counts 7 A)
  rw [counts_length,counts_sum 7 (by decide),size] at mem
  simpa only [tripleTypes,List.mem_eraseDups] using List.mem_map_of_mem (f:=canon) mem

/-- A single oriented row can start a schedule that assumes these upper bounds on occupancy. -/
def start (e z kind : Shape) : Bool := decide (canon z=kind) && permitted 7 Zero z 1 &&
  decide (List.Forall₂ (·≤·) (advance Zero z 1) e)

structure PairTail where
  cap : List ℕ
  bound : List ℕ
  moves : List Move

def tailOK (p : PairTail) : Bool :=
  decide (freq (inventory p.moves)=p.cap) && run 7 p.bound p.moves

/-- Add formal monochromatic pairs up to the certified capacity, then discard them. -/
theorem choose_tail (n : ℕ) (plans : List PairTail) (raw : List Shape)
    (known : ∀t∈raw,t∈shapes) (limit : raw.length ≤ n)
    (valid : ∀p∈plans,tailOK p=true)
    (covers : ∀v∈parts 4 n,∃p∈plans,List.Forall₂ (·≤·) v p.cap) :
    ∃p∈plans,raw.Subperm (inventory p.moves) ∧ run 7 p.bound p.moves=true := by
  let big := raw ++ List.replicate (n-raw.length) mono
  have inside (t : Shape) (ht:t∈big) : t∈shapes := by
    rcases List.mem_append.mp ht with old|fresh
    · exact known _ old
    · have eq := (List.mem_replicate.mp fresh).2
      subst t
      simp [shapes]
  have mass : (freq big).sum=n := by
    rw [freq_sum big inside]
    simp [big] <;> omega
  have mem:=parts_mem (freq big)
  rw [mass] at mem
  obtain ⟨p,hp,sub⟩:=covers _ mem
  obtain ⟨cap,good⟩:=Bool.and_eq_true_iff.mp (valid p hp)
  rw [←of_decide_eq_true cap] at sub
  have keep : raw.Subperm big := (List.sublist_append_left ..).subperm
  exact ⟨p,hp,keep.trans (sub_of_freq big _ inside sub),good⟩

theorem one_of_cover (plans : List PairTail)
    (valid : ∀p∈plans,tailOK p=true)
    (ready : ∀p∈plans,∀a∈tripleTypes,∃z,start p.bound z a=true)
    (covers : ∀v∈parts 4 15,∃p∈plans,List.Forall₂ (·≤·) v p.cap)
    (R : K→Finset K) (x : K) (ys : List K) (nd : (x::ys).Nodup)
    (three : (R x).card=3) (size : ys.length ≤ 15) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::ys).toFinset := by
  let raw := ys.map (fun i=>canon (counts 7 (R i)))
  have known (s : Shape) (hs:s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hs
    exact pairShape _ (pairs _ hi)
  obtain ⟨p,hp,sub,good⟩:=choose_tail 15 plans raw known (by simpa [raw] using size) valid covers
  obtain ⟨z,hz⟩:=ready p hp _ (triple_type _ three)
  obtain ⟨hs,le⟩:=Bool.and_eq_true_iff.mp hz
  obtain ⟨kind,ok⟩:=Bool.and_eq_true_iff.mp hs
  have len : (advance Zero z 1).length=7 := by
    have eq : z.length=7 := (of_decide_eq_true ok).1
    simp [advance,eq]
  obtain ⟨l,perm,take⟩:=sub
  obtain ⟨ms,eq,runTail⟩:=clip_from 7 p.moves (advance Zero z 1) p.bound len
    (of_decide_eq_true le) l take good
  apply execute R (x::ys) nd ((z,1)::ms)
  · change (canon z::inventory ms).Perm (canon (counts 7 (R x))::raw)
    rw [of_decide_eq_true kind,eq]
    exact List.Perm.cons _ perm
  · exact Bool.and_eq_true_iff.mpr ⟨ok,runTail⟩

end ToroidalSide49Mixed

namespace ToroidalSide49Mixed
open ToroidalSide49Layers ToroidalSide49Pairs

private def canStart (bound : Shape) := tripleTypes.all (fun k=>(List.range 7).any
  (fun r=>start bound (k.rotateLeft r) k))

private theorem start_sound (bound : Shape) (ok : canStart bound=true) :
    ∀k∈tripleTypes,∃z,start bound z k=true := by
  intro k hk
  obtain ⟨r,_,yes⟩:=List.any_eq_true.mp (List.all_eq_true.mp ok k hk)
  exact ⟨_,yes⟩

private def e0 : Shape := [0,0,1,1,2,1,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE0 : canStart e0=true := by decide +kernel
private def e1 : Shape := [0,0,1,1,3,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE1 : canStart e1=true := by decide +kernel
private def e2 : Shape := [0,0,1,2,1,1,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE2 : canStart e2=true := by decide +kernel
private def e3 : Shape := [0,0,1,2,1,3,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE3 : canStart e3=true := by decide +kernel
private def e4 : Shape := [0,0,1,3,1,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE4 : canStart e4=true := by decide +kernel
private def e5 : Shape := [0,0,1,3,1,2,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE5 : canStart e5=true := by decide +kernel
private def e6 : Shape := [0,0,2,1,1,1,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE6 : canStart e6=true := by decide +kernel
private def e7 : Shape := [0,0,2,1,1,3,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE7 : canStart e7=true := by decide +kernel
private def e8 : Shape := [0,0,2,1,3,1,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE8 : canStart e8=true := by decide +kernel
private def e9 : Shape := [0,0,3,1,1,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE9 : canStart e9=true := by decide +kernel
private def e10 : Shape := [0,0,3,1,1,2,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE10 : canStart e10=true := by decide +kernel
private def e11 : Shape := [0,0,3,1,2,1,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE11 : canStart e11=true := by decide +kernel
private def e12 : Shape := [0,1,0,1,1,3,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE12 : canStart e12=true := by decide +kernel
private def e13 : Shape := [0,1,0,2,1,1,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE13 : canStart e13=true := by decide +kernel
private def e14 : Shape := [0,1,0,3,1,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE14 : canStart e14=true := by decide +kernel
private def e15 : Shape := [0,1,0,3,2,1,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE15 : canStart e15=true := by decide +kernel
private def e16 : Shape := [0,1,1,0,1,3,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE16 : canStart e16=true := by decide +kernel
private def e17 : Shape := [0,1,1,0,2,1,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE17 : canStart e17=true := by decide +kernel
private def e18 : Shape := [0,1,1,0,2,3,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE18 : canStart e18=true := by decide +kernel
private def e19 : Shape := [0,1,1,0,3,2,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE19 : canStart e19=true := by decide +kernel
private def e20 : Shape := [0,1,1,3,1,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE20 : canStart e20=true := by decide +kernel
private def e21 : Shape := [0,1,2,1,1,0,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE21 : canStart e21=true := by decide +kernel
private def e22 : Shape := [0,1,3,0,2,1,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE22 : canStart e22=true := by decide +kernel
private def p0 : PairTail := ⟨[11,4,2,2],e8,[(vec14,2),(vec4,3),(vec19,1),(vec20,3),(vec7,2),(vec23,1),(vec0,3),(vec9,1),(vec24,1),(vec27,2)]⟩
private def p1 : PairTail := ⟨[6,3,6,3],e0,[(vec10,3),(vec7,5),(vec22,1),(vec19,3),(vec27,3),(vec20,1),(vec5,2)]⟩
private def p2 : PairTail := ⟨[5,6,3,4],e18,[(vec13,6),(vec17,4),(vec2,1),(vec15,1),(vec22,2),(vec27,2),(vec0,2)]⟩
private def p3 : PairTail := ⟨[7,3,2,6],e1,[(vec10,4),(vec19,2),(vec17,2),(vec2,3),(vec21,1),(vec18,2),(vec27,3),(vec9,1)]⟩
private def p4 : PairTail := ⟨[12,2,4,1],e12,[(vec9,3),(vec15,4),(vec21,1),(vec27,3),(vec17,1),(vec5,2),(vec19,1),(vec2,1),(vec14,3)]⟩
private def p5 : PairTail := ⟨[5,2,2,9],e2,[(vec11,5),(vec22,1),(vec0,1),(vec24,4),(vec19,1),(vec26,1),(vec20,2),(vec3,1),(vec5,2)]⟩
private def p6 : PairTail := ⟨[5,9,2,2],e8,[(vec13,4),(vec1,5),(vec5,1),(vec23,2),(vec18,2),(vec27,2),(vec20,2)]⟩
private def p7 : PairTail := ⟨[5,2,5,6],e15,[(vec11,6),(vec18,3),(vec15,2),(vec5,2),(vec0,1),(vec26,1),(vec21,1),(vec27,2)]⟩
private def p8 : PairTail := ⟨[11,2,1,5],e4,[(vec11,5),(vec0,2),(vec21,1),(vec9,1),(vec8,1),(vec18,1),(vec27,3),(vec20,3),(vec5,2)]⟩
private def p9 : PairTail := ⟨[7,5,4,2],e10,[(vec25,4),(vec26,3),(vec16,2),(vec0,3),(vec9,3),(vec4,2),(vec5,1)]⟩
private def p10 : PairTail := ⟨[5,1,9,3],e21,[(vec15,3),(vec21,1),(vec7,6),(vec17,2),(vec5,1),(vec23,1),(vec14,2),(vec27,2)]⟩
private def p11 : PairTail := ⟨[5,4,8,1],e22,[(vec14,1),(vec3,4),(vec21,2),(vec27,2),(vec13,2),(vec7,4),(vec16,1),(vec20,2)]⟩
private def p12 : PairTail := ⟨[7,7,1,3],e5,[(vec4,4),(vec16,1),(vec13,2),(vec14,1),(vec17,1),(vec6,1),(vec20,2),(vec26,1),(vec25,1),(vec0,2),(vec27,2)]⟩
private def p13 : PairTail := ⟨[8,2,5,3],e10,[(vec10,3),(vec5,3),(vec19,1),(vec18,5),(vec26,1),(vec2,2),(vec27,3)]⟩
private def p14 : PairTail := ⟨[5,5,1,7],e12,[(vec2,1),(vec16,1),(vec24,6),(vec19,5),(vec12,1),(vec0,2),(vec5,2)]⟩
private def p15 : PairTail := ⟨[5,7,5,1],e21,[(vec0,1),(vec13,4),(vec21,2),(vec18,1),(vec11,1),(vec22,4),(vec20,2),(vec4,1),(vec5,2)]⟩
private def p16 : PairTail := ⟨[6,1,3,8],e4,[(vec6,2),(vec7,1),(vec23,6),(vec1,1),(vec14,3),(vec15,2),(vec20,2),(vec2,1)]⟩
private def p17 : PairTail := ⟨[8,1,8,1],e5,[(vec3,5),(vec17,1),(vec7,2),(vec18,1),(vec14,3),(vec20,2),(vec26,1),(vec27,3)]⟩
private def p18 : PairTail := ⟨[2,4,6,5],e0,[(vec18,6),(vec21,4),(vec11,5),(vec5,2)]⟩
private def p19 : PairTail := ⟨[2,2,11,2],e0,[(vec22,6),(vec12,4),(vec13,1),(vec19,1),(vec6,2),(vec18,1),(vec20,2)]⟩
private def p20 : PairTail := ⟨[2,6,7,2],e3,[(vec9,2),(vec19,6),(vec22,4),(vec23,2),(vec3,3)]⟩
private def p21 : PairTail := ⟨[2,7,2,6],e8,[(vec16,6),(vec12,2),(vec21,6),(vec13,1),(vec9,2)]⟩
private def p22 : PairTail := ⟨[2,8,4,3],e9,[(vec10,2),(vec19,2),(vec4,5),(vec18,4),(vec23,1),(vec21,1),(vec27,2)]⟩
private def p23 : PairTail := ⟨[2,3,4,8],e9,[(vec13,3),(vec24,2),(vec16,6),(vec3,4),(vec27,2)]⟩
private def p24 : PairTail := ⟨[14,1,1,2],e9,[(vec27,3),(vec0,2),(vec14,1),(vec12,1),(vec5,1),(vec19,1),(vec17,2),(vec9,3),(vec20,1),(vec2,3)]⟩
private def p25 : PairTail := ⟨[8,6,3,1],e15,[(vec19,6),(vec0,3),(vec5,2),(vec7,3),(vec24,1),(vec27,3)]⟩
private def p26 : PairTail := ⟨[1,10,2,4],e0,[(vec19,6),(vec4,4),(vec22,2),(vec24,4),(vec0,1)]⟩
private def p27 : PairTail := ⟨[1,3,9,4],e1,[(vec12,3),(vec22,6),(vec19,3),(vec6,4),(vec20,1)]⟩
private def p28 : PairTail := ⟨[1,2,2,12],e1,[(vec17,4),(vec11,5),(vec18,2),(vec26,1),(vec6,2),(vec24,1),(vec21,1),(vec27,1)]⟩
private def p29 : PairTail := ⟨[2,1,8,6],e1,[(vec25,6),(vec6,4),(vec7,1),(vec4,1),(vec18,1),(vec17,2),(vec2,1),(vec20,1)]⟩
private def p30 : PairTail := ⟨[2,12,1,2],e1,[(vec4,3),(vec0,2),(vec13,5),(vec16,2),(vec22,1),(vec26,4)]⟩
private def p31 : PairTail := ⟨[2,4,1,10],e2,[(vec8,4),(vec18,1),(vec23,2),(vec10,3),(vec16,5),(vec27,2)]⟩
private def p32 : PairTail := ⟨[9,0,4,5],e16,[(vec22,4),(vec5,3),(vec6,5),(vec14,3),(vec20,3)]⟩
private def p33 : PairTail := ⟨[1,6,5,5],e0,[(vec19,6),(vec23,5),(vec7,5),(vec0,1)]⟩
private def p34 : PairTail := ⟨[1,9,6,1],e0,[(vec22,6),(vec8,4),(vec17,1),(vec19,5),(vec0,1)]⟩
private def p35 : PairTail := ⟨[1,5,10,1],e0,[(vec22,6),(vec13,5),(vec15,4),(vec17,1),(vec5,1)]⟩
private def p36 : PairTail := ⟨[1,1,6,9],e0,[(vec16,6),(vec25,6),(vec6,3),(vec8,1),(vec5,1)]⟩
private def p37 : PairTail := ⟨[3,4,3,7],e3,[(vec5,3),(vec6,4),(vec11,3),(vec25,3),(vec26,4)]⟩
private def p38 : PairTail := ⟨[1,5,2,9],e5,[(vec4,4),(vec10,5),(vec16,1),(vec17,1),(vec23,1),(vec18,2),(vec24,1),(vec26,1),(vec27,1)]⟩
private def p39 : PairTail := ⟨[2,11,3,1],e6,[(vec10,1),(vec1,2),(vec19,4),(vec7,3),(vec8,2),(vec26,3),(vec27,1),(vec5,1)]⟩
private def p40 : PairTail := ⟨[3,8,1,5],e14,[(vec17,5),(vec2,3),(vec21,5),(vec19,1),(vec25,1),(vec13,2)]⟩
private def p41 : PairTail := ⟨[2,1,3,11],e21,[(vec11,5),(vec15,3),(vec4,1),(vec23,5),(vec24,1),(vec9,2)]⟩
private def p42 : PairTail := ⟨[8,4,2,4],e0,[(vec14,3),(vec3,2),(vec17,3),(vec6,1),(vec9,2),(vec26,4),(vec2,3)]⟩
private def p43 : PairTail := ⟨[6,10,1,1],e1,[(vec1,4),(vec14,3),(vec15,1),(vec5,1),(vec16,1),(vec8,1),(vec26,5),(vec9,2)]⟩
private def p44 : PairTail := ⟨[6,1,7,4],e2,[(vec14,3),(vec15,4),(vec9,2),(vec16,2),(vec26,1),(vec22,3),(vec23,2),(vec5,1)]⟩
private def p45 : PairTail := ⟨[5,1,11,1],e19,[(vec15,5),(vec25,6),(vec2,2),(vec24,1),(vec5,1),(vec8,1),(vec9,2)]⟩
private def p46 : PairTail := ⟨[3,5,6,3],e0,[(vec25,6),(vec26,1),(vec20,3),(vec4,4),(vec6,3)]⟩
private def p47 : PairTail := ⟨[1,1,12,3],e0,[(vec18,6),(vec10,3),(vec26,1),(vec22,5),(vec12,1),(vec5,1)]⟩
private def p48 : PairTail := ⟨[1,2,7,7],e8,[(vec18,6),(vec11,4),(vec25,1),(vec23,3),(vec1,1),(vec21,1),(vec0,1)]⟩
private def p49 : PairTail := ⟨[5,0,1,12],e0,[(vec11,5),(vec24,6),(vec0,1),(vec16,1),(vec5,2),(vec15,1),(vec20,2)]⟩
private def p50 : PairTail := ⟨[9,3,6,0],e5,[(vec18,1),(vec22,5),(vec26,1),(vec13,1),(vec0,3),(vec14,2),(vec8,1),(vec20,2),(vec5,2)]⟩
private def p51 : PairTail := ⟨[8,2,1,7],e12,[(vec23,6),(vec1,2),(vec20,3),(vec7,1),(vec11,1),(vec14,3),(vec9,2)]⟩
private def p52 : PairTail := ⟨[1,14,1,1],e1,[(vec21,5),(vec19,6),(vec4,3),(vec24,1),(vec7,1),(vec9,1)]⟩
private def p53 : PairTail := ⟨[3,3,9,2],e2,[(vec5,3),(vec18,5),(vec1,3),(vec11,2),(vec22,1),(vec25,3)]⟩
private def p54 : PairTail := ⟨[3,1,6,7],e2,[(vec25,6),(vec26,1),(vec17,5),(vec6,2),(vec2,3)]⟩
private def p55 : PairTail := ⟨[2,1,13,1],e3,[(vec3,5),(vec25,6),(vec26,1),(vec7,2),(vec16,1),(vec20,2)]⟩
private def p56 : PairTail := ⟨[1,8,1,7],e4,[(vec13,3),(vec21,5),(vec17,6),(vec22,1),(vec11,1),(vec2,1)]⟩
private def p57 : PairTail := ⟨[1,1,1,14],e7,[(vec23,6),(vec6,5),(vec18,1),(vec16,3),(vec19,1),(vec14,1)]⟩
private def p58 : PairTail := ⟨[5,4,5,4],e15,[(vec15,5),(vec4,4),(vec11,2),(vec14,2),(vec9,1),(vec24,2),(vec27,2)]⟩
private def p59 : PairTail := ⟨[3,3,0,11],e0,[(vec24,6),(vec17,5),(vec1,3),(vec14,3)]⟩
private def p60 : PairTail := ⟨[1,5,5,6],e0,[(vec16,6),(vec8,4),(vec13,1),(vec25,5),(vec0,1)]⟩
private def p61 : PairTail := ⟨[2,7,8,0],e0,[(vec13,5),(vec25,1),(vec15,4),(vec26,2),(vec22,3),(vec5,2)]⟩
private def p62 : PairTail := ⟨[3,0,4,10],e0,[(vec12,4),(vec16,6),(vec23,1),(vec27,3),(vec6,3)]⟩
private def p63 : PairTail := ⟨[1,5,8,3],e0,[(vec3,2),(vec7,5),(vec23,3),(vec18,1),(vec27,1),(vec19,5)]⟩
private def p64 : PairTail := ⟨[1,3,12,1],e1,[(vec22,6),(vec12,3),(vec19,3),(vec18,3),(vec6,1),(vec0,1)]⟩
private def p65 : PairTail := ⟨[3,6,0,8],e1,[(vec6,4),(vec19,6),(vec23,4),(vec2,3)]⟩
private def p66 : PairTail := ⟨[3,0,10,4],e1,[(vec7,5),(vec14,3),(vec15,5),(vec24,1),(vec23,3)]⟩
private def p67 : PairTail := ⟨[3,10,4,0],e2,[(vec5,3),(vec19,6),(vec21,4),(vec7,4)]⟩
private def p68 : PairTail := ⟨[3,11,0,3],e2,[(vec4,5),(vec14,3),(vec17,1),(vec26,6),(vec6,2)]⟩
private def p69 : PairTail := ⟨[12,7,0,0],e1,[(vec14,3),(vec2,3),(vec21,5),(vec26,2),(vec9,3),(vec5,1),(vec20,2)]⟩
private def p70 : PairTail := ⟨[11,0,5,3],e7,[(vec2,1),(vec9,3),(vec16,2),(vec0,3),(vec25,5),(vec23,1),(vec20,2),(vec5,2)]⟩
private def p71 : PairTail := ⟨[6,7,0,5],e0,[(vec13,5),(vec23,5),(vec26,2),(vec0,1),(vec2,3),(vec20,2)]⟩
private def p72 : PairTail := ⟨[6,2,10,0],e0,[(vec22,6),(vec9,3),(vec15,4),(vec19,2),(vec14,1),(vec5,2)]⟩
private def p73 : PairTail := ⟨[9,5,1,3],e18,[(vec11,3),(vec0,3),(vec19,2),(vec25,1),(vec5,1),(vec20,1),(vec8,3),(vec27,3),(vec9,1)]⟩
private def p74 : PairTail := ⟨[3,2,7,5],e0,[(vec23,5),(vec18,6),(vec25,1),(vec14,2),(vec1,2),(vec2,1)]⟩
private def p75 : PairTail := ⟨[1,7,6,3],e0,[(vec6,3),(vec22,6),(vec19,6),(vec8,1),(vec5,1)]⟩
private def p76 : PairTail := ⟨[1,2,4,10],e0,[(vec12,4),(vec24,6),(vec19,2),(vec16,4),(vec0,1)]⟩
private def p77 : PairTail := ⟨[2,9,1,5],e0,[(vec1,3),(vec23,5),(vec7,1),(vec13,4),(vec26,2),(vec20,2)]⟩
private def p78 : PairTail := ⟨[1,9,3,4],e1,[(vec6,4),(vec4,3),(vec19,6),(vec22,3),(vec27,1)]⟩
private def p79 : PairTail := ⟨[3,5,4,5],e2,[(vec15,4),(vec4,5),(vec24,5),(vec14,3)]⟩
private def p80 : PairTail := ⟨[1,1,10,5],e4,[(vec12,5),(vec24,4),(vec22,2),(vec19,1),(vec2,1),(vec16,1),(vec15,3)]⟩
private def p81 : PairTail := ⟨[6,6,6,0],e0,[(vec7,5),(vec18,1),(vec14,3),(vec0,1),(vec21,2),(vec26,4),(vec5,2)]⟩
private def p82 : PairTail := ⟨[9,0,0,9],e1,[(vec16,6),(vec23,3),(vec0,2),(vec9,3),(vec27,1),(vec14,3)]⟩
private def p83 : PairTail := ⟨[7,3,3,5],e1,[(vec4,3),(vec22,3),(vec10,4),(vec9,3),(vec17,1),(vec20,3),(vec27,1)]⟩
private def p84 : PairTail := ⟨[6,8,3,1],e1,[(vec1,4),(vec22,2),(vec14,3),(vec8,3),(vec24,1),(vec15,1),(vec27,1),(vec26,1),(vec20,2)]⟩
private def p85 : PairTail := ⟨[5,13,0,0],e3,[(vec21,6),(vec19,6),(vec2,1),(vec9,2),(vec4,1),(vec5,2)]⟩
private def p86 : PairTail := ⟨[1,0,15,1],e0,[(vec25,6),(vec7,5),(vec3,2),(vec15,2),(vec17,1),(vec20,1)]⟩
private def p87 : PairTail := ⟨[1,6,3,7],e1,[(vec21,5),(vec12,3),(vec16,6),(vec24,1),(vec13,1),(vec9,1)]⟩
private def p88 : PairTail := ⟨[1,13,2,1],e2,[(vec19,6),(vec8,4),(vec24,1),(vec1,3),(vec22,2),(vec27,1)]⟩
private def p89 : PairTail := ⟨[2,4,11,0],e2,[(vec22,6),(vec3,3),(vec12,2),(vec19,4),(vec9,2)]⟩
private def p90 : PairTail := ⟨[2,2,0,13],e15,[(vec17,4),(vec11,6),(vec6,3),(vec26,2),(vec27,2)]⟩
private def p91 : PairTail := ⟨[1,10,4,2],e17,[(vec8,5),(vec24,2),(vec19,5),(vec22,4),(vec0,1)]⟩
private def p92 : PairTail := ⟨[3,7,4,3],e20,[(vec24,3),(vec19,5),(vec27,1),(vec3,4),(vec4,2),(vec2,2)]⟩
private def p93 : PairTail := ⟨[17,2,0,0],e12,[(vec0,2),(vec14,3),(vec2,1),(vec21,1),(vec4,1),(vec9,3),(vec27,3),(vec20,3),(vec5,2)]⟩
private def p94 : PairTail := ⟨[7,0,6,5],e0,[(vec0,1),(vec23,5),(vec18,6),(vec2,3),(vec14,3)]⟩
private def p95 : PairTail := ⟨[5,3,7,3],e0,[(vec1,3),(vec25,6),(vec16,3),(vec5,2),(vec20,1),(vec18,1),(vec9,2)]⟩
private def p96 : PairTail := ⟨[7,8,0,3],e1,[(vec21,5),(vec4,3),(vec9,3),(vec14,3),(vec16,3),(vec20,1)]⟩
private def p97 : PairTail := ⟨[5,3,0,10],e1,[(vec10,4),(vec24,6),(vec5,1),(vec4,1),(vec26,1),(vec19,1),(vec2,2),(vec20,2)]⟩
private def p98 : PairTail := ⟨[9,3,3,3],e4,[(vec0,2),(vec24,3),(vec2,3),(vec25,3),(vec5,3),(vec19,3),(vec20,1)]⟩
private def p99 : PairTail := ⟨[13,0,2,3],e5,[(vec27,3),(vec5,3),(vec7,2),(vec16,3),(vec0,3),(vec14,3),(vec20,1)]⟩
private def p100 : PairTail := ⟨[5,0,5,8],e14,[(vec9,1),(vec16,5),(vec24,2),(vec27,2),(vec3,4),(vec10,1),(vec12,1),(vec14,2)]⟩
private def p101 : PairTail := ⟨[1,0,4,12],e0,[(vec16,6),(vec24,6),(vec12,4),(vec0,1)]⟩
private def p102 : PairTail := ⟨[1,4,4,8],e0,[(vec21,4),(vec16,6),(vec12,4),(vec24,2),(vec9,1)]⟩
private def p103 : PairTail := ⟨[1,10,0,6],e0,[(vec19,6),(vec24,6),(vec4,4),(vec0,1)]⟩
private def p104 : PairTail := ⟨[1,4,0,12],e0,[(vec17,5),(vec11,5),(vec21,4),(vec24,2),(vec9,1)]⟩
private def p105 : PairTail := ⟨[1,4,10,2],e0,[(vec15,4),(vec25,6),(vec8,4),(vec16,2),(vec2,1)]⟩
private def p106 : PairTail := ⟨[1,4,7,5],e0,[(vec10,3),(vec22,6),(vec19,3),(vec17,2),(vec18,1),(vec8,1),(vec9,1)]⟩
private def p107 : PairTail := ⟨[2,10,5,0],e0,[(vec21,4),(vec19,6),(vec7,5),(vec5,2)]⟩
private def p108 : PairTail := ⟨[1,0,8,8],e0,[(vec24,6),(vec15,4),(vec16,2),(vec12,4),(vec2,1)]⟩
private def p109 : PairTail := ⟨[1,2,14,0],e0,[(vec12,4),(vec13,1),(vec22,6),(vec26,1),(vec18,4),(vec0,1)]⟩
private def p110 : PairTail := ⟨[1,13,0,3],e1,[(vec19,6),(vec8,3),(vec1,4),(vec24,3),(vec27,1)]⟩
private def p111 : PairTail := ⟨[1,3,6,7],e1,[(vec4,3),(vec16,3),(vec25,6),(vec6,4),(vec20,1)]⟩
private def p112 : PairTail := ⟨[1,6,0,10],e1,[(vec13,5),(vec16,6),(vec23,4),(vec21,1),(vec0,1)]⟩
private def p113 : PairTail := ⟨[1,12,4,0],e2,[(vec15,4),(vec13,4),(vec26,3),(vec27,1),(vec4,5)]⟩
private def p114 : PairTail := ⟨[1,6,9,1],e2,[(vec19,6),(vec3,3),(vec7,4),(vec22,2),(vec23,1),(vec27,1)]⟩
private def p115 : PairTail := ⟨[1,11,1,4],e4,[(vec4,5),(vec10,4),(vec25,1),(vec9,1),(vec19,1),(vec26,5)]⟩
private def p116 : PairTail := ⟨[1,7,1,8],e4,[(vec10,4),(vec4,5),(vec24,4),(vec15,1),(vec26,2),(vec20,1)]⟩
private def p117 : PairTail := ⟨[1,8,7,1],e7,[(vec25,5),(vec1,3),(vec8,5),(vec17,1),(vec15,2),(vec20,1)]⟩
private def p118 : PairTail := ⟨[1,8,3,5],e8,[(vec19,5),(vec4,3),(vec22,3),(vec6,5),(vec27,1)]⟩
private def p119 : PairTail := ⟨[3,3,1,10],e11,[(vec6,5),(vec23,5),(vec15,1),(vec2,3),(vec19,3)]⟩
private def p120 : PairTail := ⟨[1,3,3,10],e13,[(vec6,2),(vec13,3),(vec11,3),(vec22,3),(vec17,5),(vec27,1)]⟩
private def p121 : PairTail := ⟨[2,2,8,5],e14,[(vec16,5),(vec3,4),(vec12,2),(vec13,2),(vec25,2),(vec27,2)]⟩
private def p122 : PairTail := ⟨[6,0,12,0],e0,[(vec18,6),(vec25,6),(vec2,3),(vec5,2),(vec0,1)]⟩
private def p123 : PairTail := ⟨[6,5,2,5],e0,[(vec21,4),(vec17,5),(vec19,1),(vec9,3),(vec22,2),(vec2,1),(vec14,2)]⟩
private def p124 : PairTail := ⟨[6,5,7,0],e1,[(vec22,6),(vec0,2),(vec15,1),(vec19,5),(vec5,1),(vec9,3)]⟩
private def p125 : PairTail := ⟨[6,11,1,0],e1,[(vec0,2),(vec15,1),(vec8,3),(vec2,3),(vec13,2),(vec26,6),(vec14,1)]⟩
private def p126 : PairTail := ⟨[1,0,11,5],e0,[(vec7,5),(vec17,5),(vec25,6),(vec0,1)]⟩
private def p127 : PairTail := ⟨[1,0,0,16],e0,[(vec24,6),(vec10,3),(vec17,5),(vec11,2),(vec2,1)]⟩
private def p128 : PairTail := ⟨[1,0,6,10],e0,[(vec23,5),(vec18,6),(vec11,5),(vec0,1)]⟩
private def p129 : PairTail := ⟨[1,5,6,5],e0,[(vec22,6),(vec17,5),(vec13,5),(vec0,1)]⟩
private def p130 : PairTail := ⟨[1,16,0,0],e0,[(vec21,4),(vec13,5),(vec4,4),(vec26,3),(vec20,1)]⟩
private def p131 : PairTail := ⟨[2,8,5,2],e0,[(vec7,5),(vec5,2),(vec16,1),(vec19,5),(vec24,1),(vec21,3)]⟩
private def p132 : PairTail := ⟨[1,0,13,3],e0,[(vec22,6),(vec18,6),(vec10,3),(vec12,1),(vec5,1)]⟩
private def p133 : PairTail := ⟨[1,2,5,9],e1,[(vec15,5),(vec24,6),(vec16,1),(vec4,2),(vec11,2),(vec14,1)]⟩
private def p134 : PairTail := ⟨[1,7,5,4],e1,[(vec10,4),(vec19,2),(vec7,5),(vec26,5),(vec5,1)]⟩
private def p135 : PairTail := ⟨[1,0,3,13],e1,[(vec11,5),(vec24,6),(vec3,2),(vec17,2),(vec15,1),(vec20,1)]⟩
private def p136 : PairTail := ⟨[1,0,10,6],e1,[(vec10,4),(vec18,6),(vec25,2),(vec23,2),(vec22,2),(vec2,1)]⟩
private def p137 : PairTail := ⟨[2,3,1,11],e3,[(vec24,5),(vec17,6),(vec25,1),(vec1,3),(vec14,2)]⟩
private def p138 : PairTail := ⟨[1,2,11,3],e7,[(vec7,3),(vec8,2),(vec16,1),(vec15,5),(vec24,1),(vec12,2),(vec23,1),(vec25,1),(vec27,1)]⟩
private def p139 : PairTail := ⟨[1,12,2,2],e7,[(vec2,1),(vec4,1),(vec8,4),(vec23,1),(vec18,2),(vec19,3),(vec10,1),(vec21,4)]⟩
private structure Verified where
  plan : PairTail
  tail : tailOK plan=true
  early : canStart plan.bound=true

set_option maxHeartbeats 0 in
private def q0 : Verified := ⟨p0,by decide +kernel,goodE8⟩
set_option maxHeartbeats 0 in
private def q1 : Verified := ⟨p1,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q2 : Verified := ⟨p2,by decide +kernel,goodE18⟩
set_option maxHeartbeats 0 in
private def q3 : Verified := ⟨p3,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q4 : Verified := ⟨p4,by decide +kernel,goodE12⟩
set_option maxHeartbeats 0 in
private def q5 : Verified := ⟨p5,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q6 : Verified := ⟨p6,by decide +kernel,goodE8⟩
set_option maxHeartbeats 0 in
private def q7 : Verified := ⟨p7,by decide +kernel,goodE15⟩
set_option maxHeartbeats 0 in
private def q8 : Verified := ⟨p8,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q9 : Verified := ⟨p9,by decide +kernel,goodE10⟩
set_option maxHeartbeats 0 in
private def q10 : Verified := ⟨p10,by decide +kernel,goodE21⟩
set_option maxHeartbeats 0 in
private def q11 : Verified := ⟨p11,by decide +kernel,goodE22⟩
set_option maxHeartbeats 0 in
private def q12 : Verified := ⟨p12,by decide +kernel,goodE5⟩
set_option maxHeartbeats 0 in
private def q13 : Verified := ⟨p13,by decide +kernel,goodE10⟩
set_option maxHeartbeats 0 in
private def q14 : Verified := ⟨p14,by decide +kernel,goodE12⟩
set_option maxHeartbeats 0 in
private def q15 : Verified := ⟨p15,by decide +kernel,goodE21⟩
set_option maxHeartbeats 0 in
private def q16 : Verified := ⟨p16,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q17 : Verified := ⟨p17,by decide +kernel,goodE5⟩
set_option maxHeartbeats 0 in
private def q18 : Verified := ⟨p18,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q19 : Verified := ⟨p19,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q20 : Verified := ⟨p20,by decide +kernel,goodE3⟩
set_option maxHeartbeats 0 in
private def q21 : Verified := ⟨p21,by decide +kernel,goodE8⟩
set_option maxHeartbeats 0 in
private def q22 : Verified := ⟨p22,by decide +kernel,goodE9⟩
set_option maxHeartbeats 0 in
private def q23 : Verified := ⟨p23,by decide +kernel,goodE9⟩
set_option maxHeartbeats 0 in
private def q24 : Verified := ⟨p24,by decide +kernel,goodE9⟩
set_option maxHeartbeats 0 in
private def q25 : Verified := ⟨p25,by decide +kernel,goodE15⟩
set_option maxHeartbeats 0 in
private def q26 : Verified := ⟨p26,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q27 : Verified := ⟨p27,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q28 : Verified := ⟨p28,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q29 : Verified := ⟨p29,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q30 : Verified := ⟨p30,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q31 : Verified := ⟨p31,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q32 : Verified := ⟨p32,by decide +kernel,goodE16⟩
set_option maxHeartbeats 0 in
private def q33 : Verified := ⟨p33,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q34 : Verified := ⟨p34,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q35 : Verified := ⟨p35,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q36 : Verified := ⟨p36,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q37 : Verified := ⟨p37,by decide +kernel,goodE3⟩
set_option maxHeartbeats 0 in
private def q38 : Verified := ⟨p38,by decide +kernel,goodE5⟩
set_option maxHeartbeats 0 in
private def q39 : Verified := ⟨p39,by decide +kernel,goodE6⟩
set_option maxHeartbeats 0 in
private def q40 : Verified := ⟨p40,by decide +kernel,goodE14⟩
set_option maxHeartbeats 0 in
private def q41 : Verified := ⟨p41,by decide +kernel,goodE21⟩
set_option maxHeartbeats 0 in
private def q42 : Verified := ⟨p42,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q43 : Verified := ⟨p43,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q44 : Verified := ⟨p44,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q45 : Verified := ⟨p45,by decide +kernel,goodE19⟩
set_option maxHeartbeats 0 in
private def q46 : Verified := ⟨p46,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q47 : Verified := ⟨p47,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q48 : Verified := ⟨p48,by decide +kernel,goodE8⟩
set_option maxHeartbeats 0 in
private def q49 : Verified := ⟨p49,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q50 : Verified := ⟨p50,by decide +kernel,goodE5⟩
set_option maxHeartbeats 0 in
private def q51 : Verified := ⟨p51,by decide +kernel,goodE12⟩
set_option maxHeartbeats 0 in
private def q52 : Verified := ⟨p52,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q53 : Verified := ⟨p53,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q54 : Verified := ⟨p54,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q55 : Verified := ⟨p55,by decide +kernel,goodE3⟩
set_option maxHeartbeats 0 in
private def q56 : Verified := ⟨p56,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q57 : Verified := ⟨p57,by decide +kernel,goodE7⟩
set_option maxHeartbeats 0 in
private def q58 : Verified := ⟨p58,by decide +kernel,goodE15⟩
set_option maxHeartbeats 0 in
private def q59 : Verified := ⟨p59,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q60 : Verified := ⟨p60,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q61 : Verified := ⟨p61,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q62 : Verified := ⟨p62,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q63 : Verified := ⟨p63,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q64 : Verified := ⟨p64,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q65 : Verified := ⟨p65,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q66 : Verified := ⟨p66,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q67 : Verified := ⟨p67,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q68 : Verified := ⟨p68,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q69 : Verified := ⟨p69,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q70 : Verified := ⟨p70,by decide +kernel,goodE7⟩
set_option maxHeartbeats 0 in
private def q71 : Verified := ⟨p71,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q72 : Verified := ⟨p72,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q73 : Verified := ⟨p73,by decide +kernel,goodE18⟩
set_option maxHeartbeats 0 in
private def q74 : Verified := ⟨p74,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q75 : Verified := ⟨p75,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q76 : Verified := ⟨p76,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q77 : Verified := ⟨p77,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q78 : Verified := ⟨p78,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q79 : Verified := ⟨p79,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q80 : Verified := ⟨p80,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q81 : Verified := ⟨p81,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q82 : Verified := ⟨p82,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q83 : Verified := ⟨p83,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q84 : Verified := ⟨p84,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q85 : Verified := ⟨p85,by decide +kernel,goodE3⟩
set_option maxHeartbeats 0 in
private def q86 : Verified := ⟨p86,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q87 : Verified := ⟨p87,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q88 : Verified := ⟨p88,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q89 : Verified := ⟨p89,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q90 : Verified := ⟨p90,by decide +kernel,goodE15⟩
set_option maxHeartbeats 0 in
private def q91 : Verified := ⟨p91,by decide +kernel,goodE17⟩
set_option maxHeartbeats 0 in
private def q92 : Verified := ⟨p92,by decide +kernel,goodE20⟩
set_option maxHeartbeats 0 in
private def q93 : Verified := ⟨p93,by decide +kernel,goodE12⟩
set_option maxHeartbeats 0 in
private def q94 : Verified := ⟨p94,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q95 : Verified := ⟨p95,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q96 : Verified := ⟨p96,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q97 : Verified := ⟨p97,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q98 : Verified := ⟨p98,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q99 : Verified := ⟨p99,by decide +kernel,goodE5⟩
set_option maxHeartbeats 0 in
private def q100 : Verified := ⟨p100,by decide +kernel,goodE14⟩
set_option maxHeartbeats 0 in
private def q101 : Verified := ⟨p101,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q102 : Verified := ⟨p102,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q103 : Verified := ⟨p103,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q104 : Verified := ⟨p104,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q105 : Verified := ⟨p105,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q106 : Verified := ⟨p106,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q107 : Verified := ⟨p107,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q108 : Verified := ⟨p108,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q109 : Verified := ⟨p109,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q110 : Verified := ⟨p110,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q111 : Verified := ⟨p111,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q112 : Verified := ⟨p112,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q113 : Verified := ⟨p113,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q114 : Verified := ⟨p114,by decide +kernel,goodE2⟩
set_option maxHeartbeats 0 in
private def q115 : Verified := ⟨p115,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q116 : Verified := ⟨p116,by decide +kernel,goodE4⟩
set_option maxHeartbeats 0 in
private def q117 : Verified := ⟨p117,by decide +kernel,goodE7⟩
set_option maxHeartbeats 0 in
private def q118 : Verified := ⟨p118,by decide +kernel,goodE8⟩
set_option maxHeartbeats 0 in
private def q119 : Verified := ⟨p119,by decide +kernel,goodE11⟩
set_option maxHeartbeats 0 in
private def q120 : Verified := ⟨p120,by decide +kernel,goodE13⟩
set_option maxHeartbeats 0 in
private def q121 : Verified := ⟨p121,by decide +kernel,goodE14⟩
set_option maxHeartbeats 0 in
private def q122 : Verified := ⟨p122,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q123 : Verified := ⟨p123,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q124 : Verified := ⟨p124,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q125 : Verified := ⟨p125,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q126 : Verified := ⟨p126,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q127 : Verified := ⟨p127,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q128 : Verified := ⟨p128,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q129 : Verified := ⟨p129,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q130 : Verified := ⟨p130,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q131 : Verified := ⟨p131,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q132 : Verified := ⟨p132,by decide +kernel,goodE0⟩
set_option maxHeartbeats 0 in
private def q133 : Verified := ⟨p133,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q134 : Verified := ⟨p134,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q135 : Verified := ⟨p135,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q136 : Verified := ⟨p136,by decide +kernel,goodE1⟩
set_option maxHeartbeats 0 in
private def q137 : Verified := ⟨p137,by decide +kernel,goodE3⟩
set_option maxHeartbeats 0 in
private def q138 : Verified := ⟨p138,by decide +kernel,goodE7⟩
set_option maxHeartbeats 0 in
private def q139 : Verified := ⟨p139,by decide +kernel,goodE7⟩

private def verified : List Verified := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131,q132,q133,q134,q135,q136,q137,q138,q139]
private def plans : List PairTail := verified.map Verified.plan

private theorem tailAll (p : PairTail) (hp:p∈plans) : tailOK p=true := by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hp
  exact q.tail

private theorem readyAll (p : PairTail) (hp:p∈plans) : canStart p.bound=true := by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hp
  exact q.early

private def tags0 : ℕ := 0x82343458346e71581e6e71278b73736b5b5b1a1a6722225b4e1a4d67752283164e7638383d754b4b86761538747272144b21215757747023233f3f81213c572626705923693f6a123c6666261f684040691b1b6a6f6f17787889686d40138a1b793030854c4c1c1c5a6d372f2f50501d3024244c291c39395656842f7e50886c6c2480656587397f
private def tags1 : ℕ := 0x343434581e1e27271e4443271a1a1a22224e1a1a4d222216161a28383d224b164e1515383d14142121211538412323142e21213c26262623233f3f12123c25261f1f40231b1b1b123c1717261f3b4013131b1b303030174c1c1c1c372f132f1b1d1d242424291c1c3956372f2f42501d3024243e291c3939
private def tags2 : ℕ := 0x551e1e271e1e27271e444327064d4d6b16161628283d0f161615151514141416021515413d14142e4f4f150e41590b1412121225251f1f5935355f12121717171f1f131313794a12071717051f3b3713130a1d1d1d36172929295a37371342421d1d36643e2929315a
private def tags3 : ℕ := 0x557d44432b444306064443540628280f0f5c5c2828510f5c020228417c2e2e2e024f0e0e0b0b2e2e3a25250e41350b35013a4f2525773b4835354a4a07072505053b2d2d0a0a2c3607361005773b7a2d420a424a36363e3e3e3131
private def tags4 : ℕ := 0x552b2b060606540606600f0f060c470f0f02020247510f0902020e0e0b0b3a3a027b0e0e0b0b01013a53030e61480b5f010707070505052d0a0a0a2c0707100505612d2d0a0a2c5e076410053131
private def tags5 : ℕ := 0x2b06060606060f06060c0f020202020f090202020e0b0b0902020e0e0b0101010203030e0b0b010107070305050a0a0a010707070505052d0a0a0a2c070710050531
private def tags6 : ℕ := 0x2b2b2b540c0c19190c0c0909090c475109092a2a47010101010303034801010153030333111101012c1003101048112c012c2010101052
private def tags7 : ℕ := 0x600c0c190c0c0909090c0909000c2a320909030303320d090d03030311110d0d5303033311115e0d2020033352
private def tags8 : ℕ := 0x4519191919491900002a3219002a2a0d040d0d0808110d0d0d2a083311110d0d20203333
private def tags9 : ℕ := 0x45494900000032000049040400080832046262080832462020200852
private def tags10 : ℕ := 0x450000000000040000080404000808460446460808
private def tags11 : ℕ := 0x40000080404000808
private def tags12 : ℕ := 0x45040404041804041863
private def tags13 : ℕ := 0x5d1818631818
private def tags14 : ℕ := 0x181818
private def tags15 : ℕ := 0x5d

private def testTags (a : ℕ) : ℕ→List (List ℕ)→Bool
  | _,[] => true
  | blob,t::rest =>
    decide (List.Forall₂ (·≤·) (a::t) (plans.getD (blob%256) ⟨[],[],[]⟩).1) &&
    (decide (blob%256 < plans.length) && testTags a (blob/256) rest)

private theorem test_sound (a blob : ℕ) (tails : List (List ℕ)) (ok : testTags a blob tails=true) :
    ∀v∈tails,∃p∈plans,List.Forall₂ (·≤·) (a::v) p.cap := by
  induction tails generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨room,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp good
    intro v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · exact ⟨_,by rw [List.getD_eq_getElem _ _ (of_decide_eq_true hk)]; exact List.getElem_mem _,of_decide_eq_true room⟩
    · exact ih _ rest v inside

set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass0 : testTags 0 tags0 (parts 3 15)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass1 : testTags 1 tags1 (parts 3 14)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass2 : testTags 2 tags2 (parts 3 13)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass3 : testTags 3 tags3 (parts 3 12)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass4 : testTags 4 tags4 (parts 3 11)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass5 : testTags 5 tags5 (parts 3 10)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass6 : testTags 6 tags6 (parts 3 9)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass7 : testTags 7 tags7 (parts 3 8)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass8 : testTags 8 tags8 (parts 3 7)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass9 : testTags 9 tags9 (parts 3 6)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass10 : testTags 10 tags10 (parts 3 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass11 : testTags 11 tags11 (parts 3 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass12 : testTags 12 tags12 (parts 3 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass13 : testTags 13 tags13 (parts 3 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass14 : testTags 14 tags14 (parts 3 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass15 : testTags 15 tags15 (parts 3 0)=true := by decide +kernel

private theorem everyCovered (v : List ℕ) (mem : v∈parts 4 15) :
    ∃p∈plans,List.Forall₂ (·≤·) v p.cap := by
  change v ∈ (List.range 16).flatMap (fun a=>(parts 3 (15-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp ha
  interval_cases a
  · exact test_sound _ _ _ pass0 r hr
  · exact test_sound _ _ _ pass1 r hr
  · exact test_sound _ _ _ pass2 r hr
  · exact test_sound _ _ _ pass3 r hr
  · exact test_sound _ _ _ pass4 r hr
  · exact test_sound _ _ _ pass5 r hr
  · exact test_sound _ _ _ pass6 r hr
  · exact test_sound _ _ _ pass7 r hr
  · exact test_sound _ _ _ pass8 r hr
  · exact test_sound _ _ _ pass9 r hr
  · exact test_sound _ _ _ pass10 r hr
  · exact test_sound _ _ _ pass11 r hr
  · exact test_sound _ _ _ pass12 r hr
  · exact test_sound _ _ _ pass13 r hr
  · exact test_sound _ _ _ pass14 r hr
  · exact test_sound _ _ _ pass15 r hr


/-- One three-point row and fifteen two-point rows can be translated apart on the 49-cycle. -/
theorem triple_fifteen (R : K→Finset K) (x : K) (ys : List K) (nd : (x::ys).Nodup)
    (three : (R x).card=3) (size : ys.length ≤ 15) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::ys).toFinset :=
  one_of_cover plans tailAll
    (fun p hp=>start_sound p.bound (readyAll p hp))
    everyCovered R x ys nd three size pairs

end ToroidalSide49Mixed

namespace ToroidalSide49Mixed
open List ToroidalSide49Layers ToroidalSide49Pairs

def afterMoves (e : Shape) : List Move → Shape
  | [] => e
  | (z,k)::ms => afterMoves (advance e z k) ms

theorem run_append (e : Shape) (head tail : List Move) :
    run 7 e (head++tail) = (run 7 e head && run 7 (afterMoves e head) tail) := by
  induction head generalizing e with
  | nil => simp [run,afterMoves]
  | cons move rest ih =>
    rcases move with ⟨z,k⟩
    simp only [List.cons_append,run,afterMoves,ih,Bool.and_assoc]

theorem prefix_of_cover (n : ℕ) (plans : List PairTail)
    (valid : ∀p∈plans,tailOK p=true)
    (covers : ∀v∈parts 4 n,∃p∈plans,List.Forall₂ (·≤·) v p.cap)
    (R : K→Finset K) (xs ys : List K) (nd : (xs++ys).Nodup)
    (ready : ∀p∈plans,∃ms, (inventory ms).Perm (xs.map fun i=>canon (counts 7 (R i))) ∧
      run 7 Zero ms=true ∧ List.Forall₂ (·≤·) (afterMoves Zero ms) p.bound)
    (size : ys.length ≤ n) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (xs++ys).toFinset := by
  let raw := ys.map (fun i=>canon (counts 7 (R i)))
  have known (s : Shape) (hs:s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hs
    exact pairShape _ (pairs _ hi)
  obtain ⟨p,hp,sub,good⟩:=choose_tail n plans raw known (by simpa [raw] using size) valid covers
  obtain ⟨headMoves,kind,ok,le⟩:=ready p hp
  have keeps (ms : List Move) (e : Shape) (dim:e.length=7) (hr : run 7 e ms=true) :
      (afterMoves e ms).length=7 := by
    induction ms generalizing e with
    | nil => exact dim
    | cons a ms ih =>
      rcases a with ⟨z,k⟩
      obtain ⟨hk,ht⟩:=Bool.and_eq_true_iff.mp hr
      have hz : z.length=7 := (of_decide_eq_true hk).1
      exact ih _ (by simp [advance,dim,hz]) ht
  obtain ⟨l,perm,take⟩:=sub
  obtain ⟨tail,eq,rt⟩:=clip_from 7 p.moves _ p.bound (keeps headMoves Zero (by decide) ok) le l take good
  apply execute R (xs++ys) nd (headMoves++tail)
  · simp only [inventory,List.flatMap_append,List.map_append] at kind ⊢
    rw [←eq] at perm
    exact kind.append perm
  · rw [run_append,ok,rt]; rfl

end ToroidalSide49Mixed

namespace ToroidalSide49Mixed.Two
open ToroidalSide49Layers ToroidalSide49Pairs

private def types : List Shape := [[0,0,0,0,0,0,3],[0,0,0,0,0,1,2],[0,0,0,0,0,2,1],[0,0,0,0,1,0,2],[0,0,0,0,1,1,1],[0,0,0,0,2,0,1],[0,0,0,1,0,0,2],[0,0,0,1,0,1,1],[0,0,0,1,1,0,1],[0,0,0,2,0,0,1],[0,0,1,0,0,1,1],[0,0,1,0,1,0,1]]
private theorem types_cover : tripleTypes.all (fun a=>decide (a∈types))=true := by decide +kernel

private def early (bound a b z w : Shape) : Bool :=
  decide (canon z=a ∧ canon w=b) && run 7 Zero [(z,1),(w,1)] &&
  decide (List.Forall₂ (·≤·) (afterMoves Zero [(z,1),(w,1)]) bound)

private def tryEarly (e : Shape) (hints : ℕ) (i j : ℕ) : Bool :=
  let a := types[i]?.getD []
  let b := types[j]?.getD []
  let key := (hints >>> (6*(i*12+j)))%64
  early e a b (a.rotateLeft (key%8)) (b.rotateLeft (key/8))

private def earlyOK (e : Shape) (hints : ℕ) : Bool :=
  (List.range types.length).all fun i=>(List.range types.length).all fun j=>tryEarly e hints i j

private theorem early_sound (e : Shape) (hints : ℕ) (h : earlyOK e hints=true)
    (a b : Shape) (ha : a∈tripleTypes) (hb : b∈tripleTypes) :
    ∃z w,early e a b z w=true := by
  have ma:=of_decide_eq_true (List.all_eq_true.mp types_cover _ ha)
  have mb:=of_decide_eq_true (List.all_eq_true.mp types_cover _ hb)
  obtain ⟨i,hi,ei⟩:=List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,ej⟩:=List.mem_iff_getElem.mp mb
  have test:=List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [tryEarly,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,ei,ej] at test
  exact ⟨_,_,test⟩

private def e0 : Shape := [0,1,1,2,3,1,3]
private def seed0 : ℕ := 0x208000000000008001619000400011010410000810210000008010000800000000008001018800400010011410000080010000408410000000000200010001018000400010010401000000010000408402059041441a51051641018000410010410410208088210208408410
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE0 : earlyOK e0 seed0=true := by decide +kernel
private def e1 : Shape := [0,3,1,1,3,1,2]
private def seed1 : ℕ := 0x208400010000a08428619400410011a2141008288208208208a0940004102100004080a8002410810002420450088410210682408090000400028600a200e801840041001042042820840821060840842805944144165106112908241041061042041028288a08269aaa20aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem goodE1 : earlyOK e1 seed1=true := by decide +kernel
private def init (e : Shape) := earlyOK e (if e=e0 then seed0 else seed1)
private theorem init0 : init e0=true := by change earlyOK e0 seed0=true; exact goodE0
private theorem init1 : init e1=true := by change earlyOK e1 seed1=true; exact goodE1
private def p0 : PairTail := ⟨[11,1,1,3],e0,[(vec9,2),(vec10,3),(vec19,1),(vec2,3),(vec25,1),(vec20,2),(vec5,1),(vec27,3)]⟩
private def p1 : PairTail := ⟨[4,2,3,6],e0,[(vec24,5),(vec12,3),(vec19,2),(vec20,1),(vec16,1),(vec2,2),(vec0,1)]⟩
private def p2 : PairTail := ⟨[6,4,3,2],e0,[(vec21,4),(vec12,3),(vec20,3),(vec11,2),(vec9,2),(vec2,1)]⟩
private def p3 : PairTail := ⟨[8,2,4,1],e0,[(vec14,3),(vec18,4),(vec23,1),(vec27,3),(vec0,1),(vec4,2),(vec2,1)]⟩
private def p4 : PairTail := ⟨[4,1,6,4],e0,[(vec25,6),(vec17,3),(vec9,2),(vec0,1),(vec1,1),(vec16,1),(vec2,1)]⟩
private def p5 : PairTail := ⟨[4,6,4,1],e0,[(vec26,6),(vec7,4),(vec11,1),(vec14,2),(vec0,1),(vec5,1)]⟩
private def p6 : PairTail := ⟨[7,1,2,5],e0,[(vec24,5),(vec20,3),(vec14,3),(vec22,1),(vec3,1),(vec4,1),(vec2,1)]⟩
private def p7 : PairTail := ⟨[5,3,6,1],e1,[(vec9,3),(vec22,6),(vec19,3),(vec10,1),(vec0,1),(vec5,1)]⟩
private def p8 : PairTail := ⟨[4,9,1,1],e0,[(vec19,5),(vec3,1),(vec4,2),(vec6,1),(vec21,2),(vec9,1),(vec27,2),(vec2,1)]⟩
private def p9 : PairTail := ⟨[4,1,9,1],e0,[(vec25,6),(vec15,3),(vec9,2),(vec5,1),(vec4,1),(vec16,1),(vec2,1)]⟩
private def p10 : PairTail := ⟨[4,4,3,4],e0,[(vec23,4),(vec13,4),(vec22,2),(vec2,1),(vec0,1),(vec15,1),(vec20,2)]⟩
private def p11 : PairTail := ⟨[4,3,1,7],e0,[(vec24,5),(vec4,3),(vec16,2),(vec25,1),(vec14,2),(vec20,1),(vec0,1)]⟩
private def p12 : PairTail := ⟨[5,2,4,4],e0,[(vec23,4),(vec18,4),(vec0,1),(vec19,1),(vec14,2),(vec1,1),(vec2,2)]⟩
private def p13 : PairTail := ⟨[7,3,1,4],e0,[(vec23,4),(vec1,3),(vec20,3),(vec14,3),(vec7,1),(vec9,1)]⟩
private def p14 : PairTail := ⟨[6,6,1,2],e0,[(vec26,6),(vec2,3),(vec6,2),(vec5,1),(vec12,1),(vec14,2)]⟩
private def p15 : PairTail := ⟨[9,4,1,1],e0,[(vec21,4),(vec14,3),(vec20,3),(vec5,1),(vec24,1),(vec22,1),(vec2,2)]⟩
private def p16 : PairTail := ⟨[5,1,1,8],e0,[(vec24,5),(vec17,3),(vec2,3),(vec25,1),(vec19,1),(vec0,1),(vec14,1)]⟩
private def p17 : PairTail := ⟨[9,0,6,1],e0,[(vec14,3),(vec22,6),(vec9,2),(vec5,1),(vec17,1),(vec20,2),(vec0,1)]⟩
private def p18 : PairTail := ⟨[5,5,0,5],e0,[(vec19,5),(vec24,5),(vec2,3),(vec0,1),(vec5,1)]⟩
private def p19 : PairTail := ⟨[8,3,2,2],e0,[(vec21,3),(vec20,3),(vec14,3),(vec24,2),(vec7,2),(vec5,1),(vec2,1)]⟩
private def p20 : PairTail := ⟨[12,3,0,1],e0,[(vec2,3),(vec14,3),(vec20,3),(vec6,1),(vec21,3),(vec27,1),(vec5,1),(vec9,1)]⟩
private def p21 : PairTail := ⟨[9,1,0,6],e1,[(vec20,1),(vec2,3),(vec24,6),(vec0,2),(vec19,1),(vec5,1),(vec14,2)]⟩
private def p22 : PairTail := ⟨[5,0,8,2],e0,[(vec20,3),(vec25,6),(vec6,2),(vec7,2),(vec5,1),(vec2,1)]⟩
private def p23 : PairTail := ⟨[4,0,4,7],e1,[(vec0,2),(vec11,5),(vec18,3),(vec5,1),(vec25,1),(vec24,2),(vec27,1)]⟩
private def p24 : PairTail := ⟨[6,7,2,0],e1,[(vec4,3),(vec26,4),(vec14,3),(vec0,2),(vec7,2),(vec9,1)]⟩
private def p25 : PairTail := ⟨[12,0,3,1],e0,[(vec20,3),(vec12,3),(vec9,2),(vec24,1),(vec2,3),(vec0,1),(vec27,3)]⟩
private def p26 : PairTail := ⟨[4,5,6,0],e0,[(vec22,6),(vec19,5),(vec5,1),(vec9,2),(vec0,1)]⟩
private def p27 : PairTail := ⟨[7,4,4,0],e0,[(vec21,4),(vec14,3),(vec18,4),(vec2,3),(vec5,1)]⟩
private def p28 : PairTail := ⟨[4,2,0,9],e0,[(vec23,4),(vec10,3),(vec26,2),(vec11,2),(vec2,1),(vec9,2),(vec20,1)]⟩
private def p29 : PairTail := ⟨[7,0,4,4],e0,[(vec7,4),(vec23,4),(vec14,3),(vec20,3),(vec0,1)]⟩
private def p30 : PairTail := ⟨[5,8,0,2],e1,[(vec26,4),(vec14,3),(vec24,2),(vec1,4),(vec9,1),(vec5,1)]⟩
private def p31 : PairTail := ⟨[1,1,11,1],e0,[(vec18,4),(vec25,6),(vec3,1),(vec16,1),(vec1,1),(vec2,1)]⟩
private def p32 : PairTail := ⟨[1,6,2,5],e0,[(vec13,4),(vec25,2),(vec17,3),(vec16,2),(vec21,2),(vec2,1)]⟩
private def p33 : PairTail := ⟨[1,4,6,3],e0,[(vec22,6),(vec13,4),(vec17,3),(vec0,1)]⟩
private def p34 : PairTail := ⟨[1,4,1,8],e0,[(vec11,5),(vec21,4),(vec17,3),(vec18,1),(vec9,1)]⟩
private def p35 : PairTail := ⟨[1,3,5,5],e0,[(vec16,5),(vec26,1),(vec25,5),(vec8,2),(vec0,1)]⟩
private def p36 : PairTail := ⟨[1,9,1,3],e0,[(vec4,3),(vec26,6),(vec10,3),(vec7,1),(vec9,1)]⟩
private def p37 : PairTail := ⟨[3,6,2,3],e0,[(vec26,6),(vec6,2),(vec2,3),(vec10,1),(vec12,2)]⟩
private def p38 : PairTail := ⟨[1,7,3,3],e0,[(vec1,3),(vec17,3),(vec22,3),(vec13,4),(vec27,1)]⟩
private def p39 : PairTail := ⟨[1,1,7,5],e0,[(vec16,5),(vec25,6),(vec3,1),(vec8,1),(vec9,1)]⟩
private def p40 : PairTail := ⟨[1,6,6,1],e0,[(vec26,6),(vec7,4),(vec3,1),(vec12,1),(vec10,1),(vec14,1)]⟩
private def p41 : PairTail := ⟨[2,4,7,1],e0,[(vec21,4),(vec7,4),(vec12,3),(vec16,1),(vec20,2)]⟩
private def p42 : PairTail := ⟨[1,5,4,4],e0,[(vec7,4),(vec19,5),(vec23,4),(vec0,1)]⟩
private def p43 : PairTail := ⟨[1,11,1,1],e0,[(vec26,6),(vec13,4),(vec11,1),(vec3,1),(vec4,1),(vec2,1)]⟩
private def p44 : PairTail := ⟨[1,2,3,8],e0,[(vec16,5),(vec10,3),(vec8,2),(vec25,3),(vec27,1)]⟩
private def p45 : PairTail := ⟨[1,1,1,11],e0,[(vec6,2),(vec11,5),(vec23,4),(vec15,1),(vec26,1),(vec20,1)]⟩
private def p46 : PairTail := ⟨[1,1,5,7],e0,[(vec24,5),(vec15,3),(vec16,2),(vec25,1),(vec4,1),(vec12,1),(vec14,1)]⟩
private def p47 : PairTail := ⟨[1,8,4,1],e0,[(vec26,6),(vec12,3),(vec11,1),(vec1,2),(vec7,1),(vec9,1)]⟩
private def p48 : PairTail := ⟨[1,2,9,2],e0,[(vec25,6),(vec15,3),(vec16,2),(vec8,2),(vec2,1)]⟩
private def p49 : PairTail := ⟨[1,4,3,6],e0,[(vec24,5),(vec12,3),(vec1,3),(vec26,1),(vec16,1),(vec20,1)]⟩
private def p50 : PairTail := ⟨[2,1,8,3],e0,[(vec25,6),(vec17,3),(vec0,1),(vec1,1),(vec18,1),(vec7,1),(vec2,1)]⟩
private def p51 : PairTail := ⟨[6,1,5,2],e0,[(vec22,5),(vec14,3),(vec6,2),(vec26,1),(vec20,2),(vec5,1)]⟩
private def p52 : PairTail := ⟨[2,8,2,2],e1,[(vec1,4),(vec26,4),(vec12,2),(vec24,2),(vec14,1),(vec9,1)]⟩
private def p53 : PairTail := ⟨[2,7,1,4],e1,[(vec26,4),(vec10,4),(vec8,3),(vec7,1),(vec2,2)]⟩
private def p54 : PairTail := ⟨[2,5,1,6],e1,[(vec16,3),(vec21,5),(vec11,2),(vec24,1),(vec9,2),(vec12,1)]⟩
private def p55 : PairTail := ⟨[2,1,2,9],e1,[(vec23,4),(vec11,5),(vec21,1),(vec18,1),(vec0,1),(vec18,1),(vec9,1)]⟩
private def p56 : PairTail := ⟨[5,3,7,0],e0,[(vec25,6),(vec1,3),(vec20,3),(vec5,1),(vec7,1),(vec9,1)]⟩
private def p57 : PairTail := ⟨[4,6,0,5],e0,[(vec23,4),(vec13,4),(vec11,1),(vec0,1),(vec26,2),(vec2,2),(vec20,1)]⟩
private def p58 : PairTail := ⟨[8,5,0,2],e0,[(vec21,4),(vec9,2),(vec2,3),(vec14,3),(vec26,1),(vec17,2)]⟩
private def p59 : PairTail := ⟨[4,8,3,0],e0,[(vec19,5),(vec1,3),(vec22,3),(vec5,1),(vec9,2),(vec27,1)]⟩
private def p60 : PairTail := ⟨[4,3,4,4],e0,[(vec23,4),(vec7,4),(vec26,2),(vec20,1),(vec19,1),(vec14,2),(vec0,1)]⟩
private def p61 : PairTail := ⟨[9,1,2,3],e0,[(vec23,3),(vec14,3),(vec2,3),(vec9,2),(vec21,1),(vec15,2),(vec20,1)]⟩
private def p62 : PairTail := ⟨[7,2,3,3],e0,[(vec23,3),(vec15,3),(vec2,3),(vec19,2),(vec9,2),(vec14,1),(vec27,1)]⟩
private def p63 : PairTail := ⟨[6,0,2,7],e1,[(vec9,3),(vec16,3),(vec23,4),(vec25,2),(vec0,2),(vec14,1)]⟩
private def p64 : PairTail := ⟨[7,2,6,0],e1,[(vec8,2),(vec22,6),(vec14,3),(vec0,2),(vec9,1),(vec20,1)]⟩
private def p65 : PairTail := ⟨[1,8,0,5],e0,[(vec1,3),(vec19,5),(vec24,5),(vec5,1)]⟩
private def p66 : PairTail := ⟨[1,3,10,0],e0,[(vec25,6),(vec4,3),(vec18,4),(vec0,1)]⟩
private def p67 : PairTail := ⟨[3,0,1,10],e0,[(vec16,5),(vec24,5),(vec3,1),(vec14,3)]⟩
private def p68 : PairTail := ⟨[1,0,3,10],e0,[(vec11,5),(vec24,5),(vec15,3),(vec5,1)]⟩
private def p69 : PairTail := ⟨[3,2,6,3],e0,[(vec22,6),(vec10,3),(vec19,2),(vec5,1),(vec9,1),(vec20,1)]⟩
private def p70 : PairTail := ⟨[1,10,3,0],e0,[(vec1,3),(vec12,3),(vec13,1),(vec26,6),(vec9,1)]⟩
private def p71 : PairTail := ⟨[1,0,10,3],e0,[(vec22,6),(vec18,4),(vec10,3),(vec5,1)]⟩
private def p72 : PairTail := ⟨[2,0,6,6],e0,[(vec25,6),(vec16,5),(vec6,1),(vec9,1),(vec5,1)]⟩
private def p73 : PairTail := ⟨[1,3,0,10],e0,[(vec24,5),(vec1,3),(vec17,3),(vec11,2),(vec14,1)]⟩
private def p74 : PairTail := ⟨[3,2,8,1],e0,[(vec17,1),(vec15,2),(vec22,6),(vec19,2),(vec9,2),(vec14,1)]⟩
private def p75 : PairTail := ⟨[1,3,7,3],e0,[(vec1,3),(vec25,6),(vec17,3),(vec7,1),(vec9,1)]⟩
private def p76 : PairTail := ⟨[1,6,0,7],e0,[(vec26,6),(vec11,5),(vec6,2),(vec5,1)]⟩
private def p77 : PairTail := ⟨[1,5,8,0],e0,[(vec1,3),(vec18,4),(vec5,1),(vec26,2),(vec25,4)]⟩
private def p78 : PairTail := ⟨[2,2,5,5],e0,[(vec24,5),(vec15,3),(vec19,2),(vec22,1),(vec2,2),(vec12,1)]⟩
private def p79 : PairTail := ⟨[2,3,2,7],e0,[(vec24,5),(vec1,3),(vec16,2),(vec12,2),(vec20,1),(vec14,1)]⟩
private def p80 : PairTail := ⟨[3,4,2,5],e0,[(vec24,5),(vec1,3),(vec12,2),(vec26,1),(vec20,2),(vec14,1)]⟩
private def p81 : PairTail := ⟨[2,6,4,2],e0,[(vec26,6),(vec7,4),(vec10,2),(vec5,1),(vec14,1)]⟩
private def p82 : PairTail := ⟨[2,7,5,0],e0,[(vec26,6),(vec12,3),(vec13,1),(vec7,2),(vec0,1),(vec2,1)]⟩
private def p83 : PairTail := ⟨[2,10,0,2],e1,[(vec21,5),(vec13,5),(vec16,2),(vec5,1),(vec2,1)]⟩
private def p84 : PairTail := ⟨[10,3,0,3],e0,[(vec2,3),(vec17,3),(vec26,3),(vec14,3),(vec9,2),(vec27,1),(vec0,1)]⟩
private def p85 : PairTail := ⟨[5,4,0,6],e0,[(vec13,4),(vec17,3),(vec11,1),(vec16,1),(vec2,1),(vec24,1),(vec27,3),(vec0,1)]⟩
private def p86 : PairTail := ⟨[6,4,0,5],e0,[(vec9,2),(vec21,4),(vec20,3),(vec11,5),(vec5,1)]⟩
private def p87 : PairTail := ⟨[4,0,10,1],e0,[(vec7,4),(vec25,6),(vec5,1),(vec17,1),(vec20,2),(vec0,1)]⟩
private def p88 : PairTail := ⟨[10,1,4,0],e0,[(vec15,3),(vec27,3),(vec5,1),(vec12,1),(vec9,2),(vec2,3),(vec19,1),(vec14,1)]⟩
private def p89 : PairTail := ⟨[4,11,0,0],e0,[(vec26,6),(vec13,4),(vec0,1),(vec5,1),(vec4,1),(vec2,2)]⟩
private def p90 : PairTail := ⟨[4,1,3,7],e0,[(vec24,5),(vec12,3),(vec11,2),(vec26,1),(vec20,2),(vec0,1),(vec2,1)]⟩
private def p91 : PairTail := ⟨[5,2,3,5],e0,[(vec24,5),(vec15,3),(vec2,3),(vec19,2),(vec14,1),(vec5,1)]⟩
private def p92 : PairTail := ⟨[5,4,3,3],e0,[(vec21,4),(vec12,3),(vec20,3),(vec11,2),(vec24,1),(vec9,1),(vec2,1)]⟩
private def p93 : PairTail := ⟨[4,0,7,4],e1,[(vec6,4),(vec25,6),(vec20,1),(vec7,1),(vec5,1),(vec2,2)]⟩
private def p94 : PairTail := ⟨[1,0,0,13],e0,[(vec24,5),(vec11,5),(vec17,3),(vec0,1)]⟩
private def p95 : PairTail := ⟨[1,0,13,0],e0,[(vec22,6),(vec15,3),(vec12,3),(vec18,1),(vec9,1)]⟩
private def p96 : PairTail := ⟨[2,0,4,8],e0,[(vec7,4),(vec24,1),(vec23,3),(vec10,3),(vec16,1),(vec20,2)]⟩
private def p97 : PairTail := ⟨[1,12,0,1],e0,[(vec26,6),(vec13,4),(vec11,1),(vec5,1),(vec1,2)]⟩
private def p98 : PairTail := ⟨[3,4,4,3],e0,[(vec7,4),(vec14,3),(vec21,4),(vec17,3)]⟩
private def p99 : PairTail := ⟨[3,8,0,3],e0,[(vec10,3),(vec19,2),(vec2,3),(vec26,4),(vec8,2)]⟩
private def p100 : PairTail := ⟨[1,5,6,2],e0,[(vec22,6),(vec6,2),(vec19,5),(vec5,1)]⟩
private def p101 : PairTail := ⟨[2,1,11,0],e0,[(vec21,1),(vec25,5),(vec7,4),(vec15,2),(vec5,1),(vec20,1)]⟩
private def p102 : PairTail := ⟨[2,4,0,8],e0,[(vec11,5),(vec17,3),(vec21,4),(vec9,2)]⟩
private def p103 : PairTail := ⟨[1,2,6,5],e0,[(vec25,6),(vec16,5),(vec0,1),(vec8,2)]⟩
private def p104 : PairTail := ⟨[1,3,4,6],e0,[(vec23,4),(vec18,4),(vec1,3),(vec11,2),(vec14,1)]⟩
private def p105 : PairTail := ⟨[1,0,9,4],e0,[(vec18,4),(vec10,3),(vec24,1),(vec22,5),(vec5,1)]⟩
private def p106 : PairTail := ⟨[2,1,0,11],e0,[(vec5,1),(vec24,5),(vec1,1),(vec16,4),(vec10,2),(vec14,1)]⟩
private def p107 : PairTail := ⟨[1,9,3,1],e0,[(vec26,6),(vec1,3),(vec7,1),(vec11,1),(vec12,2),(vec9,1)]⟩
private def p108 : PairTail := ⟨[1,3,1,9],e0,[(vec24,5),(vec4,3),(vec16,2),(vec25,1),(vec10,2),(vec20,1)]⟩
private def p109 : PairTail := ⟨[1,3,9,1],e0,[(vec25,6),(vec15,3),(vec8,2),(vec4,1),(vec16,1),(vec2,1)]⟩
private def p110 : PairTail := ⟨[2,3,7,2],e0,[(vec25,6),(vec1,3),(vec16,2),(vec18,1),(vec9,1),(vec5,1)]⟩
private def p111 : PairTail := ⟨[3,7,2,2],e0,[(vec26,6),(vec14,3),(vec6,2),(vec7,2),(vec4,1)]⟩
private def p112 : PairTail := ⟨[3,1,4,6],e0,[(vec24,5),(vec12,3),(vec20,3),(vec22,1),(vec11,1),(vec1,1)]⟩
private def p113 : PairTail := ⟨[4,5,3,2],e0,[(vec26,5),(vec12,3),(vec11,2),(vec9,2),(vec0,1),(vec2,1)]⟩
private def p114 : PairTail := ⟨[4,5,1,4],e0,[(vec26,5),(vec10,3),(vec9,2),(vec22,1),(vec11,1),(vec2,1),(vec5,1)]⟩
private def p115 : PairTail := ⟨[2,3,9,0],e1,[(vec25,6),(vec18,3),(vec0,2),(vec4,3)]⟩
private def p116 : PairTail := ⟨[3,5,5,1],e1,[(vec21,5),(vec7,5),(vec17,1),(vec14,3)]⟩
private def p117 : PairTail := ⟨[16,0,0,0],e0,[(vec27,3),(vec20,3),(vec14,3),(vec0,1),(vec9,2),(vec2,3),(vec5,1)]⟩
private def p118 : PairTail := ⟨[10,6,0,0],e0,[(vec26,6),(vec14,3),(vec2,3),(vec9,2),(vec5,1),(vec0,1)]⟩
private def p119 : PairTail := ⟨[8,0,1,6],e0,[(vec2,2),(vec16,1),(vec24,5),(vec20,2),(vec0,1),(vec25,1),(vec5,1),(vec14,2)]⟩
private def p120 : PairTail := ⟨[8,0,7,0],e0,[(vec25,6),(vec20,3),(vec9,2),(vec2,3),(vec3,1)]⟩
private def p121 : PairTail := ⟨[5,6,4,0],e0,[(vec26,6),(vec0,1),(vec7,4),(vec14,3),(vec5,1)]⟩
private def p122 : PairTail := ⟨[9,0,4,2],e0,[(vec2,3),(vec10,2),(vec20,3),(vec25,4),(vec5,1),(vec9,2)]⟩
private def p123 : PairTail := ⟨[4,0,6,5],e0,[(vec16,5),(vec25,6),(vec9,2),(vec5,1),(vec0,1)]⟩
private def p124 : PairTail := ⟨[6,6,2,1],e0,[(vec26,6),(vec14,3),(vec3,1),(vec6,1),(vec9,1),(vec7,1),(vec2,2)]⟩
private def p125 : PairTail := ⟨[11,3,1,0],e0,[(vec21,3),(vec2,3),(vec14,3),(vec27,1),(vec5,1),(vec18,1),(vec20,2),(vec9,1)]⟩
private def p126 : PairTail := ⟨[4,9,2,0],e1,[(vec13,5),(vec1,4),(vec22,2),(vec27,2),(vec20,1),(vec5,1)]⟩
private def p127 : PairTail := ⟨[4,10,1,0],e1,[(vec21,5),(vec22,1),(vec13,5),(vec2,2),(vec5,1),(vec20,1)]⟩
private def p128 : PairTail := ⟨[5,0,6,4],e1,[(vec25,6),(vec6,4),(vec2,3),(vec20,1),(vec5,1)]⟩
private def p129 : PairTail := ⟨[5,0,2,8],e1,[(vec23,4),(vec6,4),(vec25,2),(vec14,1),(vec2,3),(vec20,1)]⟩
private def p130 : PairTail := ⟨[1,11,2,0],e0,[(vec8,2),(vec21,4),(vec22,2),(vec19,5),(vec2,1)]⟩
private def p131 : PairTail := ⟨[1,0,7,6],e0,[(vec25,6),(vec16,5),(vec3,1),(vec6,1),(vec9,1)]⟩
private def p132 : PairTail := ⟨[1,6,7,0],e0,[(vec26,6),(vec7,4),(vec12,3),(vec0,1)]⟩
private def p133 : PairTail := ⟨[1,1,12,0],e0,[(vec22,6),(vec12,3),(vec15,3),(vec13,1),(vec9,1)]⟩
private def p134 : PairTail := ⟨[1,2,11,0],e0,[(vec18,4),(vec25,6),(vec3,1),(vec4,2),(vec2,1)]⟩
private def p135 : PairTail := ⟨[1,13,0,0],e0,[(vec21,4),(vec13,4),(vec4,3),(vec26,2),(vec20,1)]⟩
private def p136 : PairTail := ⟨[1,0,1,12],e0,[(vec11,5),(vec6,2),(vec22,1),(vec24,2),(vec17,3),(vec27,1)]⟩
private def p137 : PairTail := ⟨[1,0,4,9],e0,[(vec18,4),(vec11,5),(vec23,4),(vec0,1)]⟩
private def p138 : PairTail := ⟨[1,7,6,0],e0,[(vec19,5),(vec22,6),(vec8,2),(vec0,1)]⟩
private def p139 : PairTail := ⟨[1,12,1,0],e0,[(vec19,5),(vec21,4),(vec4,3),(vec7,1),(vec9,1)]⟩
private def p140 : PairTail := ⟨[1,9,0,4],e0,[(vec13,4),(vec23,4),(vec1,3),(vec26,2),(vec20,1)]⟩
private def p141 : PairTail := ⟨[1,0,6,7],e0,[(vec23,4),(vec22,2),(vec11,3),(vec18,4),(vec0,1)]⟩
private def p142 : PairTail := ⟨[1,9,4,0],e0,[(vec21,4),(vec19,5),(vec22,1),(vec7,3),(vec5,1)]⟩
private def p143 : PairTail := ⟨[8,5,1,0],e0,[(vec26,5),(vec14,3),(vec2,3),(vec9,2),(vec3,1)]⟩
private def p144 : PairTail := ⟨[1,5,3,5],e0,[(vec16,5),(vec12,3),(vec21,4),(vec13,1),(vec9,1)]⟩
private def p145 : PairTail := ⟨[1,5,0,8],e0,[(vec16,5),(vec13,4),(vec26,1),(vec0,1),(vec23,3)]⟩
private def p146 : PairTail := ⟨[1,2,0,11],e0,[(vec23,4),(vec11,5),(vec26,2),(vec6,2),(vec20,1)]⟩
private def p147 : PairTail := ⟨[1,4,9,0],e0,[(vec13,4),(vec22,6),(vec15,3),(vec5,1)]⟩
private def p148 : PairTail := ⟨[9,2,3,0],e0,[(vec15,3),(vec8,2),(vec14,3),(vec27,3),(vec2,3)]⟩
private def p149 : PairTail := ⟨[2,3,4,5],e0,[(vec10,2),(vec25,4),(vec4,3),(vec16,2),(vec24,1),(vec9,1),(vec20,1)]⟩
private def p150 : PairTail := ⟨[1,10,0,3],e0,[(vec6,2),(vec19,5),(vec21,2),(vec4,3),(vec24,1),(vec27,1)]⟩
private def p151 : PairTail := ⟨[1,6,4,3],e0,[(vec10,3),(vec26,6),(vec7,4),(vec5,1)]⟩
private def p152 : PairTail := ⟨[1,1,0,12],e0,[(vec10,3),(vec13,1),(vec24,4),(vec16,5),(vec5,1)]⟩
private def p153 : PairTail := ⟨[1,5,7,1],e0,[(vec22,6),(vec19,5),(vec3,1),(vec6,1),(vec9,1)]⟩
private def p154 : PairTail := ⟨[1,6,1,6],e0,[(vec6,2),(vec23,4),(vec19,5),(vec1,1),(vec7,1),(vec2,1)]⟩
private def p155 : PairTail := ⟨[1,0,12,1],e0,[(vec7,4),(vec15,3),(vec12,3),(vec23,1),(vec25,2),(vec27,1)]⟩
private def p156 : PairTail := ⟨[2,0,10,2],e0,[(vec22,6),(vec6,2),(vec15,1),(vec12,3),(vec20,2)]⟩
private def p157 : PairTail := ⟨[1,0,8,5],e0,[(vec25,6),(vec17,3),(vec6,2),(vec7,2),(vec2,1)]⟩
private def p158 : PairTail := ⟨[1,0,11,2],e0,[(vec25,6),(vec15,3),(vec16,2),(vec7,2),(vec5,1)]⟩
private def p159 : PairTail := ⟨[1,8,1,4],e0,[(vec19,5),(vec1,3),(vec23,4),(vec7,1),(vec9,1)]⟩
private def p160 : PairTail := ⟨[1,3,2,8],e0,[(vec3,1),(vec23,3),(vec26,3),(vec11,5),(vec18,1),(vec9,1)]⟩
private def p161 : PairTail := ⟨[1,4,0,9],e0,[(vec13,4),(vec24,1),(vec16,5),(vec0,1),(vec23,3)]⟩
private def p162 : PairTail := ⟨[1,11,0,2],e0,[(vec21,4),(vec4,3),(vec16,2),(vec13,4),(vec20,1)]⟩
private def p163 : PairTail := ⟨[1,1,6,6],e0,[(vec17,3),(vec16,1),(vec22,5),(vec25,1),(vec10,2),(vec13,1),(vec9,1)]⟩
private def p164 : PairTail := ⟨[1,2,10,1],e0,[(vec25,6),(vec0,1),(vec18,4),(vec16,1),(vec4,2)]⟩
private def p165 : PairTail := ⟨[1,5,1,7],e0,[(vec11,5),(vec25,1),(vec26,5),(vec5,1),(vec6,2)]⟩
private def p166 : PairTail := ⟨[1,3,3,7],e0,[(vec1,3),(vec24,5),(vec12,3),(vec16,2),(vec20,1)]⟩
private def p167 : PairTail := ⟨[3,1,8,2],e0,[(vec15,2),(vec25,6),(vec9,2),(vec5,1),(vec4,1),(vec16,2)]⟩
private def p168 : PairTail := ⟨[1,4,4,5],e0,[(vec18,4),(vec11,5),(vec21,4),(vec5,1)]⟩
private def p169 : PairTail := ⟨[1,0,2,11],e0,[(vec23,4),(vec11,5),(vec6,2),(vec18,2),(vec20,1)]⟩
private def p170 : PairTail := ⟨[1,1,8,4],e0,[(vec22,6),(vec10,3),(vec5,1),(vec17,1),(vec13,1),(vec18,2)]⟩
private def p171 : PairTail := ⟨[1,1,10,2],e0,[(vec22,6),(vec18,4),(vec19,1),(vec10,2),(vec5,1)]⟩
private def p172 : PairTail := ⟨[1,1,4,8],e0,[(vec24,5),(vec15,3),(vec16,2),(vec25,1),(vec4,1),(vec11,1),(vec14,1)]⟩
private def p173 : PairTail := ⟨[1,8,3,2],e0,[(vec26,6),(vec12,3),(vec13,1),(vec11,1),(vec6,1),(vec1,1),(vec2,1)]⟩
private def p174 : PairTail := ⟨[3,3,6,2],e0,[(vec22,6),(vec20,3),(vec8,2),(vec13,1),(vec10,2)]⟩
private def p175 : PairTail := ⟨[2,7,3,2],e0,[(vec26,6),(vec12,3),(vec11,2),(vec9,2),(vec1,1)]⟩
private def p176 : PairTail := ⟨[4,2,5,3],e0,[(vec22,5),(vec17,3),(vec19,2),(vec9,2),(vec0,1),(vec14,1)]⟩
private def p177 : PairTail := ⟨[1,0,5,8],e1,[(vec7,5),(vec23,4),(vec10,4),(vec20,1)]⟩
private def p178 : PairTail := ⟨[1,7,0,6],e1,[(vec21,5),(vec11,5),(vec24,1),(vec8,2),(vec20,1)]⟩
private def p179 : PairTail := ⟨[1,8,5,0],e1,[(vec21,5),(vec7,5),(vec19,3),(vec5,1)]⟩
private def p180 : PairTail := ⟨[1,3,6,4],e1,[(vec4,3),(vec6,4),(vec25,6),(vec20,1)]⟩
private def p181 : PairTail := ⟨[1,9,2,2],e1,[(vec19,3),(vec10,1),(vec11,1),(vec4,2),(vec21,4),(vec7,2),(vec9,1)]⟩
private def p182 : PairTail := ⟨[1,1,2,10],e1,[(vec23,4),(vec16,3),(vec25,2),(vec1,1),(vec10,1),(vec6,2),(vec9,1)]⟩
private def p183 : PairTail := ⟨[1,3,8,2],e1,[(vec22,6),(vec8,3),(vec15,2),(vec10,2),(vec14,1)]⟩
private def p184 : PairTail := ⟨[1,4,7,2],e1,[(vec26,4),(vec7,5),(vec25,2),(vec10,2),(vec5,1)]⟩
private def p185 : PairTail := ⟨[1,2,1,10],e1,[(vec6,4),(vec11,5),(vec22,1),(vec24,1),(vec26,2),(vec5,1)]⟩
private def p186 : PairTail := ⟨[3,5,2,4],e1,[(vec2,3),(vec15,2),(vec23,4),(vec13,5)]⟩
private def p187 : PairTail := ⟨[1,4,5,4],e1,[(vec10,4),(vec21,1),(vec22,5),(vec8,3),(vec20,1)]⟩
private def p188 : PairTail := ⟨[1,4,8,1],e1,[(vec17,1),(vec7,5),(vec12,2),(vec22,1),(vec21,4),(vec14,1)]⟩
private def p189 : PairTail := ⟨[1,7,5,1],e1,[(vec7,5),(vec24,1),(vec21,4),(vec19,3),(vec5,1)]⟩
private def p190 : PairTail := ⟨[0,2,7,4],e0,[(vec8,2),(vec25,6),(vec15,1),(vec16,4)]⟩
private def p191 : PairTail := ⟨[0,10,1,2],e0,[(vec19,5),(vec4,3),(vec21,1),(vec7,1),(vec21,1),(vec24,2)]⟩
private def p192 : PairTail := ⟨[0,1,3,9],e0,[(vec24,5),(vec12,3),(vec11,2),(vec26,1),(vec16,2)]⟩
private def p193 : PairTail := ⟨[0,1,9,3],e0,[(vec25,6),(vec17,3),(vec1,1),(vec7,3)]⟩
private def p194 : PairTail := ⟨[0,2,2,9],e0,[(vec24,5),(vec4,2),(vec11,3),(vec17,1),(vec15,2)]⟩
private def p195 : PairTail := ⟨[0,2,4,7],e0,[(vec24,5),(vec12,3),(vec19,2),(vec22,1),(vec16,2)]⟩
private def p196 : PairTail := ⟨[0,2,5,6],e0,[(vec24,5),(vec15,3),(vec19,2),(vec22,1),(vec12,1),(vec11,1)]⟩
private def p197 : PairTail := ⟨[0,2,8,3],e0,[(vec25,6),(vec17,3),(vec1,2),(vec7,2)]⟩
private def p198 : PairTail := ⟨[0,4,2,7],e0,[(vec24,5),(vec1,3),(vec16,2),(vec12,2),(vec19,1)]⟩
private def p199 : PairTail := ⟨[0,5,2,6],e0,[(vec24,5),(vec4,3),(vec15,2),(vec10,1),(vec19,2)]⟩
private def p200 : PairTail := ⟨[0,6,3,4],e0,[(vec26,6),(vec12,3),(vec11,2),(vec6,2)]⟩
private def p201 : PairTail := ⟨[0,6,5,2],e0,[(vec26,6),(vec7,4),(vec10,2),(vec12,1)]⟩
private def p202 : PairTail := ⟨[0,7,1,5],e0,[(vec26,6),(vec11,5),(vec3,1),(vec8,1)]⟩
private def p203 : PairTail := ⟨[0,7,2,4],e0,[(vec26,6),(vec10,3),(vec11,1),(vec8,1),(vec7,2)]⟩
private def p204 : PairTail := ⟨[0,7,4,2],e0,[(vec26,6),(vec12,3),(vec11,2),(vec1,1),(vec7,1)]⟩
private def p205 : PairTail := ⟨[0,8,2,3],e0,[(vec26,6),(vec10,3),(vec4,2),(vec7,2)]⟩
private def p206 : PairTail := ⟨[0,10,2,1],e0,[(vec26,6),(vec1,3),(vec11,1),(vec12,2),(vec13,1)]⟩
private def p207 : PairTail := ⟨[2,2,1,8],e0,[(vec24,5),(vec10,3),(vec19,2),(vec22,1),(vec2,2)]⟩
private def p208 : PairTail := ⟨[2,3,5,3],e0,[(vec22,5),(vec10,3),(vec19,2),(vec8,1),(vec20,1),(vec9,1)]⟩
private def p209 : PairTail := ⟨[2,4,5,2],e0,[(vec25,5),(vec1,3),(vec16,2),(vec8,1),(vec9,1),(vec20,1)]⟩
private def p210 : PairTail := ⟨[2,5,3,3],e0,[(vec26,5),(vec12,3),(vec11,2),(vec6,1),(vec9,1),(vec2,1)]⟩
private def p211 : PairTail := ⟨[0,5,5,3],e1,[(vec21,5),(vec12,3),(vec16,3),(vec7,2)]⟩
private structure Verified where
  plan : PairTail
  tail : tailOK plan=true
  early : init plan.bound=true

set_option maxHeartbeats 0 in
private def q0 : Verified := ⟨p0,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q1 : Verified := ⟨p1,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q2 : Verified := ⟨p2,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q3 : Verified := ⟨p3,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q4 : Verified := ⟨p4,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q5 : Verified := ⟨p5,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q6 : Verified := ⟨p6,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q7 : Verified := ⟨p7,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q8 : Verified := ⟨p8,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q9 : Verified := ⟨p9,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q10 : Verified := ⟨p10,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q11 : Verified := ⟨p11,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q12 : Verified := ⟨p12,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q13 : Verified := ⟨p13,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q14 : Verified := ⟨p14,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q15 : Verified := ⟨p15,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q16 : Verified := ⟨p16,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q17 : Verified := ⟨p17,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q18 : Verified := ⟨p18,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q19 : Verified := ⟨p19,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q20 : Verified := ⟨p20,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q21 : Verified := ⟨p21,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q22 : Verified := ⟨p22,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q23 : Verified := ⟨p23,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q24 : Verified := ⟨p24,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q25 : Verified := ⟨p25,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q26 : Verified := ⟨p26,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q27 : Verified := ⟨p27,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q28 : Verified := ⟨p28,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q29 : Verified := ⟨p29,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q30 : Verified := ⟨p30,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q31 : Verified := ⟨p31,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q32 : Verified := ⟨p32,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q33 : Verified := ⟨p33,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q34 : Verified := ⟨p34,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q35 : Verified := ⟨p35,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q36 : Verified := ⟨p36,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q37 : Verified := ⟨p37,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q38 : Verified := ⟨p38,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q39 : Verified := ⟨p39,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q40 : Verified := ⟨p40,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q41 : Verified := ⟨p41,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q42 : Verified := ⟨p42,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q43 : Verified := ⟨p43,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q44 : Verified := ⟨p44,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q45 : Verified := ⟨p45,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q46 : Verified := ⟨p46,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q47 : Verified := ⟨p47,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q48 : Verified := ⟨p48,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q49 : Verified := ⟨p49,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q50 : Verified := ⟨p50,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q51 : Verified := ⟨p51,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q52 : Verified := ⟨p52,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q53 : Verified := ⟨p53,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q54 : Verified := ⟨p54,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q55 : Verified := ⟨p55,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q56 : Verified := ⟨p56,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q57 : Verified := ⟨p57,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q58 : Verified := ⟨p58,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q59 : Verified := ⟨p59,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q60 : Verified := ⟨p60,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q61 : Verified := ⟨p61,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q62 : Verified := ⟨p62,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q63 : Verified := ⟨p63,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q64 : Verified := ⟨p64,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q65 : Verified := ⟨p65,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q66 : Verified := ⟨p66,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q67 : Verified := ⟨p67,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q68 : Verified := ⟨p68,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q69 : Verified := ⟨p69,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q70 : Verified := ⟨p70,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q71 : Verified := ⟨p71,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q72 : Verified := ⟨p72,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q73 : Verified := ⟨p73,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q74 : Verified := ⟨p74,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q75 : Verified := ⟨p75,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q76 : Verified := ⟨p76,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q77 : Verified := ⟨p77,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q78 : Verified := ⟨p78,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q79 : Verified := ⟨p79,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q80 : Verified := ⟨p80,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q81 : Verified := ⟨p81,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q82 : Verified := ⟨p82,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q83 : Verified := ⟨p83,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q84 : Verified := ⟨p84,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q85 : Verified := ⟨p85,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q86 : Verified := ⟨p86,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q87 : Verified := ⟨p87,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q88 : Verified := ⟨p88,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q89 : Verified := ⟨p89,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q90 : Verified := ⟨p90,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q91 : Verified := ⟨p91,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q92 : Verified := ⟨p92,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q93 : Verified := ⟨p93,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q94 : Verified := ⟨p94,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q95 : Verified := ⟨p95,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q96 : Verified := ⟨p96,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q97 : Verified := ⟨p97,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q98 : Verified := ⟨p98,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q99 : Verified := ⟨p99,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q100 : Verified := ⟨p100,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q101 : Verified := ⟨p101,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q102 : Verified := ⟨p102,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q103 : Verified := ⟨p103,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q104 : Verified := ⟨p104,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q105 : Verified := ⟨p105,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q106 : Verified := ⟨p106,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q107 : Verified := ⟨p107,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q108 : Verified := ⟨p108,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q109 : Verified := ⟨p109,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q110 : Verified := ⟨p110,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q111 : Verified := ⟨p111,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q112 : Verified := ⟨p112,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q113 : Verified := ⟨p113,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q114 : Verified := ⟨p114,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q115 : Verified := ⟨p115,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q116 : Verified := ⟨p116,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q117 : Verified := ⟨p117,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q118 : Verified := ⟨p118,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q119 : Verified := ⟨p119,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q120 : Verified := ⟨p120,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q121 : Verified := ⟨p121,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q122 : Verified := ⟨p122,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q123 : Verified := ⟨p123,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q124 : Verified := ⟨p124,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q125 : Verified := ⟨p125,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q126 : Verified := ⟨p126,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q127 : Verified := ⟨p127,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q128 : Verified := ⟨p128,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q129 : Verified := ⟨p129,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q130 : Verified := ⟨p130,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q131 : Verified := ⟨p131,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q132 : Verified := ⟨p132,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q133 : Verified := ⟨p133,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q134 : Verified := ⟨p134,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q135 : Verified := ⟨p135,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q136 : Verified := ⟨p136,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q137 : Verified := ⟨p137,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q138 : Verified := ⟨p138,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q139 : Verified := ⟨p139,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q140 : Verified := ⟨p140,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q141 : Verified := ⟨p141,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q142 : Verified := ⟨p142,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q143 : Verified := ⟨p143,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q144 : Verified := ⟨p144,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q145 : Verified := ⟨p145,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q146 : Verified := ⟨p146,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q147 : Verified := ⟨p147,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q148 : Verified := ⟨p148,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q149 : Verified := ⟨p149,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q150 : Verified := ⟨p150,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q151 : Verified := ⟨p151,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q152 : Verified := ⟨p152,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q153 : Verified := ⟨p153,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q154 : Verified := ⟨p154,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q155 : Verified := ⟨p155,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q156 : Verified := ⟨p156,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q157 : Verified := ⟨p157,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q158 : Verified := ⟨p158,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q159 : Verified := ⟨p159,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q160 : Verified := ⟨p160,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q161 : Verified := ⟨p161,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q162 : Verified := ⟨p162,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q163 : Verified := ⟨p163,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q164 : Verified := ⟨p164,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q165 : Verified := ⟨p165,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q166 : Verified := ⟨p166,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q167 : Verified := ⟨p167,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q168 : Verified := ⟨p168,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q169 : Verified := ⟨p169,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q170 : Verified := ⟨p170,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q171 : Verified := ⟨p171,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q172 : Verified := ⟨p172,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q173 : Verified := ⟨p173,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q174 : Verified := ⟨p174,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q175 : Verified := ⟨p175,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q176 : Verified := ⟨p176,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q177 : Verified := ⟨p177,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q178 : Verified := ⟨p178,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q179 : Verified := ⟨p179,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q180 : Verified := ⟨p180,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q181 : Verified := ⟨p181,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q182 : Verified := ⟨p182,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q183 : Verified := ⟨p183,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q184 : Verified := ⟨p184,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q185 : Verified := ⟨p185,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q186 : Verified := ⟨p186,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q187 : Verified := ⟨p187,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q188 : Verified := ⟨p188,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q189 : Verified := ⟨p189,by decide +kernel,init1⟩
set_option maxHeartbeats 0 in
private def q190 : Verified := ⟨p190,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q191 : Verified := ⟨p191,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q192 : Verified := ⟨p192,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q193 : Verified := ⟨p193,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q194 : Verified := ⟨p194,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q195 : Verified := ⟨p195,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q196 : Verified := ⟨p196,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q197 : Verified := ⟨p197,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q198 : Verified := ⟨p198,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q199 : Verified := ⟨p199,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q200 : Verified := ⟨p200,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q201 : Verified := ⟨p201,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q202 : Verified := ⟨p202,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q203 : Verified := ⟨p203,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q204 : Verified := ⟨p204,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q205 : Verified := ⟨p205,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q206 : Verified := ⟨p206,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q207 : Verified := ⟨p207,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q208 : Verified := ⟨p208,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q209 : Verified := ⟨p209,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q210 : Verified := ⟨p210,by decide +kernel,init0⟩
set_option maxHeartbeats 0 in
private def q211 : Verified := ⟨p211,by decide +kernel,init1⟩

private def verified : List Verified := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131,q132,q133,q134,q135,q136,q137,q138,q139,q140,q141,q142,q143,q144,q145,q146,q147,q148,q149,q150,q151,q152,q153,q154,q155,q156,q157,q158,q159,q160,q161,q162,q163,q164,q165,q166,q167,q168,q169,q170,q171,q172,q173,q174,q175,q176,q177,q178,q179,q180,q181,q182,q183,q184,q185,q186,q187,q188,q189,q190,q191,q192,q193,q194,q195,q196,q197,q198,q199,q200,q201,q202,q203,q204,q205,q206,q207,q208,q209,q210,q211]
private def plans : List PairTail := verified.map Verified.plan

private theorem tailAll (p : PairTail) (hp:p∈plans) : tailOK p=true := by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hp
  exact q.tail

private theorem readyAll (p : PairTail) (hp:p∈plans) : init p.bound=true := by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hp
  exact q.early

private def tags0 : ℕ := 0x878b61822ba246cebf968e6bb5248cb32fadcd9f418abdcc26cbcab28428c997c8209a4c4d9964d32a90c7a59193bcb821bba831c622a1426db74bb42368a6a06c4986a430c5be67c4c32cc2b992851fabc1aa27a32eacc0b62d985f9b9e47699d838db18944a9885e
private def tags1 : ℕ := 0x612b2b462b53466b24242f2f342441522f262635412828512620204c4d28642a2a20364c4d2921212a31312222426d4b212323314f22494230304b6723682c2c6c491f1f303227272e2e2c372d2d5f1f47476927482e6044442d5e
private def tags2 : ℕ := 0x597f537e08533b34346352af3435355205512535391a7451d2ba36362929d1620a50366673296ed03c954f0b66734a6e454e4e014fcf1c65093232044e705a37376a65579c325d4848176037436a
private def tags3 : ℕ := 0x5908083b081e3b6f6f6305052525391a05712572121a74620a0a50553807ae3c0a500b0b4a4a45450c01010b1c0909a7040470015a101c5709165d047b1717814343
private def tags4 : ℕ := 0x8080818081e05050e3905057172121a05020a0a1207073c0a0a0b0b3807b00c0101010b090904040401010b100909160404170117101c
private def tags5 : ℕ := 0x1e181e180e0e797c0e121b02025c120707025c0d1207070c0c0c5b553807330c0c061010161616800c5b3f1010
private def tags6 : ℕ := 0x180e0e180e0e020202561b02020d0d4003023e0d564033333e0606157811331d1d063f3f
private def tags7 : ℕ := 0x768f3a1b0f3a1b130d0d0303130d0d40033e06060611111d1d060615
private def tags8 : ℕ := 0x3a0f0f130f1303031354030313001511037a3d7715
private def tags9 : ℕ := 0xf0f0f940f54583d000011113d0015
private def tags10 : ℕ := 0x147d1458000019190000
private def tags11 : ℕ := 0x140000190000
private def tags12 : ℕ := 0x141914
private def tags13 : ℕ := 0x75

private def testTags (a : ℕ) : ℕ→List (List ℕ)→Bool
  | _,[] => true
  | blob,t::rest =>
    decide (List.Forall₂ (·≤·) (a::t) (plans.getD (blob%256) ⟨[],[],[]⟩).1) &&
    (decide (blob%256 < plans.length) && testTags a (blob/256) rest)

private theorem test_sound (a blob : ℕ) (tails : List (List ℕ)) (ok : testTags a blob tails=true) :
    ∀v∈tails,∃p∈plans,List.Forall₂ (·≤·) (a::v) p.cap := by
  induction tails generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨room,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp good
    intro v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · exact ⟨_,by rw [List.getD_eq_getElem _ _ (of_decide_eq_true hk)]; exact List.getElem_mem _,of_decide_eq_true room⟩
    · exact ih _ rest v inside

set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass0 : testTags 0 tags0 (parts 3 13)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass1 : testTags 1 tags1 (parts 3 12)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass2 : testTags 2 tags2 (parts 3 11)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass3 : testTags 3 tags3 (parts 3 10)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass4 : testTags 4 tags4 (parts 3 9)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass5 : testTags 5 tags5 (parts 3 8)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass6 : testTags 6 tags6 (parts 3 7)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass7 : testTags 7 tags7 (parts 3 6)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass8 : testTags 8 tags8 (parts 3 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass9 : testTags 9 tags9 (parts 3 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass10 : testTags 10 tags10 (parts 3 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass11 : testTags 11 tags11 (parts 3 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass12 : testTags 12 tags12 (parts 3 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem pass13 : testTags 13 tags13 (parts 3 0)=true := by decide +kernel

private theorem everyCovered (v : List ℕ) (mem : v∈parts 4 13) :
    ∃p∈plans,List.Forall₂ (·≤·) v p.cap := by
  change v ∈ (List.range 14).flatMap (fun a=>(parts 3 (13-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp ha
  interval_cases a
  · exact test_sound _ _ _ pass0 r hr
  · exact test_sound _ _ _ pass1 r hr
  · exact test_sound _ _ _ pass2 r hr
  · exact test_sound _ _ _ pass3 r hr
  · exact test_sound _ _ _ pass4 r hr
  · exact test_sound _ _ _ pass5 r hr
  · exact test_sound _ _ _ pass6 r hr
  · exact test_sound _ _ _ pass7 r hr
  · exact test_sound _ _ _ pass8 r hr
  · exact test_sound _ _ _ pass9 r hr
  · exact test_sound _ _ _ pass10 r hr
  · exact test_sound _ _ _ pass11 r hr
  · exact test_sound _ _ _ pass12 r hr
  · exact test_sound _ _ _ pass13 r hr

/-- Two three-point rows and thirteen two-point rows can be translated apart on the 49-cycle. -/
theorem two_thirteen (R : K→Finset K) (x y : K) (ys : List K) (nd : (x::y::ys).Nodup)
    (hx : (R x).card=3) (hy : (R y).card=3) (size : ys.length ≤ 13) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::y::ys).toFinset := by
  apply prefix_of_cover 13 plans tailAll everyCovered R [x,y] ys nd _ size pairs
  intro p hp
  have ok:=readyAll p hp
  obtain ⟨z,w,test⟩:=early_sound _ _ ok _ _ (triple_type _ hx) (triple_type _ hy)
  obtain ⟨st,le⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨k,rt⟩:=Bool.and_eq_true_iff.mp st
  obtain ⟨kz,kw⟩:=of_decide_eq_true k
  refine ⟨[(z,1),(w,1)],?_,rt,of_decide_eq_true le⟩
  change [canon z,canon w].Perm [canon (counts 7 (R x)),canon (counts 7 (R y))]
  rw [kz,kw]

end ToroidalSide49Mixed.Two

namespace ToroidalSide49Mixed
open List ToroidalSide49Layers ToroidalSide49Pairs

abbrev PrefixFits (kinds : List Shape) (e : Shape) :=
  ∃ms, (inventory ms).Perm kinds ∧ run 7 Zero ms=true ∧
    List.Forall₂ (·≤·) (afterMoves Zero ms) e

theorem groups_pack (n : ℕ) (groups : List (List Shape))
    (cover : ∀v∈parts 4 n,∃g∈groups,∀e∈g,∃p : PairTail,
      tailOK p=true ∧ p.bound=e ∧ List.Forall₂ (·≤·) v p.cap)
    (R : K→Finset K) (xs ys : List K) (nd : (xs++ys).Nodup)
    (ready : ∀g∈groups,∃e∈g,PrefixFits (xs.map fun i=>canon (counts 7 (R i))) e)
    (size : ys.length ≤ n) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (xs++ys).toFinset := by
  let raw := ys.map (fun i=>canon (counts 7 (R i)))
  let big := raw ++ List.replicate (n-raw.length) mono
  have inside (t : Shape) (ht:t∈big) : t∈shapes := by
    rcases List.mem_append.mp ht with old|fresh
    · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp old
      exact pairShape _ (pairs _ hi)
    · have eq := (List.mem_replicate.mp fresh).2
      subst t
      simp [shapes]
  have mass : (freq big).sum=n := by
    rw [freq_sum big inside]
    simp [big,raw] <;> omega
  have mem:=parts_mem (freq big)
  rw [mass] at mem
  obtain ⟨g,hg,tails⟩:=cover _ mem
  obtain ⟨e,he,headMoves,kind,ok,le⟩:=ready g hg
  obtain ⟨p,hp,eq,sub⟩:=tails e he
  obtain ⟨cap,good⟩:=Bool.and_eq_true_iff.mp hp
  rw [←of_decide_eq_true cap] at sub
  have keep : raw.Subperm big := (List.sublist_append_left ..).subperm
  obtain ⟨l,perm,take⟩:=keep.trans (sub_of_freq big _ inside sub)
  have keeps (ms : List Move) (v : Shape) (dim:v.length=7) (hr : run 7 v ms=true) :
      (afterMoves v ms).length=7 := by
    induction ms generalizing v with
    | nil => exact dim
    | cons a ms ih =>
      rcases a with ⟨z,k⟩
      obtain ⟨hk,ht⟩:=Bool.and_eq_true_iff.mp hr
      have hz : z.length=7 := (of_decide_eq_true hk).1
      exact ih _ (by simp [advance,dim,hz]) ht
  rw [←eq] at le
  obtain ⟨tail,inv,rt⟩:=clip_from 7 p.moves _ p.bound (keeps headMoves Zero (by decide) ok) le l take good
  apply execute R (xs++ys) nd (headMoves++tail)
  · simp only [inventory,List.flatMap_append,List.map_append] at kind ⊢
    rw [←inv] at perm
    exact kind.append perm
  · rw [run_append,ok,rt]; rfl

end ToroidalSide49Mixed

namespace ToroidalSide49Mixed
open List ToroidalSide49Layers ToroidalSide49Pairs

structure CheckedTail where
  plan : PairTail
  checked : tailOK plan=true

def GroupTail (g : List Shape) (v : Shape) : Prop :=
  ∀e∈g,∃p : PairTail,tailOK p=true ∧ p.bound=e ∧ List.Forall₂ (·≤·) v p.cap

def groupTest (get : ℕ→CheckedTail) (v : Shape) : List Shape → ℕ → Bool
  | [], _ => true
  | e::rest, code =>
    let p := (get (code%512)).plan
    decide (p.bound=e ∧ List.Forall₂ (·≤·) v p.cap) && groupTest get v rest (code/512)

theorem group_sound (get : ℕ→CheckedTail) (v : Shape) (g : List Shape) (code : ℕ)
    (h : groupTest get v g code=true) : GroupTail g v := by
  induction g generalizing code with
  | nil => simp [GroupTail]
  | cons e rest ih =>
    obtain ⟨yes,ok⟩:=Bool.and_eq_true_iff.mp h
    intro b hb
    rcases List.mem_cons.mp hb with rfl|inRest
    · exact ⟨_,(get (code%512)).checked,of_decide_eq_true yes⟩
    · exact ih _ ok b inRest

def tailTable (get : ℕ→CheckedTail) (gs : List (List Shape)) (stride a : ℕ) :
    List Shape → ℕ → Bool
  | [], _ => true
  | v::rest,blob =>
    decide (blob%16 < gs.length) &&
    (groupTest get (a::v) (gs.getD (blob%16) []) ((blob%stride)/16) &&
      tailTable get gs stride a rest (blob/stride))

theorem table_sound (get : ℕ→CheckedTail) (gs : List (List Shape)) (stride a : ℕ)
    (vs : List Shape) (blob : ℕ) (h : tailTable get gs stride a vs blob=true) :
    ∀v∈vs,∃g∈gs,GroupTail g (a::v) := by
  induction vs generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨hi,more⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨pre,rest⟩:=Bool.and_eq_true_iff.mp more
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · refine ⟨_,?_,group_sound _ _ _ _ pre⟩
      rw [List.getD_eq_getElem _ _ (of_decide_eq_true hi)]
      exact List.getElem_mem _
    · exact ih _ rest v hv

end ToroidalSide49Mixed

namespace ToroidalSide49Mixed
open List ToroidalSide49Layers ToroidalSide49Pairs

abbrev EarlyGroup (j : ℕ) (group : List Shape) := ∀raw : List Shape,raw.length=j →
    (∀a∈raw,a∈tripleTypes) → ∃e∈group,PrefixFits raw e

namespace Early

def words (n : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | j+1,lo => (List.range (n-lo)).flatMap fun t=>(words n j (lo+t)).map ((lo+t)::·)

theorem mem_words (n lo : ℕ) (xs : List ℕ) (ordered : xs.Pairwise (·≤·))
    (inside : ∀i∈xs,lo ≤ i ∧ i < n) : xs∈words n xs.length lo := by
  induction xs generalizing lo with
  | nil => simp [words]
  | cons x xs ih =>
    obtain ⟨lower,upper⟩:=inside x (by simp)
    obtain ⟨first,rest⟩:=List.pairwise_cons.mp ordered
    have tail:=ih x rest (fun i hi=>⟨first i hi,(inside i (by simp [hi])).2⟩)
    simp only [List.length_cons,words,List.mem_flatMap]
    refine ⟨x-lo,List.mem_range.mpr (by omega),?_⟩
    rw [show lo+(x-lo)=x by omega]
    exact List.mem_map_of_mem tail

def atKind (types : List Shape) (i : ℕ) : Shape := types[i]?.getD []

def rotationFacts (types : List Shape) : Bool := ([]::types).all fun v=>
  (List.range 8).all fun r=>decide (canon (v.rotateLeft r)=v)

private theorem rotates (types : List Shape) (verified : rotationFacts types=true)
    (i k : ℕ) : canon ((atKind types i).rotateLeft (k%8))=atKind types i := by
  have mem : atKind types i∈[]::types := by
    cases h : types[i]? with
    | none => simp [atKind,h]
    | some t => exact List.mem_cons_of_mem _ (by simpa [atKind,h] using (List.mem_of_getElem? h))
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp verified _ mem)
    _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))

def digits (j key : ℕ) := (List.range j).map fun i=>(key >>> (5*i))%32

def sourceID (v : List ℕ) (k : ℕ) : ℕ := v[k/8]?.getD 0

def movesFor (types : List Shape) (v ds : List ℕ) : List Move :=
  ds.map fun k=>((atKind types (sourceID v k)).rotateLeft (k%8),1)

theorem kinds (types : List Shape) (v ds : List ℕ) (facts : rotationFacts types=true) :
    inventory (movesFor types v ds)=(ds.map (sourceID v)).map (atKind types) := by
  induction ds with
  | nil => rfl
  | cons k ds ih =>
    change canon ((atKind types (sourceID v k)).rotateLeft (k%8)) ::
      inventory (movesFor types v ds) = atKind types (sourceID v k) :: _
    rw [rotates types facts,ih]

def check (types group : List Shape) (v : List ℕ) (key : ℕ) : Bool :=
  let slot := key >>> (5*v.length)
  let ds := digits v.length key
  let ms := movesFor types v ds
  decide (slot < group.length) && decide ((ds.map (sourceID v)).Perm v) &&
    run 7 Zero ms && decide (List.Forall₂ (·≤·) (afterMoves Zero ms) (atKind group slot))

theorem sound (types group : List Shape) (v : List ℕ) (key : ℕ)
    (facts : rotationFacts types=true) (ok : check types group v key=true) :
    ∃e∈group,PrefixFits (v.map (atKind types)) e := by
  obtain ⟨h,le⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨h,run⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨bound,pr⟩:=Bool.and_eq_true_iff.mp h
  have lt:=of_decide_eq_true bound
  refine ⟨_,?_,_,?_,run,of_decide_eq_true le⟩
  · simpa only [atKind,List.getElem?_eq_getElem lt,Option.getD_some] using
      (List.getElem_mem (l:=group) (n:=key >>> (5*v.length)) lt)
  · rw [kinds _ _ _ facts]
    exact (of_decide_eq_true pr).map _

/-- One fixed-width word per sorted multiset of row types, in list order. -/
def table (types group : List Shape) (bits : ℕ) : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | v::vs,blob => check types group v (blob%2^bits) && table types group bits vs (blob >>> bits)

theorem table_sound (types group : List Shape) (bits : ℕ) (vs : List (List ℕ)) (blob : ℕ)
    (facts : rotationFacts types=true) (ok : table types group bits vs blob=true) :
    ∀v∈vs,∃e∈group,PrefixFits (v.map (atKind types)) e := by
  induction vs generalizing blob with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨take,rest⟩:=Bool.and_eq_true_iff.mp ok
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact sound _ _ _ _ facts take
    · exact ih _ rest _ hw

theorem of_words (types group : List Shape) (j : ℕ)
    (complete : ∀a∈tripleTypes,a∈types)
    (packed : ∀v∈words types.length j 0,∃e∈group,PrefixFits (v.map (atKind types)) e) :
    EarlyGroup j group := by
  intro raw len known
  let ids:=raw.map types.idxOf
  let s:=ids.insertionSort (·≤·)
  have ord : s.Perm ids := List.perm_insertionSort _ _
  have limits (i : ℕ) (hi:i∈s) : 0 ≤ i ∧ i < types.length := by
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (ord.mem_iff.mp hi)
    exact ⟨Nat.zero_le _,List.idxOf_lt_length_of_mem (complete _ (known _ ha))⟩
  have inside:=mem_words _ _ s (List.pairwise_insertionSort _ _) limits
  have sz : s.length=j := ord.length_eq.trans ((List.length_map ..).trans len)
  rw [sz] at inside
  obtain ⟨e,he,ms,perm,ok,le⟩:=packed s inside
  have back : ids.map (atKind types)=raw := by
    change (raw.map types.idxOf).map (atKind types)=raw
    calc
      _ = raw.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        simp only [Function.comp_apply,atKind,List.getElem?_idxOf (complete a (known a ha)),Option.getD_some,id_eq]
      _ = raw := List.map_id _
  exact ⟨e,he,ms,by simpa only [back] using perm.trans (ord.map (atKind types)),ok,le⟩

end Early
end ToroidalSide49Mixed

namespace ToroidalSide49Mixed.Three
open ToroidalSide49Layers ToroidalSide49Pairs
def e0 : Shape := [3,1,3,1,3,1,1]
def e1 : Shape := [3,3,1,1,3,1,1]
def e2 : Shape := [3,1,3,3,1,1,1]
def e3 : Shape := [2,3,2,1,1,1,1]
def e4 : Shape := [2,1,3,1,2,1,1]
def e5 : Shape := [1,1,3,3,1,3,0]
def bounds : List Shape := [e0,e1,e2,e3,e4,e5]
def g0 : List Shape := [e0]
def g1 : List Shape := [e1]
def g2 : List Shape := [e2]
def g3 : List Shape := [e5,e4,e3]
def groups : List (List Shape) := [g0,g1,g2,g3]
end ToroidalSide49Mixed.Three

namespace ToroidalSide49Mixed.Three
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

def triKinds : List Shape := [[0,0,0,0,0,0,3],[0,0,0,0,0,1,2],[0,0,0,0,0,2,1],[0,0,0,0,1,0,2],[0,0,0,0,1,1,1],[0,0,0,0,2,0,1],[0,0,0,1,0,0,2],[0,0,0,1,0,1,1],[0,0,0,1,1,0,1],[0,0,0,2,0,0,1],[0,0,1,0,0,1,1],[0,0,1,0,1,0,1]]
theorem allTriKinds : ∀a∈tripleTypes,a∈triKinds := by
  have yes : tripleTypes.all (fun a=>decide (a∈triKinds))=true := by decide +kernel
  exact fun a h=>of_decide_eq_true (List.all_eq_true.mp yes a h)

theorem orientations : rotationFacts triKinds=true := by decide +kernel

end ToroidalSide49Mixed.Three

namespace ToroidalSide49Mixed.Three.Proof0
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x5162516251624d224d224d22516241624562512251624162456251625162458251824d8245824d825944458241824582458241825182490651624162456251624182516251625962458241824d824582418251c251824d8259825162416245a25162516251a25162516259625562518241824d824582418259445182598259824dc25982458259824d824d82418251c241c455825982558259825982
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g0 16 ((words 12 2 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x5102490255024122552259645142414245425142498251c24582512251224982458245c2498245825982514241424582514251425182514241824182458251824582518251025102418241824d4449824582598251824182598241a241a245a251a245a251a249a241a251a24d264182418245c251824582598251824182598245c45982
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g0 16 ((words 12 2 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x4d414961556141615561592541614d414d415141416155614d8151415161498149814d814981498159814d414d414d414d414d4151815141416149814d8151415141514151415141418149814d814181498159815181498159434161556159a34961516159615161516151a15561
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g0 16 ((words 12 2 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0x4502490249024d2249224d225102510245024922490255024d2249024d22458245824d824d8249825982454259424d424d42414259045104514241424d024d024d02512251024d02458245824d8241824182598249c241825982
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g0 16 ((words 12 2 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x494049405540496055605960494049404d4051414940556059604960512249c049c04d4049c04d405141494049404d40494049405940514049405540596049404d80594049405140
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g0 16 ((words 12 2 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x492051405140492049204d204920552045404920514045604d204d204d2045c051c045c045c04dc05144454051404d4045404d4049825140
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g0 16 ((words 12 2 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x510249024902412249224d22510249824502512249024d224d2251224d22498249824d82458245825982
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g0 16 ((words 12 2 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x494049a0554149c055c05961494055015940490141415561596151415941
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g0 16 ((words 12 2 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x494049204902492055205920494055c045405940
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g0 16 ((words 12 2 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x4d4141415541416155615961
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g0 16 ((words 12 2 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x494049405540
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g0 16 ((words 12 2 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0x4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g0 16 ((words 12 2 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 3 g0 := by
  apply of_words triKinds g0 3 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 2 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Three.Proof0

namespace ToroidalSide49Mixed.Three.Proof1
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x51624d825982516241625965516241624d82516245824da24d82556255624da24da24da24da24da25546516241624d055162516255825162458259824d825562556255624d82556245a251a24da245a24da2594551a24da259a2458259824d824d82418255a24da255825982558245a241a24da245a241a255c251a24da259a255a259a251a241a24da245a241a255c251a259a259a251c259a259a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g1 16 ((words 12 2 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x55825582550251424142594649a245824982554241a2458249825982558241a255a24d4549a251a259a255824582498255825582558251055582458249825582558255825102510249a245a249c249a245a259a251a251a259a25582458249a2558255825982512541825982558241a241a249c249a245a259a251a241a259a255a259a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g1 16 ((words 12 2 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x4d414da155614d414d414d414d4159414d414d41556155614961514151414dc14dc14d444dc14dc1594441615561498149615161596151615561556149614181596159614d81554149a149a14da149a149a159a151a149a155454d8149814d814181498159814da1558155a15581
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g1 16 ((words 12 2 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0x55224d225922454259424d4255624562496255624da255024902554255424da249a24da241a249a259a25562456259855562556259624d0645a245a24d024d0249a255a24d02552245a245a24da24da249a259a24dc245a259a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g1 16 ((words 12 2 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x554149405540494049404d404960494049404d40494055404940494059a249c049c04d404d404d40554249605560596049604980496051605581554049404d80498059404d805581
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g1 16 ((words 12 2 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x492051405140454051404d404540552049204d40514051404d204d20554049a049a04da049a049a059a04960456049804960456059605160
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g1 16 ((words 12 2 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x45024d224902514241424d425102510249224d424902550249024902514241a249a24da241a24da259a2
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g1 16 ((words 12 2 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x554249a055a049405540594055615540494055425541554149414dc15941
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g1 16 ((words 12 2 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x55224920552049404540594149c0454049405940
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g1 16 ((words 12 2 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x450241224902416241625962
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g1 16 ((words 12 2 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x4d4141415540
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g1 16 ((words 12 2 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0x5541
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g1 16 ((words 12 2 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 3 g1 := by
  apply of_words triKinds g1 3 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 2 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Three.Proof1

namespace ToroidalSide49Mixed.Three.Proof2
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x510349035503412355234d045143414345435143498351c34583512351234983458345c3498345835983514341434583514351435183514341834183458351834583518351035103418341834d6449834583598351834183598341a341a345a351a345a351a349a341a351a355444183418345c351834583598351834183598349c459835583458345c355835583598349c341835983558359835983
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g2 16 ((words 12 2 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x4503490349034d2349234d235103510345034923490355034d2349034d23458345834d834d8349835983454359434d434d43414359245124514341434d034d034d03512351034d03458345834d8341834183598349c3418359835563456345a355635563596349a3416359635563598349834d8341834183598349c3418359834dc35983
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g2 16 ((words 12 2 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x5162516251624d224d224d22516241624562512251624162456251625162458251824d8245824d825963458241824582458241825182512351624162456251624182516251625962458241824d824582418251c251824d8259825162416245a25162516251a25162516259625562
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g2 16 ((words 12 2 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0x510349034903412349234d23510349834503512349034d234d2351234d23498349834d83458345835983514341434d434543414351835143514341434d0351234d03512351035943418341834d83418341835983518341835983
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g2 16 ((words 12 2 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x5162456251624d614d6145024d224d614d6051614d614d614d604d604d60516241624d604d604d6051614d814d8141814d804d804d80512251624d614d6051614d604d6051605962
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g2 16 ((words 12 2 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x4d4149615561416155614d0241614d414d415141416155614d8151415161498149814d814981498159814d414d414d414d414d4151815141
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g2 16 ((words 12 2 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x450349034903412349234d235103510345034923490355034d2349034d23458345834d83458345835983
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g2 16 ((words 12 2 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x450351624903496049604d01496049604d405161496049604d4049604d40
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g2 16 ((words 12 2 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x4d414d414d41456051604d2051604d414d204d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g2 16 ((words 12 2 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x492051405140492049204d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g2 16 ((words 12 2 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x516245625162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g2 16 ((words 12 2 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0x5162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g2 16 ((words 12 2 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 3 g2 := by
  apply of_words triKinds g2 3 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 2 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Three.Proof2

namespace ToroidalSide49Mixed.Three.Proof3
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0xb248512364921248c8a46552328a19470c8a86d90428919448c8a46496126a09248c8a46452324b092586b30a514328a19550c9a824d4126a09650c92c2496122c1935049a824d4124b09350492c249612ac1926049ac2458324b092584a2c2496124b0955109a824d4126b0965109a82514126a09258492c2452324b0925849b02496124b0945849ac2516124b095584ab06496124c09360492c2516128b092604a2c25161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g3 17 ((words 12 2 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x9246512328a19148c8a46552324919148c8ac24d2122b0945848ac24561269191584a2c2456122b09148c9a48454322e19550c9a424d2122921650ca2c2512322b0915849ac24d6122b09448ca2c2518122b0915849ac24d2422c093604a2c2456128b09558c8ac24d6126b0915849ac24d61669311584a2c2456122b0935849b02458126b0945849ac25161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g3 17 ((words 12 2 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x14488a3045143229114488aa4451222891114889a46452328b1115888b4455232291144888a44452226911348c8b8451c222e1117088a4645232c9194588a246456222c11348c8ac45962269194488a244452222c1154888b045963289114488a2c451622ab134584aac445622cb1145899346d561
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g3 17 ((words 12 2 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0x492122a09450492424921669112484924245412490945048ac245412690934849246456122b0925848ac2d1462490954848b86492126a0935049242454128a0915049a424d212291925849a42496122c091584b2c2456122c1925848b025161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g3 17 ((words 12 2 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x289094605aa0445212890954888a4251212290914848ac2516122b0915849a46452228b0915849a424d21269094484a242452122e1154848a44592228b0b26008ac2456126b091584b2c2d140
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g3 17 ((words 12 2 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x249094484a28245212290b3480924245212290924848a4251212290914849a42492124909558892424921269111504a282554122a0935048a825941
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g3 17 ((words 12 2 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x492122a0945048a4649212a9192484924245612490945048ac245412690934848ac2456122b0915848ac359a4
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g3 17 ((words 12 2 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x14484a302d56122909148caa4645212890915848a42456128b0955848ac2d161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g3 17 ((words 12 2 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x9242512128a0914848a42cd222290914848ac24521
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g3 17 ((words 12 2 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x9242512128a09268493434d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g3 17 ((words 12 2 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x325019280d540
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g3 17 ((words 12 2 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xc920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g3 17 ((words 12 2 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 3 g3 := by
  apply of_words triKinds g3 3 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 2 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Three.Proof3

namespace ToroidalSide49Mixed.Three

theorem ready : ∀g∈groups,EarlyGroup 3 g := by
  intro g hg
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact Proof0.packed
  · exact Proof1.packed
  · exact Proof2.packed
  · exact Proof3.packed

end ToroidalSide49Mixed.Three

namespace ToroidalSide49Mixed.Three
open ToroidalSide49Layers ToroidalSide49Pairs

private def v0 : Shape := [3,1,3,1,3,1,1]
private def v1 : Shape := [3,3,1,1,3,1,1]
private def v2 : Shape := [3,1,3,3,1,1,1]
private def v3 : Shape := [2,3,2,1,1,1,1]
private def v4 : Shape := [2,1,3,1,2,1,1]
private def v5 : Shape := [1,1,3,3,1,3,0]
private def t0 : PairTail := ⟨[1,0,0,11],v0,[(vec6,5),(vec16,5),(vec14,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c0 : CheckedTail := ⟨t0,by decide +kernel⟩
private def t1 : PairTail := ⟨[1,0,1,10],v0,[(vec6,5),(vec16,5),(vec5,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c1 : CheckedTail := ⟨t1,by decide +kernel⟩
private def t2 : PairTail := ⟨[0,0,2,9],v0,[(vec16,5),(vec24,3),(vec3,2),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c2 : CheckedTail := ⟨t2,by decide +kernel⟩
private def t3 : PairTail := ⟨[1,0,3,8],v0,[(vec16,5),(vec24,3),(vec12,1),(vec3,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c3 : CheckedTail := ⟨t3,by decide +kernel⟩
private def t4 : PairTail := ⟨[0,0,4,7],v0,[(vec6,5),(vec22,3),(vec16,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c4 : CheckedTail := ⟨t4,by decide +kernel⟩
private def t5 : PairTail := ⟨[1,0,5,6],v0,[(vec17,3),(vec7,5),(vec10,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c5 : CheckedTail := ⟨t5,by decide +kernel⟩
private def t6 : PairTail := ⟨[1,0,6,5],v1,[(vec18,3),(vec11,5),(vec3,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c6 : CheckedTail := ⟨t6,by decide +kernel⟩
private def t7 : PairTail := ⟨[0,0,7,4],v0,[(vec7,5),(vec10,3),(vec15,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c7 : CheckedTail := ⟨t7,by decide +kernel⟩
private def t8 : PairTail := ⟨[1,0,8,3],v0,[(vec7,5),(vec17,3),(vec15,2),(vec25,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c8 : CheckedTail := ⟨t8,by decide +kernel⟩
private def t9 : PairTail := ⟨[0,0,9,2],v0,[(vec7,5),(vec17,2),(vec15,3),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c9 : CheckedTail := ⟨t9,by decide +kernel⟩
private def t10 : PairTail := ⟨[0,0,10,1],v0,[(vec7,5),(vec17,1),(vec15,4),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c10 : CheckedTail := ⟨t10,by decide +kernel⟩
private def t11 : PairTail := ⟨[1,0,11,0],v0,[(vec15,5),(vec25,1),(vec7,5),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c11 : CheckedTail := ⟨t11,by decide +kernel⟩
private def t12 : PairTail := ⟨[0,1,0,10],v0,[(vec6,5),(vec11,3),(vec16,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c12 : CheckedTail := ⟨t12,by decide +kernel⟩
private def t13 : PairTail := ⟨[0,1,1,9],v0,[(vec6,5),(vec11,2),(vec19,1),(vec17,2),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c13 : CheckedTail := ⟨t13,by decide +kernel⟩
private def t14 : PairTail := ⟨[0,1,2,8],v2,[(vec16,5),(vec23,3),(vec3,2),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c14 : CheckedTail := ⟨t14,by decide +kernel⟩
private def t15 : PairTail := ⟨[1,1,3,7],v0,[(vec6,5),(vec22,3),(vec16,2),(vec19,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c15 : CheckedTail := ⟨t15,by decide +kernel⟩
private def t16 : PairTail := ⟨[0,1,4,6],v0,[(vec6,5),(vec22,3),(vec16,1),(vec12,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c16 : CheckedTail := ⟨t16,by decide +kernel⟩
private def t17 : PairTail := ⟨[0,1,5,5],v0,[(vec15,5),(vec11,3),(vec24,2),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c17 : CheckedTail := ⟨t17,by decide +kernel⟩
private def t18 : PairTail := ⟨[0,1,6,4],v0,[(vec7,5),(vec17,3),(vec15,1),(vec21,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c18 : CheckedTail := ⟨t18,by decide +kernel⟩
private def t19 : PairTail := ⟨[1,1,7,3],v0,[(vec10,3),(vec7,5),(vec15,2),(vec26,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c19 : CheckedTail := ⟨t19,by decide +kernel⟩
private def t20 : PairTail := ⟨[1,1,8,2],v0,[(vec18,5),(vec3,3),(vec1,1),(vec11,2),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c20 : CheckedTail := ⟨t20,by decide +kernel⟩
private def t21 : PairTail := ⟨[0,1,9,1],v0,[(vec7,5),(vec3,2),(vec17,1),(vec25,1),(vec19,1),(vec15,1)]⟩
set_option maxHeartbeats 0 in
private def c21 : CheckedTail := ⟨t21,by decide +kernel⟩
private def t22 : PairTail := ⟨[0,1,10,0],v0,[(vec7,5),(vec3,3),(vec15,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c22 : CheckedTail := ⟨t22,by decide +kernel⟩
private def t23 : PairTail := ⟨[0,2,0,9],v0,[(vec16,5),(vec10,3),(vec8,2),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c23 : CheckedTail := ⟨t23,by decide +kernel⟩
private def t24 : PairTail := ⟨[0,2,1,8],v0,[(vec6,5),(vec26,2),(vec16,3),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c24 : CheckedTail := ⟨t24,by decide +kernel⟩
private def t25 : PairTail := ⟨[0,2,2,7],v0,[(vec16,5),(vec3,2),(vec8,1),(vec10,1),(vec13,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c25 : CheckedTail := ⟨t25,by decide +kernel⟩
private def t26 : PairTail := ⟨[0,2,3,6],v0,[(vec16,5),(vec3,3),(vec13,2),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c26 : CheckedTail := ⟨t26,by decide +kernel⟩
private def t27 : PairTail := ⟨[0,2,4,5],v0,[(vec16,5),(vec3,3),(vec25,1),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c27 : CheckedTail := ⟨t27,by decide +kernel⟩
private def t28 : PairTail := ⟨[0,2,5,4],v0,[(vec15,5),(vec24,3),(vec4,2),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c28 : CheckedTail := ⟨t28,by decide +kernel⟩
private def t29 : PairTail := ⟨[0,2,6,3],v0,[(vec7,5),(vec17,3),(vec15,1),(vec21,2)]⟩
set_option maxHeartbeats 0 in
private def c29 : CheckedTail := ⟨t29,by decide +kernel⟩
private def t30 : PairTail := ⟨[0,2,7,2],v0,[(vec15,5),(vec22,2),(vec24,1),(vec8,2),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c30 : CheckedTail := ⟨t30,by decide +kernel⟩
private def t31 : PairTail := ⟨[0,2,8,1],v0,[(vec18,5),(vec22,3),(vec1,2),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c31 : CheckedTail := ⟨t31,by decide +kernel⟩
private def t32 : PairTail := ⟨[1,2,9,0],v0,[(vec18,5),(vec22,3),(vec1,2),(vec0,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c32 : CheckedTail := ⟨t32,by decide +kernel⟩
private def t33 : PairTail := ⟨[1,3,0,8],v0,[(vec6,5),(vec11,3),(vec26,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c33 : CheckedTail := ⟨t33,by decide +kernel⟩
private def t34 : PairTail := ⟨[1,3,1,7],v0,[(vec6,5),(vec4,3),(vec16,2),(vec25,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c34 : CheckedTail := ⟨t34,by decide +kernel⟩
private def t35 : PairTail := ⟨[0,3,2,6],v0,[(vec16,5),(vec13,3),(vec6,1),(vec3,2)]⟩
set_option maxHeartbeats 0 in
private def c35 : CheckedTail := ⟨t35,by decide +kernel⟩
private def t36 : PairTail := ⟨[1,3,3,5],v0,[(vec6,5),(vec19,3),(vec22,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c36 : CheckedTail := ⟨t36,by decide +kernel⟩
private def t37 : PairTail := ⟨[0,3,4,4],v5,[(vec10,4),(vec22,3),(vec8,3),(vec15,1)]⟩
set_option maxHeartbeats 0 in
private def c37 : CheckedTail := ⟨t37,by decide +kernel⟩
private def t38 : PairTail := ⟨[0,5,4,4],v4,[(vec13,1),(vec7,4),(vec21,4),(vec17,4)]⟩
set_option maxHeartbeats 0 in
private def c38 : CheckedTail := ⟨t38,by decide +kernel⟩
private def t39 : PairTail := ⟨[0,3,4,5],v3,[(vec6,5),(vec22,4),(vec19,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c39 : CheckedTail := ⟨t39,by decide +kernel⟩
private def t40 : PairTail := ⟨[1,3,5,3],v0,[(vec26,3),(vec7,5),(vec10,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c40 : CheckedTail := ⟨t40,by decide +kernel⟩
private def t41 : PairTail := ⟨[0,3,6,2],v0,[(vec15,5),(vec8,3),(vec11,2),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c41 : CheckedTail := ⟨t41,by decide +kernel⟩
private def t42 : PairTail := ⟨[1,3,7,1],v0,[(vec26,3),(vec7,5),(vec14,1),(vec10,1),(vec15,1),(vec3,1)]⟩
set_option maxHeartbeats 0 in
private def c42 : CheckedTail := ⟨t42,by decide +kernel⟩
private def t43 : PairTail := ⟨[1,3,8,0],v0,[(vec7,5),(vec19,3),(vec3,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c43 : CheckedTail := ⟨t43,by decide +kernel⟩
private def t44 : PairTail := ⟨[0,4,0,7],v0,[(vec6,5),(vec4,3),(vec16,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c44 : CheckedTail := ⟨t44,by decide +kernel⟩
private def t45 : PairTail := ⟨[0,4,1,6],v0,[(vec16,5),(vec13,3),(vec6,1),(vec3,1),(vec21,1)]⟩
set_option maxHeartbeats 0 in
private def c45 : CheckedTail := ⟨t45,by decide +kernel⟩
private def t46 : PairTail := ⟨[0,4,2,5],v0,[(vec6,5),(vec19,3),(vec22,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c46 : CheckedTail := ⟨t46,by decide +kernel⟩
private def t47 : PairTail := ⟨[0,4,3,5],v5,[(vec17,5),(vec1,4),(vec25,3)]⟩
set_option maxHeartbeats 0 in
private def c47 : CheckedTail := ⟨t47,by decide +kernel⟩
private def t48 : PairTail := ⟨[0,4,3,5],v3,[(vec6,5),(vec4,4),(vec25,3)]⟩
set_option maxHeartbeats 0 in
private def c48 : CheckedTail := ⟨t48,by decide +kernel⟩
private def t49 : PairTail := ⟨[0,4,4,3],v5,[(vec1,4),(vec18,3),(vec17,2),(vec25,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c49 : CheckedTail := ⟨t49,by decide +kernel⟩
private def t50 : PairTail := ⟨[0,5,4,3],v3,[(vec4,5),(vec15,3),(vec6,2),(vec25,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c50 : CheckedTail := ⟨t50,by decide +kernel⟩
private def t51 : PairTail := ⟨[0,4,5,2],v0,[(vec7,5),(vec21,3),(vec17,2),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c51 : CheckedTail := ⟨t51,by decide +kernel⟩
private def t52 : PairTail := ⟨[0,4,6,1],v0,[(vec7,5),(vec21,3),(vec15,1),(vec17,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c52 : CheckedTail := ⟨t52,by decide +kernel⟩
private def t53 : PairTail := ⟨[0,4,7,0],v1,[(vec7,5),(vec21,3),(vec12,2),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c53 : CheckedTail := ⟨t53,by decide +kernel⟩
private def t54 : PairTail := ⟨[0,5,0,6],v0,[(vec6,5),(vec19,3),(vec16,1),(vec4,2)]⟩
set_option maxHeartbeats 0 in
private def c54 : CheckedTail := ⟨t54,by decide +kernel⟩
private def t55 : PairTail := ⟨[0,5,1,5],v0,[(vec16,5),(vec8,3),(vec25,1),(vec21,2)]⟩
set_option maxHeartbeats 0 in
private def c55 : CheckedTail := ⟨t55,by decide +kernel⟩
private def t56 : PairTail := ⟨[0,5,2,4],v0,[(vec1,5),(vec24,3),(vec18,2),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c56 : CheckedTail := ⟨t56,by decide +kernel⟩
private def t57 : PairTail := ⟨[1,5,3,3],v0,[(vec1,5),(vec17,3),(vec18,2),(vec9,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c57 : CheckedTail := ⟨t57,by decide +kernel⟩
private def t58 : PairTail := ⟨[0,5,4,2],v0,[(vec1,5),(vec24,2),(vec18,3),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c58 : CheckedTail := ⟨t58,by decide +kernel⟩
private def t59 : PairTail := ⟨[1,5,5,1],v0,[(vec1,5),(vec23,1),(vec14,1),(vec18,5)]⟩
set_option maxHeartbeats 0 in
private def c59 : CheckedTail := ⟨t59,by decide +kernel⟩
private def t60 : PairTail := ⟨[1,5,6,0],v0,[(vec1,5),(vec18,5),(vec25,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c60 : CheckedTail := ⟨t60,by decide +kernel⟩
private def t61 : PairTail := ⟨[1,6,0,5],v0,[(vec6,5),(vec26,3),(vec4,3),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c61 : CheckedTail := ⟨t61,by decide +kernel⟩
private def t62 : PairTail := ⟨[0,6,1,4],v0,[(vec1,5),(vec24,3),(vec18,1),(vec19,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c62 : CheckedTail := ⟨t62,by decide +kernel⟩
private def t63 : PairTail := ⟨[0,6,2,3],v0,[(vec1,5),(vec17,3),(vec18,2),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c63 : CheckedTail := ⟨t63,by decide +kernel⟩
private def t64 : PairTail := ⟨[1,6,3,2],v0,[(vec8,3),(vec19,3),(vec6,2),(vec22,3),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c64 : CheckedTail := ⟨t64,by decide +kernel⟩
private def t65 : PairTail := ⟨[0,6,4,1],v0,[(vec1,5),(vec12,1),(vec8,1),(vec17,1),(vec18,3)]⟩
set_option maxHeartbeats 0 in
private def c65 : CheckedTail := ⟨t65,by decide +kernel⟩
private def t66 : PairTail := ⟨[1,6,5,0],v0,[(vec4,3),(vec13,3),(vec15,5),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c66 : CheckedTail := ⟨t66,by decide +kernel⟩
private def t67 : PairTail := ⟨[0,7,0,4],v0,[(vec1,5),(vec17,3),(vec13,2),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c67 : CheckedTail := ⟨t67,by decide +kernel⟩
private def t68 : PairTail := ⟨[0,7,1,3],v0,[(vec1,5),(vec17,3),(vec18,1),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c68 : CheckedTail := ⟨t68,by decide +kernel⟩
private def t69 : PairTail := ⟨[0,7,2,2],v0,[(vec1,5),(vec24,2),(vec26,1),(vec12,1),(vec19,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c69 : CheckedTail := ⟨t69,by decide +kernel⟩
private def t70 : PairTail := ⟨[0,7,3,1],v0,[(vec1,5),(vec26,2),(vec24,1),(vec18,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c70 : CheckedTail := ⟨t70,by decide +kernel⟩
private def t71 : PairTail := ⟨[0,7,4,0],v0,[(vec1,5),(vec26,2),(vec18,3),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c71 : CheckedTail := ⟨t71,by decide +kernel⟩
private def t72 : PairTail := ⟨[1,8,0,3],v0,[(vec19,3),(vec1,5),(vec24,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c72 : CheckedTail := ⟨t72,by decide +kernel⟩
private def t73 : PairTail := ⟨[0,8,1,2],v0,[(vec1,5),(vec13,3),(vec18,1),(vec17,2)]⟩
set_option maxHeartbeats 0 in
private def c73 : CheckedTail := ⟨t73,by decide +kernel⟩
private def t74 : PairTail := ⟨[0,8,2,1],v0,[(vec1,5),(vec19,3),(vec18,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c74 : CheckedTail := ⟨t74,by decide +kernel⟩
private def t75 : PairTail := ⟨[1,8,3,0],v0,[(vec3,3),(vec26,3),(vec13,3),(vec1,2),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c75 : CheckedTail := ⟨t75,by decide +kernel⟩
private def t76 : PairTail := ⟨[1,9,0,2],v0,[(vec21,3),(vec4,3),(vec13,3),(vec16,2),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c76 : CheckedTail := ⟨t76,by decide +kernel⟩
private def t77 : PairTail := ⟨[0,9,1,1],v0,[(vec1,5),(vec13,3),(vec18,1),(vec26,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c77 : CheckedTail := ⟨t77,by decide +kernel⟩
private def t78 : PairTail := ⟨[0,9,2,0],v0,[(vec1,5),(vec8,3),(vec18,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c78 : CheckedTail := ⟨t78,by decide +kernel⟩
private def t79 : PairTail := ⟨[0,10,0,1],v0,[(vec1,5),(vec13,3),(vec26,2),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c79 : CheckedTail := ⟨t79,by decide +kernel⟩
private def t80 : PairTail := ⟨[0,10,1,0],v0,[(vec1,5),(vec26,3),(vec18,1),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c80 : CheckedTail := ⟨t80,by decide +kernel⟩
private def t81 : PairTail := ⟨[1,11,0,0],v0,[(vec13,3),(vec1,5),(vec26,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c81 : CheckedTail := ⟨t81,by decide +kernel⟩
private def t82 : PairTail := ⟨[3,0,0,10],v0,[(vec6,5),(vec16,5),(vec5,1),(vec27,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c82 : CheckedTail := ⟨t82,by decide +kernel⟩
private def t83 : PairTail := ⟨[2,0,2,8],v0,[(vec16,5),(vec3,2),(vec27,1),(vec6,3),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c83 : CheckedTail := ⟨t83,by decide +kernel⟩
private def t84 : PairTail := ⟨[2,0,5,5],v0,[(vec10,1),(vec17,3),(vec10,1),(vec7,5),(vec27,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c84 : CheckedTail := ⟨t84,by decide +kernel⟩
private def t85 : PairTail := ⟨[1,0,6,4],v0,[(vec7,5),(vec17,3),(vec15,1),(vec10,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c85 : CheckedTail := ⟨t85,by decide +kernel⟩
private def t86 : PairTail := ⟨[1,0,9,1],v0,[(vec15,4),(vec14,1),(vec7,5),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c86 : CheckedTail := ⟨t86,by decide +kernel⟩
private def t87 : PairTail := ⟨[1,1,0,9],v0,[(vec16,5),(vec10,3),(vec6,1),(vec8,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c87 : CheckedTail := ⟨t87,by decide +kernel⟩
private def t88 : PairTail := ⟨[2,1,1,8],v1,[(vec6,5),(vec23,1),(vec16,1),(vec16,1),(vec19,1),(vec12,1),(vec14,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c88 : CheckedTail := ⟨t88,by decide +kernel⟩
private def t89 : PairTail := ⟨[1,1,4,5],v0,[(vec16,5),(vec3,3),(vec25,1),(vec13,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c89 : CheckedTail := ⟨t89,by decide +kernel⟩
private def t90 : PairTail := ⟨[1,1,5,4],v0,[(vec15,5),(vec11,3),(vec8,1),(vec24,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c90 : CheckedTail := ⟨t90,by decide +kernel⟩
private def t91 : PairTail := ⟨[2,1,8,1],v0,[(vec18,5),(vec3,3),(vec1,1),(vec11,1),(vec27,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c91 : CheckedTail := ⟨t91,by decide +kernel⟩
private def t92 : PairTail := ⟨[1,2,2,6],v1,[(vec6,5),(vec4,2),(vec25,2),(vec16,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c92 : CheckedTail := ⟨t92,by decide +kernel⟩
private def t93 : PairTail := ⟨[1,2,4,4],v0,[(vec15,4),(vec24,3),(vec16,1),(vec4,2),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c93 : CheckedTail := ⟨t93,by decide +kernel⟩
private def t94 : PairTail := ⟨[1,3,6,2],v2,[(vec3,5),(vec19,3),(vec16,2),(vec9,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c94 : CheckedTail := ⟨t94,by decide +kernel⟩
private def t95 : PairTail := ⟨[1,4,0,6],v0,[(vec16,5),(vec8,3),(vec6,1),(vec21,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c95 : CheckedTail := ⟨t95,by decide +kernel⟩
private def t96 : PairTail := ⟨[1,4,1,5],v0,[(vec6,5),(vec19,3),(vec4,1),(vec22,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c96 : CheckedTail := ⟨t96,by decide +kernel⟩
private def t97 : PairTail := ⟨[1,4,2,4],v0,[(vec16,4),(vec21,3),(vec18,1),(vec12,1),(vec8,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c97 : CheckedTail := ⟨t97,by decide +kernel⟩
private def t98 : PairTail := ⟨[1,4,4,2],v1,[(vec13,4),(vec22,3),(vec6,1),(vec17,1),(vec3,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c98 : CheckedTail := ⟨t98,by decide +kernel⟩
private def t99 : PairTail := ⟨[2,5,1,4],v0,[(vec1,5),(vec17,3),(vec18,1),(vec24,1),(vec14,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c99 : CheckedTail := ⟨t99,by decide +kernel⟩
private def t100 : PairTail := ⟨[3,5,5,0],v0,[(vec18,5),(vec1,5),(vec27,1),(vec5,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c100 : CheckedTail := ⟨t100,by decide +kernel⟩
private def t101 : PairTail := ⟨[2,6,1,3],v0,[(vec1,5),(vec17,3),(vec18,1),(vec13,1),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c101 : CheckedTail := ⟨t101,by decide +kernel⟩
private def t102 : PairTail := ⟨[1,7,1,2],v0,[(vec1,5),(vec19,2),(vec24,2),(vec5,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c102 : CheckedTail := ⟨t102,by decide +kernel⟩
private def t103 : PairTail := ⟨[1,7,2,1],v1,[(vec13,5),(vec3,2),(vec1,2),(vec16,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c103 : CheckedTail := ⟨t103,by decide +kernel⟩
private def t104 : PairTail := ⟨[2,8,1,1],v0,[(vec1,5),(vec13,3),(vec18,1),(vec20,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c104 : CheckedTail := ⟨t104,by decide +kernel⟩
private def t105 : PairTail := ⟨[1,9,1,0],v0,[(vec13,3),(vec4,1),(vec21,2),(vec4,1),(vec26,1),(vec1,1),(vec18,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c105 : CheckedTail := ⟨t105,by decide +kernel⟩
private def t106 : PairTail := ⟨[2,0,3,7],v0,[(vec16,5),(vec3,3),(vec6,2),(vec14,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c106 : CheckedTail := ⟨t106,by decide +kernel⟩
private def t107 : PairTail := ⟨[2,0,7,3],v0,[(vec7,5),(vec17,3),(vec15,2),(vec0,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c107 : CheckedTail := ⟨t107,by decide +kernel⟩
private def t108 : PairTail := ⟨[2,0,10,0],v0,[(vec15,5),(vec7,5),(vec27,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c108 : CheckedTail := ⟨t108,by decide +kernel⟩
private def t109 : PairTail := ⟨[2,1,0,8],v0,[(vec6,5),(vec11,3),(vec20,1),(vec5,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c109 : CheckedTail := ⟨t109,by decide +kernel⟩
private def t110 : PairTail := ⟨[2,1,2,6],v0,[(vec16,5),(vec3,2),(vec8,1),(vec9,2),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c110 : CheckedTail := ⟨t110,by decide +kernel⟩
private def t111 : PairTail := ⟨[3,1,3,5],v0,[(vec6,5),(vec22,3),(vec19,1),(vec20,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c111 : CheckedTail := ⟨t111,by decide +kernel⟩
private def t112 : PairTail := ⟨[2,1,4,4],v0,[(vec16,4),(vec3,3),(vec18,1),(vec13,1),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c112 : CheckedTail := ⟨t112,by decide +kernel⟩
private def t113 : PairTail := ⟨[3,1,5,3],v0,[(vec7,5),(vec10,3),(vec26,1),(vec20,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c113 : CheckedTail := ⟨t113,by decide +kernel⟩
private def t114 : PairTail := ⟨[3,1,6,2],v0,[(vec7,5),(vec12,1),(vec10,2),(vec20,3),(vec21,1)]⟩
set_option maxHeartbeats 0 in
private def c114 : CheckedTail := ⟨t114,by decide +kernel⟩
private def t115 : PairTail := ⟨[2,3,0,7],v1,[(vec11,5),(vec8,3),(vec6,2),(vec0,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c115 : CheckedTail := ⟨t115,by decide +kernel⟩
private def t116 : PairTail := ⟨[2,3,1,6],v0,[(vec16,5),(vec21,3),(vec6,1),(vec9,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c116 : CheckedTail := ⟨t116,by decide +kernel⟩
private def t117 : PairTail := ⟨[2,2,3,5],v0,[(vec6,5),(vec22,3),(vec19,2),(vec5,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c117 : CheckedTail := ⟨t117,by decide +kernel⟩
private def t118 : PairTail := ⟨[2,2,4,3],v0,[(vec15,4),(vec24,3),(vec4,2),(vec14,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c118 : CheckedTail := ⟨t118,by decide +kernel⟩
private def t119 : PairTail := ⟨[2,3,5,2],v1,[(vec7,5),(vec19,3),(vec10,2),(vec5,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c119 : CheckedTail := ⟨t119,by decide +kernel⟩
private def t120 : PairTail := ⟨[2,3,6,1],v0,[(vec15,5),(vec13,3),(vec7,1),(vec2,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c120 : CheckedTail := ⟨t120,by decide +kernel⟩
private def t121 : PairTail := ⟨[2,2,8,0],v0,[(vec22,3),(vec15,5),(vec13,2),(vec5,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c121 : CheckedTail := ⟨t121,by decide +kernel⟩
private def t122 : PairTail := ⟨[3,3,1,5],v0,[(vec6,5),(vec4,3),(vec20,3),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c122 : CheckedTail := ⟨t122,by decide +kernel⟩
private def t123 : PairTail := ⟨[2,3,2,4],v0,[(vec16,4),(vec13,3),(vec3,2),(vec27,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c123 : CheckedTail := ⟨t123,by decide +kernel⟩
private def t124 : PairTail := ⟨[2,3,3,3],v0,[(vec19,3),(vec22,3),(vec5,1),(vec0,1),(vec6,3)]⟩
set_option maxHeartbeats 0 in
private def c124 : CheckedTail := ⟨t124,by decide +kernel⟩
private def t125 : PairTail := ⟨[2,3,4,2],v0,[(vec7,4),(vec26,3),(vec10,2),(vec5,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c125 : CheckedTail := ⟨t125,by decide +kernel⟩
private def t126 : PairTail := ⟨[2,5,0,5],v0,[(vec14,1),(vec17,3),(vec24,2),(vec1,5),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c126 : CheckedTail := ⟨t126,by decide +kernel⟩
private def t127 : PairTail := ⟨[3,4,2,3],v0,[(vec1,4),(vec17,3),(vec18,2),(vec27,1),(vec9,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c127 : CheckedTail := ⟨t127,by decide +kernel⟩
private def t128 : PairTail := ⟨[2,5,3,2],v1,[(vec13,5),(vec3,3),(vec16,2),(vec27,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c128 : CheckedTail := ⟨t128,by decide +kernel⟩
private def t129 : PairTail := ⟨[2,4,4,1],v0,[(vec18,4),(vec4,3),(vec6,1),(vec1,1),(vec0,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c129 : CheckedTail := ⟨t129,by decide +kernel⟩
private def t130 : PairTail := ⟨[2,5,2,3],v0,[(vec1,5),(vec24,3),(vec18,2),(vec14,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c130 : CheckedTail := ⟨t130,by decide +kernel⟩
private def t131 : PairTail := ⟨[2,6,2,1],v1,[(vec13,5),(vec22,2),(vec21,1),(vec0,2),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c131 : CheckedTail := ⟨t131,by decide +kernel⟩
private def t132 : PairTail := ⟨[2,7,3,0],v1,[(vec13,5),(vec22,3),(vec1,2),(vec20,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c132 : CheckedTail := ⟨t132,by decide +kernel⟩
private def t133 : PairTail := ⟨[2,7,0,3],v0,[(vec1,5),(vec17,3),(vec13,2),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c133 : CheckedTail := ⟨t133,by decide +kernel⟩
private def t134 : PairTail := ⟨[3,9,0,0],v0,[(vec9,3),(vec21,3),(vec19,3),(vec1,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c134 : CheckedTail := ⟨t134,by decide +kernel⟩
private def t135 : PairTail := ⟨[3,0,1,7],v0,[(vec6,5),(vec2,3),(vec17,2),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c135 : CheckedTail := ⟨t135,by decide +kernel⟩
private def t136 : PairTail := ⟨[4,0,2,6],v0,[(vec6,5),(vec20,3),(vec22,2),(vec11,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c136 : CheckedTail := ⟨t136,by decide +kernel⟩
private def t137 : PairTail := ⟨[3,0,4,4],v0,[(vec6,4),(vec22,3),(vec20,3),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c137 : CheckedTail := ⟨t137,by decide +kernel⟩
private def t138 : PairTail := ⟨[5,0,5,3],v0,[(vec18,5),(vec11,3),(vec5,1),(vec0,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c138 : CheckedTail := ⟨t138,by decide +kernel⟩
private def t139 : PairTail := ⟨[4,0,7,1],v0,[(vec18,5),(vec0,3),(vec22,2),(vec5,1),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c139 : CheckedTail := ⟨t139,by decide +kernel⟩
private def t140 : PairTail := ⟨[4,0,8,0],v0,[(vec2,3),(vec25,1),(vec18,5),(vec3,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c140 : CheckedTail := ⟨t140,by decide +kernel⟩
private def t141 : PairTail := ⟨[3,1,0,7],v0,[(vec6,5),(vec2,3),(vec17,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c141 : CheckedTail := ⟨t141,by decide +kernel⟩
private def t142 : PairTail := ⟨[3,1,1,6],v0,[(vec6,5),(vec2,3),(vec26,1),(vec12,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c142 : CheckedTail := ⟨t142,by decide +kernel⟩
private def t143 : PairTail := ⟨[3,1,7,0],v0,[(vec1,1),(vec15,4),(vec9,3),(vec12,1),(vec22,2)]⟩
set_option maxHeartbeats 0 in
private def c143 : CheckedTail := ⟨t143,by decide +kernel⟩
private def t144 : PairTail := ⟨[4,2,0,6],v0,[(vec16,5),(vec9,3),(vec21,2),(vec5,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c144 : CheckedTail := ⟨t144,by decide +kernel⟩
private def t145 : PairTail := ⟨[3,2,2,4],v0,[(vec6,4),(vec2,3),(vec18,1),(vec26,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c145 : CheckedTail := ⟨t145,by decide +kernel⟩
private def t146 : PairTail := ⟨[4,2,3,3],v0,[(vec3,3),(vec11,3),(vec9,3),(vec26,2),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c146 : CheckedTail := ⟨t146,by decide +kernel⟩
private def t147 : PairTail := ⟨[3,2,4,2],v0,[(vec7,4),(vec0,3),(vec16,1),(vec19,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c147 : CheckedTail := ⟨t147,by decide +kernel⟩
private def t148 : PairTail := ⟨[3,2,5,1],v0,[(vec15,5),(vec9,3),(vec4,2),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c148 : CheckedTail := ⟨t148,by decide +kernel⟩
private def t149 : PairTail := ⟨[4,2,6,0],v0,[(vec7,5),(vec20,3),(vec21,2),(vec0,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c149 : CheckedTail := ⟨t149,by decide +kernel⟩
private def t150 : PairTail := ⟨[5,3,0,5],v0,[(vec9,3),(vec16,5),(vec21,3),(vec14,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c150 : CheckedTail := ⟨t150,by decide +kernel⟩
private def t151 : PairTail := ⟨[4,3,3,2],v0,[(vec19,3),(vec3,3),(vec2,3),(vec6,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c151 : CheckedTail := ⟨t151,by decide +kernel⟩
private def t152 : PairTail := ⟨[3,3,4,1],v0,[(vec7,4),(vec21,3),(vec16,1),(vec20,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c152 : CheckedTail := ⟨t152,by decide +kernel⟩
private def t153 : PairTail := ⟨[3,5,0,4],v0,[(vec4,3),(vec24,3),(vec1,2),(vec20,3),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c153 : CheckedTail := ⟨t153,by decide +kernel⟩
private def t154 : PairTail := ⟨[3,4,3,1],v1,[(vec13,4),(vec3,3),(vec11,1),(vec2,2),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c154 : CheckedTail := ⟨t154,by decide +kernel⟩
private def t155 : PairTail := ⟨[4,5,1,2],v0,[(vec1,5),(vec9,3),(vec17,2),(vec25,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c155 : CheckedTail := ⟨t155,by decide +kernel⟩
private def t156 : PairTail := ⟨[3,5,2,1],v0,[(vec1,5),(vec18,2),(vec5,1),(vec14,1),(vec24,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c156 : CheckedTail := ⟨t156,by decide +kernel⟩
private def t157 : PairTail := ⟨[3,6,0,2],v0,[(vec1,5),(vec9,3),(vec17,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c157 : CheckedTail := ⟨t157,by decide +kernel⟩
private def t158 : PairTail := ⟨[3,6,1,1],v0,[(vec1,5),(vec9,3),(vec17,1),(vec25,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c158 : CheckedTail := ⟨t158,by decide +kernel⟩
private def t159 : PairTail := ⟨[3,6,2,0],v0,[(vec1,5),(vec18,2),(vec13,1),(vec5,1),(vec27,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c159 : CheckedTail := ⟨t159,by decide +kernel⟩
private def t160 : PairTail := ⟨[3,7,0,1],v0,[(vec1,5),(vec20,3),(vec8,2),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c160 : CheckedTail := ⟨t160,by decide +kernel⟩
private def t161 : PairTail := ⟨[4,7,1,0],v0,[(vec1,5),(vec9,3),(vec26,2),(vec20,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c161 : CheckedTail := ⟨t161,by decide +kernel⟩
private def t162 : PairTail := ⟨[5,8,0,0],v0,[(vec19,3),(vec4,3),(vec9,3),(vec1,2),(vec0,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c162 : CheckedTail := ⟨t162,by decide +kernel⟩
private def t163 : PairTail := ⟨[5,0,0,8],v0,[(vec6,5),(vec11,3),(vec20,3),(vec5,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c163 : CheckedTail := ⟨t163,by decide +kernel⟩
private def t164 : PairTail := ⟨[4,0,3,4],v0,[(vec6,4),(vec22,3),(vec20,3),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c164 : CheckedTail := ⟨t164,by decide +kernel⟩
private def t165 : PairTail := ⟨[4,2,1,5],v0,[(vec16,5),(vec0,3),(vec8,2),(vec9,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c165 : CheckedTail := ⟨t165,by decide +kernel⟩
private def t166 : PairTail := ⟨[4,1,2,4],v0,[(vec16,4),(vec9,3),(vec3,2),(vec21,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c166 : CheckedTail := ⟨t166,by decide +kernel⟩
private def t167 : PairTail := ⟨[4,1,4,2],v0,[(vec15,4),(vec2,3),(vec24,2),(vec13,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c167 : CheckedTail := ⟨t167,by decide +kernel⟩
private def t168 : PairTail := ⟨[4,1,5,1],v0,[(vec7,5),(vec20,3),(vec10,1),(vec21,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c168 : CheckedTail := ⟨t168,by decide +kernel⟩
private def t169 : PairTail := ⟨[6,2,0,5],v0,[(vec6,5),(vec26,2),(vec2,3),(vec20,1),(vec5,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c169 : CheckedTail := ⟨t169,by decide +kernel⟩
private def t170 : PairTail := ⟨[4,2,4,1],v0,[(vec7,4),(vec0,3),(vec19,2),(vec17,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c170 : CheckedTail := ⟨t170,by decide +kernel⟩
private def t171 : PairTail := ⟨[5,3,1,3],v0,[(vec26,3),(vec11,3),(vec0,3),(vec7,1),(vec9,2)]⟩
set_option maxHeartbeats 0 in
private def c171 : CheckedTail := ⟨t171,by decide +kernel⟩
private def t172 : PairTail := ⟨[4,3,5,0],v0,[(vec15,5),(vec4,3),(vec9,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c172 : CheckedTail := ⟨t172,by decide +kernel⟩
private def t173 : PairTail := ⟨[4,5,0,3],v0,[(vec1,5),(vec17,3),(vec9,3),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c173 : CheckedTail := ⟨t173,by decide +kernel⟩
private def t174 : PairTail := ⟨[4,4,2,1],v0,[(vec1,4),(vec20,3),(vec7,1),(vec24,1),(vec12,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c174 : CheckedTail := ⟨t174,by decide +kernel⟩
private def t175 : PairTail := ⟨[5,5,3,0],v1,[(vec2,3),(vec3,3),(vec13,5),(vec27,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c175 : CheckedTail := ⟨t175,by decide +kernel⟩
private def t176 : PairTail := ⟨[4,5,2,0],v0,[(vec1,5),(vec18,2),(vec5,1),(vec20,1),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c176 : CheckedTail := ⟨t176,by decide +kernel⟩
private def t177 : PairTail := ⟨[4,6,0,1],v0,[(vec1,5),(vec20,3),(vec9,1),(vec13,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c177 : CheckedTail := ⟨t177,by decide +kernel⟩
private def t178 : PairTail := ⟨[7,0,1,5],v0,[(vec16,5),(vec0,3),(vec9,3),(vec12,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c178 : CheckedTail := ⟨t178,by decide +kernel⟩
private def t179 : PairTail := ⟨[6,0,2,4],v0,[(vec11,3),(vec17,1),(vec9,3),(vec3,2),(vec20,1),(vec0,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c179 : CheckedTail := ⟨t179,by decide +kernel⟩
private def t180 : PairTail := ⟨[7,0,6,0],v0,[(vec15,5),(vec9,3),(vec2,3),(vec25,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c180 : CheckedTail := ⟨t180,by decide +kernel⟩
private def t181 : PairTail := ⟨[5,1,1,4],v0,[(vec6,4),(vec2,3),(vec15,1),(vec19,1),(vec27,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c181 : CheckedTail := ⟨t181,by decide +kernel⟩
private def t182 : PairTail := ⟨[5,1,2,3],v0,[(vec11,3),(vec0,3),(vec18,2),(vec26,1),(vec9,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c182 : CheckedTail := ⟨t182,by decide +kernel⟩
private def t183 : PairTail := ⟨[6,1,3,2],v0,[(vec22,3),(vec0,3),(vec9,3),(vec16,2),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c183 : CheckedTail := ⟨t183,by decide +kernel⟩
private def t184 : PairTail := ⟨[5,1,4,1],v0,[(vec7,4),(vec0,3),(vec16,1),(vec26,1),(vec20,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c184 : CheckedTail := ⟨t184,by decide +kernel⟩
private def t185 : PairTail := ⟨[8,1,5,0],v0,[(vec27,1),(vec26,1),(vec7,5),(vec5,1),(vec0,3),(vec14,1),(vec20,2)]⟩
set_option maxHeartbeats 0 in
private def c185 : CheckedTail := ⟨t185,by decide +kernel⟩
private def t186 : PairTail := ⟨[5,2,2,2],v1,[(vec14,3),(vec18,2),(vec4,2),(vec6,2),(vec0,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c186 : CheckedTail := ⟨t186,by decide +kernel⟩
private def t187 : PairTail := ⟨[6,2,3,1],v0,[(vec22,3),(vec9,3),(vec0,3),(vec19,2),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c187 : CheckedTail := ⟨t187,by decide +kernel⟩
private def t188 : PairTail := ⟨[5,2,5,0],v0,[(vec18,5),(vec2,3),(vec21,2),(vec5,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c188 : CheckedTail := ⟨t188,by decide +kernel⟩
private def t189 : PairTail := ⟨[7,3,0,3],v0,[(vec2,3),(vec24,3),(vec19,3),(vec0,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c189 : CheckedTail := ⟨t189,by decide +kernel⟩
private def t190 : PairTail := ⟨[7,3,2,1],v0,[(vec26,3),(vec5,1),(vec2,3),(vec15,2),(vec9,3),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c190 : CheckedTail := ⟨t190,by decide +kernel⟩
private def t191 : PairTail := ⟨[5,3,3,0],v0,[(vec22,3),(vec19,3),(vec9,3),(vec0,2)]⟩
set_option maxHeartbeats 0 in
private def c191 : CheckedTail := ⟨t191,by decide +kernel⟩
private def t192 : PairTail := ⟨[6,4,0,2],v0,[(vec1,4),(vec20,3),(vec24,2),(vec9,1),(vec5,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c192 : CheckedTail := ⟨t192,by decide +kernel⟩
private def t193 : PairTail := ⟨[5,4,1,1],v0,[(vec1,4),(vec9,3),(vec15,1),(vec20,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c193 : CheckedTail := ⟨t193,by decide +kernel⟩
private def t194 : PairTail := ⟨[5,4,2,0],v0,[(vec1,4),(vec9,3),(vec15,1),(vec20,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c194 : CheckedTail := ⟨t194,by decide +kernel⟩
private def t195 : PairTail := ⟨[5,5,0,1],v0,[(vec1,5),(vec9,3),(vec20,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c195 : CheckedTail := ⟨t195,by decide +kernel⟩
private def t196 : PairTail := ⟨[6,5,1,0],v0,[(vec1,5),(vec9,3),(vec20,3),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c196 : CheckedTail := ⟨t196,by decide +kernel⟩
private def t197 : PairTail := ⟨[6,0,4,2],v0,[(vec15,4),(vec9,3),(vec11,2),(vec27,1),(vec5,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c197 : CheckedTail := ⟨t197,by decide +kernel⟩
private def t198 : PairTail := ⟨[6,2,1,3],v0,[(vec24,3),(vec0,3),(vec2,3),(vec18,1),(vec19,2)]⟩
set_option maxHeartbeats 0 in
private def c198 : CheckedTail := ⟨t198,by decide +kernel⟩
private def t199 : PairTail := ⟨[7,0,3,2],v0,[(vec3,3),(vec9,3),(vec20,3),(vec11,2),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c199 : CheckedTail := ⟨t199,by decide +kernel⟩
private def t200 : PairTail := ⟨[7,1,1,3],v0,[(vec11,3),(vec20,3),(vec9,3),(vec1,1),(vec3,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c200 : CheckedTail := ⟨t200,by decide +kernel⟩
private def t201 : PairTail := ⟨[8,5,0,0],v0,[(vec5,1),(vec1,5),(vec9,1),(vec20,3),(vec27,1),(vec14,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c201 : CheckedTail := ⟨t201,by decide +kernel⟩
private def t202 : PairTail := ⟨[11,0,0,3],v0,[(vec0,3),(vec11,3),(vec9,3),(vec20,3),(vec5,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c202 : CheckedTail := ⟨t202,by decide +kernel⟩
private def t203 : PairTail := ⟨[8,0,1,3],v0,[(vec11,3),(vec0,3),(vec20,3),(vec7,1),(vec9,2)]⟩
set_option maxHeartbeats 0 in
private def c203 : CheckedTail := ⟨t203,by decide +kernel⟩
private def t204 : PairTail := ⟨[9,0,2,1],v0,[(vec14,1),(vec7,2),(vec0,3),(vec20,3),(vec9,1),(vec23,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c204 : CheckedTail := ⟨t204,by decide +kernel⟩
private def t205 : PairTail := ⟨[8,1,0,2],v0,[(vec9,3),(vec2,3),(vec10,2),(vec20,2),(vec21,1)]⟩
set_option maxHeartbeats 0 in
private def c205 : CheckedTail := ⟨t205,by decide +kernel⟩
private def t206 : PairTail := ⟨[9,1,1,1],v0,[(vec9,3),(vec20,3),(vec0,3),(vec4,1),(vec11,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c206 : CheckedTail := ⟨t206,by decide +kernel⟩
private def t207 : PairTail := ⟨[8,2,1,1],v0,[(vec0,3),(vec2,3),(vec26,2),(vec24,1),(vec9,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c207 : CheckedTail := ⟨t207,by decide +kernel⟩
private def t208 : PairTail := ⟨[11,3,0,0],v0,[(vec9,3),(vec19,3),(vec0,3),(vec2,3),(vec5,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c208 : CheckedTail := ⟨t208,by decide +kernel⟩
private def t209 : PairTail := ⟨[11,0,2,0],v0,[(vec0,3),(vec7,2),(vec20,3),(vec14,1),(vec2,1),(vec9,1),(vec5,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c209 : CheckedTail := ⟨t209,by decide +kernel⟩
private def lib0 : List CheckedTail := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23]
private def lib1 : List CheckedTail := [c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47]
private def lib2 : List CheckedTail := [c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71]
private def lib3 : List CheckedTail := [c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95]
private def lib4 : List CheckedTail := [c96,c97,c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c119]
private def lib5 : List CheckedTail := [c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,c132,c133,c134,c135,c136,c137,c138,c139,c140,c141,c142,c143]
private def lib6 : List CheckedTail := [c144,c145,c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,c161,c162,c163,c164,c165,c166,c167]
private def lib7 : List CheckedTail := [c168,c169,c170,c171,c172,c173,c174,c175,c176,c177,c178,c179,c180,c181,c182,c183,c184,c185,c186,c187,c188,c189,c190,c191]
private def lib8 : List CheckedTail := [c192,c193,c194,c195,c196,c197,c198,c199,c200,c201,c202,c203,c204,c205,c206,c207,c208,c209]
private def libs : List (List CheckedTail) := [lib0,lib1,lib2,lib3,lib4,lib5,lib6,lib7,lib8]
private def readTail (i : ℕ) : CheckedTail := (libs.getD (i/24) []).getD (i%24) c0
private def tags0 : ℕ := 0x28800000500000009e0000013800000268000004c00000096000001280000024800000480000008e0000011800000228000004400000086000001080000020800000400000007e000000f8000001e8000003c00000076000000e8000001c800000380000006e000000d8000001a8800003400000066032130c4c6026179800002e0000005a000000b000000158000002a00000052000000a004e26129800002400000046000000880000010800000200000003e00000078000000e8000001c0000003600000068000000c800000180000002e00000058000000a8000001400000026000000480000008800000100000001e0000003880000068000000c00000016000000280000004800000080000000e0000001840000028000000400000006000000080000000800000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass0 : tailTable readTail groups 2147483648 0 (parts 3 11) tags0=true := by decide +kernel
private def tags1 : ℕ := 0x2880000069000000980000012c000003400000048000000960000019c40000330000004800000084000001000000020000000650000007a00000190000001d80000040000000720000018c000001e8000003c0000007600000188400001c80000061000000c00000017c00000150000002a00000050000000a0000001200000024000000440000008800000100000002a000000bc400000a0000002e80000024000000b820000088000001080000020000000b60000004c00000098000005a000000b20000003c000000780000058100000ae0000002c000002b000000140000002600000154000002a000000050000001e0000014c0000000800000520
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass1 : tailTable readTail groups 2147483648 1 (parts 3 10) tags1=true := by decide +kernel
private def tags2 : ℕ := 0x21800000340000006800000108200001a000000428000008410000106200001940000032800000640000010020000208000003180000063000000c80000020400000400800007f000000c6000001f8000003c00000078000000fa000001f0000003d8000007a000000e8000001e4000003c00000077100000ec000001d4000003a80000074000000e62000016c000002d80000072000000e2000001c000000378000006e000000b0200001b400000360000005b000000d6000001ac000002a00000054000000d40000014c0000029800000520
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass2 : tailTable readTail groups 2147483648 2 (parts 3 9) tags2=true := by decide +kernel
private def tags3 : ℕ := 0xa20000014200000280000004f8000009e0000013a00000190000004e0000009b0000013200000190000004d0800007f000000fe000002640000032000000980000012e000001fc000003d000000960000012a0000025000000498000009200000122000001e800000480000008f000000e4000001c800000388000006f000000de0000023800000468000008c00000116000001c8000004500000089000000de000002200000043800000520
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass3 : tailTable readTail groups 2147483648 3 (parts 3 8) tags3=true := by decide +kernel
private def tags4 : ℕ := 0x144000002840000058800000b0000001360000026c0000057880000ae00000136000002b40000056000000970000012e000002ac000004b0000009500000154000002480000049000000a500000152000002540000054000000a70000012400000298000005280000090000001160000022c00000450000008a00000148000002200000044000000a30
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass4 : tailTable readTail groups 2147483648 4 (parts 3 7) tags4=true := by decide +kernel
private def tags5 : ℕ := 0x144000003100000061800000c20000018200000300000005f800000be00000156000002f4000005e000000bb00000174200002ac0000054800000b900000170000002dc000005b000000b500000152000002d000000450000008a00000114000002cc0000059000000a30
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass5 : tailTable readTail groups 2147483648 5 (parts 3 6) tags5=true := by decide +kernel
private def tags6 : ℕ := 0xc40000018800000300000005f000000be0000017a000002ec000005f000000c600000152000002e4000005b800000b70000018c000002a4000005c800000c50000016e000002cc0000059000000a90
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass6 : tailTable readTail groups 2147483648 6 (parts 3 5) tags6=true := by decide +kernel
private def tags7 : ℕ := 0x324000005f000000be0000017c000002f8000005e800000b90000017c00000320000005e800000b90000018e0000031c0000059000000b20
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass7 : tailTable readTail groups 2147483648 7 (parts 3 4) tags7=true := by decide +kernel
private def tags8 : ℕ := 0x68000000cf0000019e000002e40000067000000cd00000172000003300000065800000ca0
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass8 : tailTable readTail groups 2147483648 8 (parts 3 3) tags8=true := by decide +kernel
private def tags9 : ℕ := 0x68000000ce0000019c000003440000067000000ca0
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass9 : tailTable readTail groups 2147483648 9 (parts 3 2) tags9=true := by decide +kernel
private def tags10 : ℕ := 0x3400000068800000ca0
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass10 : tailTable readTail groups 2147483648 10 (parts 3 1) tags10=true := by decide +kernel
private def tags11 : ℕ := 0xd00
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass11 : tailTable readTail groups 2147483648 11 (parts 3 0) tags11=true := by decide +kernel

theorem pairCovered (v : Shape) (mem : v∈parts 4 11) : ∃g∈groups,GroupTail g v := by
  change v∈(List.range 12).flatMap (fun a=>(parts 3 (11-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
  have lt:=List.mem_range.mp ha
  interval_cases a
  · exact table_sound _ _ _ _ _ _ pass0 r hr
  · exact table_sound _ _ _ _ _ _ pass1 r hr
  · exact table_sound _ _ _ _ _ _ pass2 r hr
  · exact table_sound _ _ _ _ _ _ pass3 r hr
  · exact table_sound _ _ _ _ _ _ pass4 r hr
  · exact table_sound _ _ _ _ _ _ pass5 r hr
  · exact table_sound _ _ _ _ _ _ pass6 r hr
  · exact table_sound _ _ _ _ _ _ pass7 r hr
  · exact table_sound _ _ _ _ _ _ pass8 r hr
  · exact table_sound _ _ _ _ _ _ pass9 r hr
  · exact table_sound _ _ _ _ _ _ pass10 r hr
  · exact table_sound _ _ _ _ _ _ pass11 r hr

end ToroidalSide49Mixed.Three

namespace ToroidalSide49Mixed.Three
open ToroidalSide49Layers ToroidalSide49Pairs

theorem pack_rows (R : K→Finset K) (xs ys : List K) (nd : (xs++ys).Nodup)
    (ct : xs.length=3) (size : ys.length ≤ 11)
    (tri : ∀i∈xs,(R i).card=3) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (xs++ys).toFinset := by
  apply groups_pack 11 groups pairCovered R xs ys nd _ size pairs
  intro g hg
  apply ready g hg (xs.map fun i=>canon (counts 7 (R i))) (by simpa using ct)
  intro z hz
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz
  exact triple_type _ (tri i hi)

end ToroidalSide49Mixed.Three

namespace ToroidalSide49Mixed.Four
open ToroidalSide49Layers ToroidalSide49Pairs
def e0 : Shape := [3,3,1,3,2,3,1]
def e1 : Shape := [3,3,1,3,3,2,1]
def e2 : Shape := [3,2,3,3,3,1,1]
def e3 : Shape := [3,2,3,3,1,3,1]
def e4 : Shape := [3,3,3,1,3,2,1]
def e5 : Shape := [3,3,2,3,3,3,0]
def e6 : Shape := [2,3,2,2,2,1,1]
def e7 : Shape := [3,2,1,2,2,2,1]
def e8 : Shape := [2,2,3,1,3,1,1]
def e9 : Shape := [3,1,2,3,2,1,1]
def e10 : Shape := [2,1,2,3,3,1,1]
def e11 : Shape := [3,1,2,2,3,1,1]
def e12 : Shape := [3,2,3,1,2,1,1]
def e13 : Shape := [3,3,1,3,1,1,1]
def e14 : Shape := [1,3,3,3,1,3,0]
def bounds : List Shape := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14]
def g0 : List Shape := [e14,e7,e9,e10,e6,e13,e8,e11,e12]
def g1 : List Shape := [e0]
def g2 : List Shape := [e2]
def g3 : List Shape := [e1]
def g4 : List Shape := [e3]
def g5 : List Shape := [e5]
def g6 : List Shape := [e4]
def groups : List (List Shape) := [g0,g1,g2,g3,g4,g5,g6]
end ToroidalSide49Mixed.Four

namespace ToroidalSide49Mixed.Four
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

def triKinds : List Shape := [[0,0,0,0,0,0,3],[0,0,0,0,0,1,2],[0,0,0,0,0,2,1],[0,0,0,0,1,0,2],[0,0,0,0,1,1,1],[0,0,0,0,2,0,1],[0,0,0,1,0,0,2],[0,0,0,1,0,1,1],[0,0,0,1,1,0,1],[0,0,0,2,0,0,1],[0,0,1,0,0,1,1],[0,0,1,0,1,0,1]]
theorem allTriKinds : ∀a∈tripleTypes,a∈triKinds := by
  have yes : tripleTypes.all (fun a=>decide (a∈triKinds))=true := by decide +kernel
  exact fun a h=>of_decide_eq_true (List.all_eq_true.mp yes a h)

theorem orientations : rotationFacts triKinds=true := by decide +kernel

end ToroidalSide49Mixed.Four

namespace ToroidalSide49Mixed.Four.Proof0
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0xcc5240cc5240e51230e51230f45440e45230e45230e49230e49230ec9230cc5640e51430e51430e55430e55430ec5430d45250d45250cd9250cc5250cc5440e51230e51230cd5440cc5a30d45a30ccd440e49a30cc9a30cc5250cd5440e55230cd5230ccd251d45060f45a40d51230ed1230e49230ec5230d45230e49230e49230cc9a31ec5460e45a30e45a30d55230d55230ec5a30d55230ed5230ed5640d55230d55643f51430f45640cc5242ec1830e55430e55430d45c30cd9240e49c30cc9c30f45250cd5240e55430ed5430d4d610dc9610e55430e55430ed5430d4d610ec5430ec5430cd9640e59430ecd240dcd410dcd410dcd410f4d240cc5241dc5260e45830e45250cc5830d45830ccd240e49830ec9830dc9610cd5240e45830d4d610dc9610dc9610cd5240cc5830d4d610d4d610cc5830ec5830d4d610d4d610ec9830dcd410dcd410dc9610dc9610d4d610d4d612f59830dcd410dcd411ec9060dcd410dcd411cc5460cc9240e45830cc9240e49830ec9830ccd240ccd240ec9830dc9610cc9240cd5640d4d610d4d610ec9240f55640cc5830d45830d55830cd5830ec5830d4d610ec5240d45240dc9610dc9610ed9640dc9610d4d610ecd610d4d810d4d610d51610ec5640d4d610e49611dc9260ccd240d51610d51610d51610ecd240dd1610d51611ec9261dc5260e45831cc1460d55830cc5830ec5830e49830e59830d4d610dc9610e45830e45830d4d610dc9610dc9610d45830cc5830d4d610d4d610d4d810dc5650d4d610d4d610ec9830d4d610d4d610dc9810f49830d4d810d4d610d4d610dc9610d4d610dc9810dd1410e4d410d4d610ecd610d4d610d4d610dcd810ec5440dd1410dd1410e4d810e4d450d51611d49060dd1410dd1410dd1610f4d450e4d410e51410e4d412cc1660e45830e45830e49830cd5830ec5a30ccd240e59830d4d610dc9610e45650cd5830d4d610d4d610dc9810d55830cc5830d4d810d4d810d4d810ec5830d4d610ecd610d59830dc9610dcd810dcd810dc9610d4d610ecd610d4d610d4d610d51610dc9810dd1610e49610d4d810d4d810d51610d4d810d51610ed1230dd1610d4d810dc5a40d51610ecd610d4d610d51610d51610dd1810dc9810d51610dcda10e49810e51230d51610d51610dd1610d51610ed1230dd1610d55610dd5240dd5610ed1618ec5c42c45c37e4dc20d45a30cd5830ec9832c49c32c49c30d4d815f51a30e45a30cd5830d55830dc9812e45c30d45a30cd5830d4d810f55830d4d812e49c30e49a30d4d810d59830dcd810d4d810dcd810f49a30f45a43c51620d51610d51610dc9a10dc9a10d51613f51620f45a40d4d810d51610d51610d4d810cd1a30dcd810d51a16f55820d51610ed1613cd5620d51610dc9a10dcda10d51610e51610e51610dc9a10d51610ed1610d51610d51610d55810ec5830d55610e51610dd5810e51610ed1610d55610ed1610d51610f55835cd9a30dd5810d55615c59a30e55610d55810ed1610ed161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g0 24 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0xd45240e45230cd1230e51230e45430cc5230e49a30cc9230d55230ec9230e45430e45230e45230e49230e49230ec9230ccd240e59230ec9230cc5250e45230cd1230e51430e55430e55430ec5430cc9a30e4d230ecd230d45a30cd5230e55230ecd230cd5231ed5620d45230cd5230e49230cc9230e49231f41250cc9230ec5230d45230dc9230e49230e49230d4d230dc5230ec9230d55230d55230d4d240d55230d55230ecd240d45240e45630e45240cd5430cc5630ec5630e49630e59630ccd610dc5610ccd610e4d610ccd610ccd610ec5630cd5430e4d610ccd610dd5430ed5430dc5640cd9430cd9630ecd430d59630ecd430ed9430f4d430cc5240e51230e51230e55430e55430ec5450ccd610e4d610ccd610dc5610ccd610e4d610cd5230ccd610ec5630e55230e4d610ccd610f45630dd5610ecd610e4d610e59430ccd610ccd610dcd610ed9430dc5810ccd610e4d610ed1230ccd610dcd610cd1230cd1610dcd610d45240d51230ed1230e49230ec5230d45230e49230e4d610ccd610dc5240cc9240e4d610ccd610d55230dc9240d55230ed5230ed5830d55230dd5610ecd240e4d610e4d810ccd610ccd810ec9230ec9230dc5810e4d610e4d610ccd610cd1610ecd610ecd810ccd810e4d610cd1610e51610d51230cd1610ccd240ed1610dd1610dd1612f51620d45830e45830e49830d55830cd5630ec9630ccd610e4d610ccd810dc5610ccd610e4d810d55630ccd810ec5830ccd810e4d610ccd810dd5610dd5610ecd610ccd610e4d610d59630ccd610dcd610ed9630f4d440ccd610e45830ec5830dcd610ecd610ecd610dcd610e45830e4d610e4d610ccd810ccd810ecd610ecd610cd1810e4d610e4d810cd1610e4d450ecd450dd1610ed1610dd1610cd1611e55410dd1613dc9261f51a20cc5831dc9a10f49830cd5830ec5a30ccd810e4d610ccd610dc5810ccd810e4d610ec9830cc5a30ec9830ccd810e4d811c59a10dd5610dd5610ecd810e4d610e4d610ccd610dc5810ecd610dcd810dc5810e4d610e4d610ccda10cd1610ecd610ecd610dd1610e4d610cd1610e4d810ccda10ccd810dcd810ed1610dd1610dcd811d45c50cd1610e51610ecda30cd1610ecd610ecd610cd1810dd1610dcda11e49c10cd1610e55610cd5610dd1610ed1610ed1610dd1610dd5610cd5830dd5610ed161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g0 24 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0xd45230e45820cd1820e51820e45220cd1220e49a30e55430d55241f55050cc5430e51220e51220cc9230e45620ec5620cd9230ccd230d4d230dc5240cc5230cd1a20e51620cc5a20e55620ec5620ccd230e45a20cc5a20dc5240cd5230e55430ecd430cd5431f55a20e45a20e51a20e45630cc5a20e45a20ec9630e45a20e4d220ccd220dc5a30cc9230e4d220ccda20cd5a20ec9230ccd240ccd230d4d230dd5220dd5220ecd230d45630e51620e45230e45620e45620ec5620f49630e59230ec9230f45630cc5630cd5230cd5620d55230ec5230e45620e45620cc5620d55230ec5621dc9800cd9630e59620cd9620d59230cd9631dd9040f49240e45230e51620e51620e55620e55620ec5620cd9630e45820ec5820cc5240cd5230e55620cd5620cd5230ec9630e45620e45620cd5620cc5820ec5620ec5620e4d230e59620cd9620f4d630ecd230ed9620f4d230cd1230e51620ed1620ccd240ecd230cd1620f4d231dc5050d45230cd1820e49230cd5820e55821f4d240cc9230ec5230ec5820dc9230e49230e49230d4d230dc5230ec9230cc5820e55820ed5820cd5820d55230ec5820d4d230e4d820ecd820d4d230ccd230ccd820d45240cd1230e51220cd1220f4d230ec9230ed1220dd1230e45230d4d240e51220ccd240f4d240ccd240ed1220d4d240cd1240e4d240e45820e51821d49800e55620e55620ec5820e45820e45820ec5821dc5a10f49830e55620ed5620cd5821dc9a00e55620e55620ed5620cc5820ec5620ec5620cd9820e59620cd9820cd9820ec5830ed9620f45830e4d821ed1400ed1620cd1820ec5830ed1620f4d821f4da10e45820e45820cc5820dc5830ec5821dc9a00f4d830e45820e45821d55401ed5400ed1621d55400ed1621f51400f51621e55404ed5613ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g0 24 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xcc5240e45230e51230e51430d45230cc5230e45230e49230d55232f4d230e45430e45230e45230e49230cc5230d45610ccd410e4d410d4d210dc9210e45230cd1230e51230cc9610e49610d45610cc9610e4d410ccd410d45610cd5230e4d410ccd410cd5231f55230d45230d51230e49230e49230e49610d45610d45230e49610cc9610d45230e49230e49230cc9230d4da10dc9a10d55230d55231f4d250d55610dd5231f4d250d45610d51610e49610d45610d45610d45c30ccd410e4d410cc9610dc5410ccd410ccd610cc9610dc5610dc5610cc5430e4d410cc5630dd5410dd5410ecd410ccd410e4d410cd9630ccd410dcd410ccd430f4d430d45610d51610e49610e49610d45610d45610d45610e4d410ccd410d45610e49610e4d410cc9610dc5610dc5610d55610d55610cd5230dd5410dd5410ec5430e4d410e4d410ccd410dc9610ecd410ec9610dc9610e4d410e4d410cd1230cd1410ecd410ecd410dd1210e4d211f59a20d51610ed1610d45610ec5610d45610e49610e49610cc9611ecdc20cc9810e49810ec5830d55611f45c30d55610cc5830d45830d55810d55810ec5830e49610e49610d45810d45810ec9610ec9613d41c30cc9810cd1610cd1610d51610cd1610ec9810d51610dc5811f59a20cd1610d51610d51610cd1610ed1611cd9a21ed9624f5562
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g0 24 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0xe45220cc5820cd1820e51430cc5220cc5230e49a30f49230d55231f55630e45220cd1610e51610cc5610e45610ec5620cc9230e4d210ccd210f45230cc5a20cd1610e51610cc5610e55620ec5430cc5a20e45610ec5620cc5a20ccd230e55230ecd230cd5231ecd400e45a20e51a20e51610cc5a20e45610ec5620ccd220e4d220ccda10dc5a10ccda10e4da10ccda10ccda10dc9230d55230e55610cd5610dd5220dd5220ecd220e45610e51610e51220cc5610e45610ec5620e45610e45610cc5610f45630e45230e4d610ccd610cd5610ec5230e55220e55220cd5220dc5610dc5610ecd430cd9620e59620cd9620cd9620ec9230ec9230f49230e45610cd1610e51610cc5610e55621dc9c10e45610e45610ccd610cc5810cd5610e4d610ecd610cd5610ec5630e55610cc5630cd5610dc5610dc5610ec5620e4d610e45810ccd610ccd810cd9630ccd610f4d610e4d610e4d610ecd610cd1610ecd610ccd610f4d610e4d61
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g0 24 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0xcc5220d45810d51810e51410d45210cd5210e49210cc9210e49211f55040e45410d51210ed1210e49210ec5210d45210e49210e49210ccd410d45230cc5620e51410e51410e45410e45410d45610cc9a10e4d210ccd210d45a10ccd230e4d210cd5410ccd231ed5600d45a10d51a10e49a10d45a10d45a10ec5630d45a10ec5a10d4d210dc9210e49a10ccda10d4d210d4d210dc5a10ccd220e55620ed5620dd5220ccd230ecd220e45410cd1411ec5810d45610cc5611d41c40e49610e4d410ecd410dc5620cd5410e55410ecd410cd5410ec5610cd5410e55410ecd620dc5410dd5410dc5620e4d410e4d410ecd410d59610ecd410ccd410f4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g0 24 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x1f51621e45c20cd1230e51230d45250cc5230e45230cc9230e49230ec9230d45250cd1430e45230cc5430cc5230d45610ccd410e4d410d4d210dc9211f59820cd1230e51230cc9610e49610ec5430ccd410e4d410ccd410dc5410ccd410e4d410ccd450ccd411ecd021f41c51ed5611ed5610cc9610e49610d45610cc9610e49610d45610d45610cc5a30e49610cc9610d4da10dc9a11ed9611c59a31d59610d55610d55614ed162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g0 24 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0xe45220e45820e51820e51230cc5220cd1221ec5600cc9231e59600ec9230cc5610cd1610e51610cc5610e45620ec5620ccd210e4d210ccd220dc5210cc5610cd1610e51620cc5620e55620ec5620cc5610e45620ec5620cc5a21d55401ed5601f55601dd9a11f5562
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g0 24 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0xd45210d45810cd1410e51410e45410cc9210e45230cc9211ed5602f45030d45210cd5210e49210cc9210e49210d45610cc9210ec5210d45210dc921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g0 24 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0xd45210cc5410cd1411d45030e45410f51411d41621dd9a31dd9a32f4d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g0 24 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0xd45240cc5820cd1820e5182
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g0 24 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xd4521
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g0 24 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g0 := by
  apply of_words triKinds g0 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof0

namespace ToroidalSide49Mixed.Four.Proof1
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x7ac82b72505b9282dc9416e4a0b52405d9202d49016a480b72405b92c2dc9417a4a0b53405a9a02dc9016a680b53405b9202dc9016e4a0b72505b9282d4141760a0b50505b9282f49416e0a0b70505b9282dc9416e4a0b72505b9282dc961624b0bb2585b9a82dcd416e0a0b73505b9a82c4d416e6a0b73505e9a82c4d416e6a0b92585b9a82dcd416e6a0b73505b9a82ec9236e4b0b12585a92c2d4161760b0bd0585a82c2d41616e680b73405892c2d49616e680b73405b92c2c4d616e4b0b73405b9a02dcd016e4b0b74585aa2c2dcd016e680b73405b9a02e4d017a482b72505e9282dc941760a0b50505b9a82d4d416e0a0b70505b9282f49416e4a0b72505a92c2ecd41766a0b53505bb282f4d417a6a0b73505a9a82dcd41626a0b53505e9a82dc16172282b55505aaa82dd5416aaa0b75505baa82f45256e4b0b12585d92c2dcd417a6a0b70505b9a82f4d41626a0b73505892c2ec9616a6b0b52585c92c2dcd417a6a0b73505b9a82dc9616e4d0b73505e9a82c4d416e6a0b70585b9a82dc161764b0bb2585baa82dd5417a4b0b75505baa82ec9616e6a0bd3505b9a82dcd416eab0b75505b9a82ecd41766a0b72505baa82ecd416e4a0b72505b9282dc9417a4a0b72505b9282ecd41766a0b53505c9282e49416eca0b7650589302dd9416eca0b7260589a82ecd416a8a0b53505c9a82f4d41726a0bb3505d9a82d4d41628a0bd3505e9a82dd141764a0b55505aaa82dd5416aaa0b55505eaa82e55416aaa0b72685ba282d51416e8a0b14505aa282f51416eaa0bb4505daa82ed1416e4d0bb2585d92c2dcd416e6a0b72585b9a82dcd416e6a0b73505b9a82f4d416e6a0b73505e92c2dc9617a4b0b72585c9a82e4d416e4d0b73505b9a82dcd416e6a0b73505ba282e4d416e6a0bd3505b9a82dcd416eaa0b74505b9a82ecd416e4d0b55585baa82e4d41726a0b75505c9a82e4d41766a0b74505ea282c51416e8a0b75505ba282dd541768a0b74505da282dd5416eaa0b15505baa82dd5416eaa0b95505d9a82ecd41766a0bb3505d92c2c556176ab0b12585d92c2dc1a1764b0bb2585a92c2d41c16acb0bb4585aa2c2d59617a6d0b16585db2c2d5961724b0b92585e9b42ed161768b0b545858a342f51616a8b0b90585da2c2ed1616a8b0b55585ea2c2d5161628b0bb4585aaac2ed5617aab0b55585a9b82d556172ab0bb2585d92c2ed161768b0bd4585aaac2f51616a8b0b14585da2c2d5561768b0b15585daac2f55616aab0b95585aaac2c556172ab0b55585daac2f556162ab0b76685eaac2e55617aab0bd55858aac2d59a16aab0b96585eaac2f5561
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g1 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x1b9242dc541666a0bd4505a8a02e490172480b32405c9202dc9016e2a0b72485e9242ccd0172680b5048599a02e4d016e280b71405b8a82ccd417a8a0b53405a9a02dc9016a680b53405b9202dc901666a0b53405b9202dc9016e480b30585b8ac2d4161664b0b12585b92c2e4161720b0b51585b92c2d4161760b0b50585a82c2e496162ab0b55585baac2c55616aab0bd5585b9242dd52176690b72485b9242dc9216e490bd2485b9242dc92176690bb3485a9a42e492172490b76485bb242c59616ec90b76485e9ac2c4d2176690b54485a9a42e4d217a690b93485b8a82cd9417a2b0b73485b9a42d41616e690b73485b9a02dcd016e690bd3485b9a02dcd016a0b0b75505eaa82dcd016e680b73405d9a82dcd216e690b73405b9a02dcd016e680b93405b9a42f4d216e680b73405baa42dcd016e680bb3485982c2dc5616a0b0b92585892c2dc961720b0b90585a8ac2dc9616a0b0bb0585a82c2d4161724b0b15585aaac2dd56162ab0b75585eaac2c4d61626b0b54585c9ac2ccd617a6b0b93585d9ac2ccd616e0b0b70585b82c2ec9616e0b0b70585aaac2d55616eab0b355859aac2f556172ab0b35585eaac2e4d416e8a0bd4505c9a82c4d416e0c0b9350589a82dd141726a0b34505baa82dd141766a0bb3505baa82dd5416eaa0b75505baa82f4d81726a0b13505b8b02e4d41726a0bb4505c9a82cd1417a8a0b74505d9a82ecd41766a0b74505d9a82cd54172aa0b755059aa82dd5417a6c0b95505baa82f5541668a0bd4505ba282dd141628a0bb5505baa82ed1417a8a0bb4505d8ac2dc5617a2b0b32585e92c2dc961766b0b33585a9ac2ecd616eab0bb0585a82c2ec961764b0b75585aaac2dd56162ab0b55585eaac2ecd61666b0b71685d9ac2ecd617a6b0b916859aac2cd5616e0b0b70585aaac2ed5616e0b0bb15859aac2cd5616eab0b75585aaac2f55616ecb0b35585eaac2cd56166ab0b555858aac2c556176ab0b755858aac2ed561764d0b355859aac2dd56162ab0b15585eaac2dd96162ab0bd5585daac2f5561
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g1 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x6e290b5150199280e49406a2a0332501c9280ccd40666a03b3405a8ac0cc9406a4903d2501a9240dc920666a0353481a9a40dcd206a2a0332501c9280e49406a69037248199280d4d206a69037348199280e49406e490372481b9280d45606a2b035158199a80e4d406e4b0333501c9a80dc5406e2a0333501a8ac0dcd406e6a03b350199a80e4d406e6a0333501b9a80ecd406a2b0352481d9240d49206a490372481a9a40d49206a490372481a9240ec9206a490352481a8ac0d59206ac90372481b9240dc9206e4b0353481d9a40f4d206a690354481a9a40e4d20662b0b32501a8ac0d4d206a690372481a9a40d4d206e49037248199280d4d206e490372481b9240d4d2076690353481a9a40dd9207a690353481a9a40dcd206a690353481e9a40e4d2066ab0b53481b9240dc9206a6903d3481b9240ed1226a2b0351581a8ac0ccd406a4b037258199a80ec5606e6a0373501a92c0d45606eaa0375501a8ac0ccd40724b0373501b9a80ecd40766a03335019a2c0dc5406e2a03b3501b9a80dc5406a2b03b1581a8ac0d4560764b03d1581c8ac0e4560666a0356581b9a80dcd40766a03b3501b9a80d59607a6a0351501c9280e4940664a0392501b9280cc940762a0373481b9a40e4940724a0373481b9a40ec9406aaa0355501b9a40dcd206e6903d5501a9a80ccd406e690373481b9a40dcd207269033450199a80dcd206e6903b2501b9a40dcd20722a0356501ab280dcd206e690373481e9b00dcd206e6903d36019a280cd1406e890374481baa40dd1206ea90375481ba240ed120
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g1 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xdc9216e490b72485a9202cc1416a280bb1405a9202cc90176681351405c9202e490166480b92405b9202cc90176280b51405b9202cc1416a480bb2405a9202d49016e480b53405a9202d49016e480b52405d9202d49016a480b92505b8a82ccd417a8a0b90505c8282f41a16e2a0bd1505b8a82dc541666a0bd3505b8282dc1416e0a0b9350589a82c5541726a0b93505d9a82ec92162a90bb548599a02e4d017a6b0b33405c9a02dc5016e280b33405da242dcd016e680bb3405c9a02e4d016ea80b75405d9a02ecd0166680b93405b9a02ccd016e680b74405c8a02dc9216ea90bb3485a9a02d4d016e480b53405a9a02dc9016e480bb3485a9a02dc9016e480b72405a9a02ecd016a680b53405bb202f4d016a680b53405b9a02d4d016a680bd3405c9a02ecd216a680b72405b9202d4d017a680b72405d9242dc54166ca0bb058599a82f4d417a6d0b33505e9a82dcd416e6a0b75505eaa82dc1416e0a0bd1585baa82f554162aa0bb3505d9a82ecd41666a0bd3505b9a82dcd41626a0bb0585c82c2cd541760b0b75505baa82ed5416eaa0b35505c82c2cd5417aca0b75505d9a82ecd41766a0b35505d9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g1 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x6a2903315019a280f5121722a03d4501c8ac0ccd40726a03b350198a80cc920722b033248199a40dc92066690333481a9a40dcd20662a0334501c9340ccd20726a03b350199a40e4d406e69037348199a80e55406ea90375481d9a80d4560662b0391581992c0d4d206e490332581a9a40d4d206e690331581c92c0dc9206e4903b15819aac0d4d206a690373481a9a40f4d206a290392481c9240cc9207249037248199240ec5206a290372481c9240e49206e290371481d9240d55206aa90375481aaa40d55207aa9035348199a40d51206a690333481e9a40e4d20662a0331581ea242ccd20726903b350199a40e4d206e29037148199a40cd5606e690373481d9a40e4d2072690375481baa40ecd2076690333481c9a40dcd2066690373481ba240e4520666903d4485b9a40dcd20766903b3481b9a40ecd21
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g1 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x662903316019aa02d4501662b033458198282cd56072ab03b350598a40cd16072280b33481c9ac0ecd2066690393581b9a40dcd20662b0334681d8a02ccd60726d03b358199ac0e4da0766b03735819aac0e55a076ab0375581daac0e4560668b03b248599a40e4d60766b0333481c9ac0dcd206e690335581caac0dd5206ea903b358199a40e55606e690373481d9a40ecd2072290334481982c2e4d20726903b3481c9a40e4d20766903715819aa40e552076690335481d9a40cd52072a90371481b8a40dd5206e2b0393481c9a40ecd206e8903b348199a40e4d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g1 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x72291371505b9242f49217a6a0b35405a8a02cc90166480b72405b8ac2cc9016a2b0b3240599a02dc90166680b33405a9a02dcd016e2a0b71505a9202f49416a480b7240598282d4d016a680b7340599282d49016a480b72405a9202dc54166ca0b5158598282f4d416e0a0b33505e9a82c4d416e6a0b75505eaa82dc1416e0a0bb258599a82f4d416e6a0b7350589a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g1 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x351481a8a40cc92072490351501c8a80e4940666a0333501d9a80cc54066a9035148199240cc9206e49033350199a40d4d207a69035150199240e454066490333481b9240ccd2066690353481b9a40cc9206aa90372481b9240ec920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g1 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x6a2903314819a240f4521722a03d4501c8ac0ccd40726a03b350198a80cc520722b033248199a40dc92066c90333481a9a40f4d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g1 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1e8a04d452066290391481a8a80e4540724a035350199a80ecd40
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g1 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x66280b3150199240f5121
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g1 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xcc520
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g1 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g1 := by
  apply of_words triKinds g1 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof1

namespace ToroidalSide49Mixed.Four.Proof2
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x6a481b5240daaa06ed5036e2b1333589c9ac4e4d0272681371409c9ac4ccd62726b1373489b9a44cc1626e691373489b9a44dcd226e2b1333589c9ac4e4162720b1330589b8ac4dc5626e68137340999ac4c4d626e681373409b9a04e4d62726b1393589b8ac4dc5626e2b139358989ac4ccd62722b139358989ac4ccd62726b13935899a2c4e51626e8b1334589ba2c4ed1626e2c1393589c9b04e41626e2b1330589ca2c4dc5626e891393489c9ac4c4d626e891393489c9a44e4d62626b1374489ba244dd122726b1374489ba244c516272691374489c9a44e4d22726b1333589c9ac4e4162720b1330589b8ac4dc5626e2b137158999ac4c4d626e0b1370589b82c4e4d62626b1333589c9ac4e4d62726b13345898a2c4c5162722b1391589c8ac4e4562726b1313589b9ac4ccd62626b1374589c9ac4f4d62726b1393589c9ac4dc5626e2b1371589c9ac4c4d62666b1391589c9ac4c4d62666b1393589c9ac4cd162728b13745899a2c4dd162766c13345898a2c4cd162668b1314589ca2c4dc582726b131358999ac4e4d62628b1393589c9ac4f4d62668b1314589ba2c4cd162628b1396589ca2c4dd1627a8b137158999ac4f5162720b139058998304dc5627a2b1371589b8ac4ccd627a6b1370589b82c4dc162726b13135898aac4e4d62726b13b3589c9ac4c4d626e6b1391589c8ac4dd162722b1333589e9ac4dcd626e6b1313589ba2c4cd162766b139358989ac4dd562726b1393589baac4e4d62726b13d3589ea2c4f5162628b13355898a2c4dd162668b13d4589ea2c4ec924726b1393589c9ac4dc5627a2b1371589c9ac4c4d62666b1391589c9ac4c4d626e8b1393589c9ac4cd1626eab1374589ba2c4ed162768b139358989ac4ccd62726b1314589c9ac4e4d62726b1313589ba2c4e4d62726b1373609c9ac4e4d62668b13d4589ba2c4dd162628b13b4589ba2c4ed162768b13945898a2c4dd162766b13b3589d9ac4e5162766b13b3589d9ac4cd1627a8b1374589ba2c4c516272ab1395589da2c4f5162768b13d4589b8b04cd982726e1330609e9b04dc182728b13945899a2c4dcd82728b13945899a2c4e5562768b1394589ca2c4dcd8272ab13b4589da2c4e5162628b1334589ca2c4e5162728b1371609ca2c4c5162668b1394589ca2c4e5162728b1394589ca2c4c516266ab1394589ca2c4ed162728b1394589da2c4e5162628b1334589ca2c4e5562728b1394589ea2c4e5162726e13945898a2c4cd562728b1394589caac4e5162728b13d4589da2c4f516266cc13165899b2c4ed162768b13b45899b304ed162768b13b4589da2c4f5162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g2 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x1b9244e4d42726a1393509c9204d510276881351409d8a04d45026e491353489d9a44e4d0272681371409c9a04e4d0266681372489c9a84e4d42726a1353409d9a04dc9026a6813b3409b9204dc9026a6813b3409a9a04d4d026e691390589a82c4ec162622b13b1589a8ac4e4962624b1332589c92c4d5162668b1334589c8ac4e45626a8b1334589aa2c4d5162668b13b4589b8a84ccd427a8a1390509c8284dc5626a8913b4489aa244e49226a8913b4489b8284d51226e0a1354489da244d51226a891396489ea244c512276891354489c9244e492272891392489c9a84e4d42726a1371509e8a84dc542726a1313509b9a04dcd02726a1313509b9a04dcd026e681334509baa84dd1226e891374489da284dd1226e891373409ba204dcd026e881393409ba244dd1226e681373409b9a04dd10272681373409c82c4d4162760b1311589d8ac4d4182724b1312589992c4e49626a8b13965899a2c4e4562722b13545899a2c4cd9626a8b1334589ea2c4e4962624b1334589c92c4e4962728b13925898a2c4c5162668b13945899a2c4e5162720b13905898a2c4c51626eac13545899a2c4f5162728b1314589ea2c4cc1626e2b1350589c92c4c49626e4b1394509ca284cd1426e4b1394509ca284cd14272aa13b4509ca284e51426eab1395509da284ed142728a13145099a284e5142728a1394509c9ac4e5142628a1334509ca284e5142728a1394509ca284e5142628a1335509ca284e5142768a1394509ca284ed142728a13145099a284e514272aa1394509ca284f5142728a13b348dc82c4d4162760b13b1589d8ac4d4562724b1312589aa2c4e49626a8b13345899b2c4e4562722b13155899a2c4d51627a8b13b4589da2c4c5162628b1354589d92c4ec962764b13916098a2c4c516266ab13545899a2c4f5162720b1390589da2c4cd1626a8b13b4589da2c4ed1626aab1314589da2c4c5162628b1335589ca2c4cd1627a8b13945898a2c4f5162764c13b45899a2c4cd562768b13b4589ea2c4d5562628b13d4589da2c4f5162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g2 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x6a281352409a9204ec9026e4b0b72585b92c2d4d0176680b72405b92c2dc9616e4b0b73505b9a82dc141626b0b73505b9a02dcd016e4b0b72585b92c2dcd416e6a0b50585b92c2dcd416e6a0b93505b9a82dcd416e6a0b73505b9a82dc9616a6b0bb358589ac2dc9616e4b0b72585b92c2dc9616e4b0b13585d9ac2d4d61724b0b92585aa2c2d51616a8b0b54585aa2c2f51616e4c0b53585b92c2dcd416e6a0b70505b9a82dcd41626a0b73505b9a82f4d41626a0b73505b9ac2dcd416e6a0b73505b9a82dcd41726b0b74505b9a82c4d41726a0b73505b9a82e4d416e4b0b72585b92c2dcd416e6a0b70605b9a82dcd416e6a0b73505b9a82dcd416e6a0b73505b9a82c4d61766b0b74505c9a82e4d41726a0b74505b9a82dcd41726a0b73505c9a82e4d416e6a0b73505b9a82dcd416e6a0b74505c9a82dcd416e4b0b53585d9ac2c4d61766b0b5060589ac2dc9616e4b0b9258589ac2ecd616e8b0b92585c9ac2d51616a8b0b74585aa2c2d51617a8b0b72585b92c2dc9616e4b0b72585ca2c2e4961626b0b54585ba2c2e4961724b0b92585c92c2e4961628b0b54585ba2c2c51616a8b0bd4585ca2c2d5161768a1372585b92c2dc9616a0b0bb0585a82c2dc9617a4b0b74505c9a82dc9616e4b0b74505c9a82e4d41626b0bb3585ba282dd1416e8a0bd3585ba282dd1416e6b0b93505ba282e4d41726a0b74505ba282dd141726a0b93505c9a82e4d41726a0b74505ba282dd1416e8a0b74505e9ac2dd1416e8a0bb4505baa82dd1416e8a0b93505c9a82e5141726a0b93505d9a82e4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g2 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xdc9226e2a1333509c9a84d450272481392409c9204d45026a281372489b9244dc92266681393409b8a04ccd0272681371409b8a04e4d42666a1393509a9a04d4d026e481353409a9a04dc9026e481353409a9a04dc9026e481372409982c4d41626a0b1371589a8ac4d4562720b1390589982c4d45626a0b13b0589a82c4d41626e2b13345899a2c4d51626e8b1354589da2c4dc9226a6913b348989a44dc9226e491372489b9244dc9226e491313489d9a44d4d2272491392489bb244d51226a891374489aa244f51226e4913d2489b9244dc9227a691393489b9244dc542666a13d4509b9a44dcd226e0c1373489b9a44dcd026e681373489b9a44dcd026e681373409c9a84c4d426e681373409b9a04e4d226e891373489b9a04dd1026e681373409c9a04dcd226e691373409b9a04dcd026e681393409b9a04cc1626a0b1350589b8ac4d45626e2b1390589c82c4cc1626a2b1350589d82c4dc5626a0b13715899a2c4cd1626e8b1374589aa2c4f5162664b13d2589b92c4dc962624b13d1609b8b04e4962624b1370589b82c4dc162722b1390589b82c4cd162668b13745898a2c4c51627a8b13565898a2c4f5162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g2 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x6e4a0b72505a9a82ecd416a480b55405daa02d4d406a6a0351409a92c0d49606a4b0353501a9a80dc9016a6a0353501b9280dc9016a4b0352581a92c0d4d406a6a0372581a9a80d4d406e4a0352581a9a80d4d406e4a0353501b9280d49606a4b03b2581a92c0d49606e4b0352581a92c0dcd406a4b0352581d92c0dcd406e6a0373501aa2c2ed1616e6a0373501b9a80e4d416a4b0352581a92c0d4d406a6a0372501a9a80d4d406e4a0372501a9ac0d4d406e4a0372501b9280d4d406a6a0353501a9a80d4d407a6a0353501a9a80dcd406e8a0373501b9a80e4d406a4b0352581a92c0d4d406a6a0372501a9a80d4d406e4a0372501a9a80d4d406e4a0372501b9280d4d40766a0353501a9a80dd9407a6a0353501a9a80dc9406e4a0373501b9280dc9406a6a0353501b9280dc9406e4a03d3501b9280dc940
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g2 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x6a480b505058aa82ed5416a2b0332581c92c0d4d206a690372481a8ac0cc960724b0353481a9a40dc9206a690353481b9240dc9206a2b0332581c92c0ccd40726a0371501c9a80d45606e69037348199a80e4d406e690373481b9a40d4560724b0392581a8ac0d45606a2b0351581d8ac0d45606a2b0392581c92c0dc5606e2b0371581aaac0d55606eab0336581baac0f5560724b0392581c9300d4d2076690372481a9a40ecd206e490372481a9a40ecd206a690353481d9a80ccd40726a0373501bb240dd920766a0353481aa240dc9206e490372481e9a40dc920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g2 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x726a139350999a84e4d426a281392409c9204d45026a281371409b9244dc9226e491333409c9a04dc50272681372489b8a04dc502660b1393509a82c4d4d026a681370489a9a04d4d026e481393489a9a04d4d026e481353409b9204cc1626a0b135058988ac4d45626e2b1390589c82c4cc1626a2b1350589d82c4dc5626a0b13715899a2c4cd1626e8b13345899a2c4f5162
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g2 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x352501a9280d4940764a0352501a9280d49406a6a0353501e9a80d49406a4a0352501a9a80d4d407a6a0352501a9280dc9406e480b52501a9280ec9406a6a03b3501e9a80d49406a4a0372501a92c0d4940766a03d3501a9a80dc941
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g2 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x6a490351501c9280e4940724a0352481a9240d49206a490372481a9240d492076490352481a9240dc9206a490352481b9240d4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g2 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1a9240d49206a4903b2481a9280d492076490352481a9240dc920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g2 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x6e4a0b52501a9280d4940
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g2 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xd4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g2 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g2 := by
  apply of_words triKinds g2 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof2

namespace ToroidalSide49Mixed.Four.Proof3
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x6e2913315899b304ec50372281334409ea2c4e4d02726813b3409b8a44cd9227a8b1333489e9a44ec162666913d3489b9a44dcd22662b1336589ea344ccd02726813b058999a04e4d026e28137140999a04f55626e681373409d9a04e4562660b13d4589b9a44f4d226e091373489e9a44c4d226e691390589c82c4ecd62766b13b0589b9a44f4d226e6913734898aac4f492372691374489ea244e4d22626913b0589c9a44c4d226e8913934899a244dd5226e8913b3489d9a44dd5226ea91375489baa44dd5226e2b139348989a44c516272691393489da244e4d22662b1336589d8a06ccd627a6b13b058999ac4f4d626e6b1373589982c4f55626e0b1370589d82c4f55627aab13b3589d9ac4ecd62766b13d3589e9ac4dcd62762b13b1589d8ac4f4d6266ab133440dbaac4dd56276ab13755899aac4d4505722b1330589ea2c4dcd226e6913b3589b9a44dcd226e691373489b9a44f4d226e691373489d82c4dc5627a2b1371589c9a44e4d226e2d1373489b9a44dcd226e691373489ba244e4d226e6913d3489b9a44dcd226ea91374489b9a44ecd2272ab1316589baa44e4d2272691375489c9a44e4d22766913d16099b304f51a2660c13d3609b8304f4d827a6c1373409b9a04cc1827aac1373409b9a04ec182666c13d3609b9a04dcd026e68137168998b04f45826e681373409b9a04dcd02726813d5609e9b44dcd026e6813b6609b9a04dcd02766d1371609e8b04dcd026e681373409b8b04dcd026e681371609eab04f55826e881374409baa04dd1026ea81375409ba204ed102722d1330689ea344dd5627aab13b35899aac4f45a2766b13b35899aac4f55626eab1375589d82c4cd5627aab1375589baac4c55626e2d1376589eb2c4ecd62766b13b3589bb344f4d6266ab13d3689baac4dd56276ab13b5589baac4f4da266ab13d6589baac4dd56276ab13b6589eaac4ec562762b1335589eaac4dc1626e0b1315589daac4dc16276ab1335589d82c4cd5627aab1375589baac4c556276cb13d5589daac4cd56262ab13d5589ea344f41a2660e1b9068989b44dc1a272ab1395589da2c4ec5c272ab1315589da2c4e5562768b13955898aac4c45a272ab1395589b8b44e45a2622d13b4589da2c4ed162768b13d4589caac4e5562768b13b4589da2c4ed1627a8b13b4589caac4e556276ab1396589daac4cd56272ab1395589eaac4e556262ab13b4589da2c4ed16266ab1390589c82c4f5162720b13955898aac4ed56272ab13955899aac4e556272ab13d55898aac4f556272ab1315589db2c4e556272cb1335589caac4f55627aab1315589eaac4f5562
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g3 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x198a04dc9416e4a0b72505b9282d490176480b52405a9202dc9016e4b0b72505e9282d4d016a680b72405a9a02d4d016e480b72405b9282dc9416e4a0b50505d8282d41416e4a0bd2505b8282dc1416e4a0b72505b9282dc9416e4a0b72585892c2ec9616e6a0b73505b8282dcd416e6a0b13505b9a82dcd417a6a0b13505b9a82e49616e6a0b73505b9a82dcd416e6a0bd3489b92c2c49616a4b0b50585d82c2f41616a0b0b50585b9a02dcd01624b0b52585b9a02dcd016e4b0b13585b92c2dcd016e680b73405b92c2dd1616a8b0b73405b9a02dcd016e680b93405c9a44dc9417a4a0b72505d8282d41416e6a0b53505b8282dc1416e4a0bd2505b9282dc9416a4b0bb3505d9a82d4d416eca0bd3505e9a82dcd416a6a0b7350589a82d4d417a6a0b7058599a04d55416aaa0b75505aaa82dd5416eaa0bb3489b92c2c4961764b0b73505e9a82dc1416e6a0bd350589a82dcd41624b0bb2585a9ac2d4961724b0b73505e9a82dcd416e6a0b72585b9342dcd417a6a0b13505b9a82dc1616e6a0b70585d92c2ec9616eaa0b75505e92c2dd5416eaa0bb2585b9a82f4d416e6a0b73505baac2dd5416e6a0bb3505d9a82dc9416eaa0bb3505b9282dc9416e4a0b72505e9282dc9416e4a0bb3505d9a82d4d41724a0b92505bb282dd941624c0b76505bb282dc981626a0bb3505aa282d4d41726a0bd3505c9a82ecd41766a0b535058a282f4d417a6a0b74505d9282d55416aaa0b75505aaa82d55417aaa0b95505aaa82dc9a16e8a0b54505ba282c51416a8a0bd4505baa82ed14176aa0bb4505b9342ec961764b0b73505b9a82dc9616e6a0b73505b9a82dcd416e6a0bd3505b9a82dcd417a4b0b72585e92c2dc961726a0b93505b9342dcd416e6a0b73505b9a82dcd416e8a0b93505b9a82f4d416e6a0b73505baa82dd1416e6a0bb3505b9342d55616eaa0b93505c9a82dd541726a0b93505d9a82dd1417a8a0b14505ba282dd5416e8a0b75505da282dd141768a0b75505baa82c55416eaa0b75505baa82e5541766a0bb3505d9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g3 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x6e490b71505a9280d49406a280b52501a9280d4d406a6a03d3501b8a82d49606a4a0352581a9280dc9406a6b0353501b9a80dcd406e2a0b52501a9280d49406a4a0372501a9a80d49406e4a0372501a9280d49406e4a0352501a9280cc1616a4b03b2581a9a80d4d406e4a0353501a9a80dc9406e4a0352581a9a80dc9406e4a0372501a9a80d4d406a6a0353501a9a80f4d406e490b52581a92c0d4d606a6b03d3581a9ac0d49606e4b0372485a92c0d49606e4b0373581b92c0d49606a4b0372581a9ac0dc9606e4b0313485aa2c0f51606e8b0354581aa2c0e4d216e2a0b36505a9280dcd216a4a0372501b9a42d4d406a6a0373501b9a42d49406a4a0372501a9280dd541766a0372501b9280d59406e4a0373485a9a80dcd406e6a0353501a9a80e4d016e690bd3485b9a02dcd016ea90b73405b9a02ecd21660b0b52581d92c0d49606a6a0372501a9ac0d4d406a6a0373501a92c0ec9606e4a0372501c92c2d49606a6a0353501b9a80d4d407a6a0353581a9a80dcd406e6a0353501b9a80e4d60766b0bb2581a92c0dd1606a8b0352581b82c2dc1616aab0b53501a9a80dcd406a6a03d3501b9a80cd5617aab0b93505a9280ec9406a4a0352501b9280d4d406a4a0352501b9280d4940764a0352501a9280d49a06aca0356501b9280dc9406e4a0372601a9a80ecd407a6a0353501aa280d4d40726a0334505d9280d49406e8a0354501e9280dd140766a0b53681a9b00dc9406e4a0352681e9b00dc9406a6d0372681aaa80d51406e8a0374501aa280d51406eaa0355501aaa80ed140
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g3 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xdc5226e4a0b12505d9282dc9416aa80bb5405a9202ec9017a480b72585a9202ec9016a480b52405b9202d4d016a480b52405b9202dc941624a0bb250589282d49416e4a0b50505d8282d41416a0a0b12505d9282d4d416a4a0b92505b9282dc9416e4a0b50505d8282d41416e4a0bd2505b8282dc1416e4a0b72505b9282dc9416e4a0b13505d9a82d4d416a6a0b93505e9a82dc961624b0bb2585a9a02d4d016e480b53405a9a02dc9016e480b12585a9a02dc9016e480b72405a9a02ecd016a680b53405bb202f4d016a680b53405b9a02d4d016a680bd3405c9a02dc522764a0bb2505b9282d49416e4a0bb3505d8282d41416e0c0bb2505d9282d49416eca0bd2505b9282f49416e4a0b72505ab282f4961766a0bb3505b8282dc1417a6a0b53505b8282cd5226aaa0b55505baa82d55416aaa0b75505c8a06ec9616e4a0bd2505b9282ec1416a0a0b73505a9a82dc1416e0a0b72505e9282dc9416e4a0b72685d9a82ecd416a6a0b76505e9a82f4d416e6a0b53505b9a82c4d416a6a0bd3505c82c2ed1616aaa0b55505baa82d55416eaa0b75505da2c2ecd41766a0b53505baa82f4d417a6a0b95585d9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g3 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x6e490b5150199280e49406a2a0332501c9280ccd40666a03b2409a8ac0cc9406a4903d2501a9240dc920666a0353481a9a40dcd206a2a0332501c9280e49406a69037248199280d4d206a69037348199280e49406e490372481b9280d45606a2b035158199a80e4d406e4b0333501c9a80dc5406e2a0333501a8ac0dcd406e6a03b350199a80e4d406e6a0333501b9a80ecd406a2b0352481d9240d49206a490372481a9a40d49206a490372481a9240ec9206a490352481a8ac0d59206ac90372481b9240dc9206e4b0353481d9a40f4d206a690354481a9a40e4d206e490b32501a8ac0d4d206a690372481a9a40d4d206e49037248199280d4d206e490372481b9240d4d2076690353481a9a40dd9207a690353481a9a40dcd206a690353481e9a40e4d2076690b53481b9240dc9206a6903d3481b9240ec921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g3 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x6a2903315019a280ec901722a03d4501c8ac0ccd40726a03b350198a80cc920722b033248199a40dc92066690333481a9a40dcd20662a0334501c9340ccd20726a03b350199a40e4d406e69037348199a80e55406ea90375481d9a80d4560662b0391581992c0d4d206e490332581a9a40d4d206e690331581c92c0dc9206e4903b15819aac0d4d206a690373481a9a40f4d206a290392481c9240cc9207249037248199240ec5206a290372481c9240e49206e290371481d9240d55206aa90375481aaa40d55207aa9035348199a40d51206a690333481e9a40e4d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g3 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x66281393489b9282d49416a281372505d9202dcd416a480b7240598a04dc9616a480b73585a9202dc9016e6b0b53405a9a02dcd016a281372505a9282dcd41760a0b50505b9a82d41416a0a0b70505b9282d49416e4a0b12505a9282cc1626e4a0bd2505b9a82d41416a0a0b73505a9a82dc1416e0a0b72505e9282c49416e4a0bd2585b9a82d4d416a6a0b13505a9a82f4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g3 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x331409a8a80d49206a490351501a8a80d4540666a0333501e9a80d4560664a03b2481e9280d49206e490333501d9a40d4d206e6a0351501a8a80d49206a4a0352481b9240cc9406a690353481b9a40d49406a490352481b9240d4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g3 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x6a29035148199240e49206a2a0391501c9280ccd40666a03b350198a80cd5206a29033248199240dc920666a0333481a9a40f4d20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g3 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1e8a04d45206a290351481a8a80d45406a2a035350199a80ecd40
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g3 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x6e490b7248599280d4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g3 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xdc921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g3 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g3 := by
  apply of_words triKinds g3 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof3

namespace ToroidalSide49Mixed.Four.Proof4
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x72881b9240dc8a06e45036e4b0b72585b92c2d4d0176680b72405b92c2dc9616e4b0b73505b9a82dc141626b0b73505b9a02dcd016e4b0b72585b92c2dcd416e6a0b50585b92c2dcd416e6a0b93505b9a82dcd416e6a0b73505b9a82dc9616a6b0bb358589ac2dc9616e4b0b72585b92c2dc9616e4b0b13585d9ac2d4d61724b0b92585aa2c2d51616a8b0b54585aa2c2f51616e4c0b53585b92c2dcd416e6a0b70505b9a82dcd41626a0b73505b9a82f4d41626a0b73505b9ac2dcd416e6a0b73505b9a82dcd41726b0b74505b9a82c4d41726a0b73505b9a82e4d416e4b0b72585b92c2dcd416e6a0b70605b9a82dcd416e6a0b73505b9a82dcd416e6a0b73505b9a82c4d61766b0b74505c9a82e4d41726a0b74505b9a82dcd41726a0b73505c9a82e4d416e6a0b73505b9a82dcd416e6a0b74505c9a82dcd416e4b0b53585d9ac2c4d61766b0b5060589ac2dc9616e4b0b9258589ac2ecd616e8b0b92585c9ac2d51616a8b0b74585aa2c2d51617a8b0b72585b92c2dc9616e4b0b72585ca2c2e4961626b0b54585ba2c2e4961724b0b92585c92c2e4961628b0b54585ba2c2c51616a8b0bd4585ca2c2d51617aac1b72585b92c2dc9616a0b0bb0585a82c2dc9617a4b0b74505c9a82dc9616e4b0b74505c9a82e4d41626b0bb3585ba282dd1416e8a0bd3585ba282dd1416e6b0b93505ba282e4d41726a0b74505ba282dd141726a0b93505c9a82e4d41726a0b74505ba282dd1416e8a0b74505e9ac2dd1416e8a0bb4505baa82dd1416e8a0b93505c9a82e5141726a0b93505d9a82e4d416e4b0b53585d9ac2c4d616e4b0b72585b92c2dc9616e4b0b7258589ac2ecd616a6b0b92585c92c2dd9616a8b0b54585ba2c2d51617a8b0b72585e92c2dc9616e4b0bd3585c9ac2dc961626b0bb3585ba2c2e4961724b0bd3585c92c2e49616e8b0b54585aa2c2c51616a8b0bd4585ba2c2ed161768b0bb3585d9ac2d4d61628b0bd3585e9ac2e5161766b0bb3585d9ac2dd1616a8b0b745858a2c2d51617a8b0b55585da2c2e5561768b0bd458598b88dc9817a4c0b73605a8302d41816a8b0bb4585aa2c2e49616a8b0bb458589302d5161724e0b54585da2c2d51616a8b0b96585ea2c2c5161768b0b54585c92c2e4961728b0b925858a2c2ed1616eac0b54585ca2c2e51616a8b0b945858a2c2ed1616a8b0b54585ca2c2f5161728b0b94585da2c2c516176ab0b72605ca2c2f5161728b0b54585caac2e5161764c0b14585da2c2d59616a8b0b94585ea2c2e5161728b0b95585da2c2f5161768b0bb4585aa2c2d59617a8b0bd4585ab2c2ed161768b0bb4585da2c2f5161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g4 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x1c8a06d450366281b9140db8ac2ccd61726b0b93405c9a02dc501726b0b33585c9ac2dcd216e690b30585b9a42dcd216e690b73485b8ac2ccd61726b0b90585c82c2cc1616e2b0b71585b9a02dcd01666b0b13585b9a02dcd016e680b93585c9ac2e4d616e2b0b71585b8ac2e4d61626b0b33585c8ac2e4d61626b0b33585c9ac2e4d61668b0b94585ba2c2cd1616e8b0bb4585b8b02e4d61726c0b90585b8ac2cc161728b0b71585ba242e4d21726b0b13585ba242e4d2172690b9358589ac2dd1216e890b74485c9ac2dd1216e890b14585c9a42dd12172690b93485c9ac2ccd61726b0b90585c82c2cc1616e2b0b71585b8ac2dc561666b0b13585b82c2dc1616e0b0b9358589ac2ccd61726b0b93585c9ac2cd161628b0b14585c8ac2e4561722b0b91585c9ac2c4d616e6b0b3358589ac2dd161726b0bd3585c9ac2e4d61726b0b71585b8ac2dc561726b0b1358599ac2e4561726b0b1358599ac2e4d61726b0b34585ca2c2dd161668b0b74585d9b02cd161628b0b345859a2c2c5161728b0b71605c9ac2c4d61666b0b935858a2c2e4d61726b0bd35859a2c2c51616e8b0b345858a2c2e5961728b0b74585ea2c2dc561666b0bd4585c82c2e4161660c0b71585e8ac2dc5616e2b0b33585e9ac2dc1616e0b0b70585c9ac2c4d6162ab0b93585c9ac2ecd61726b0b13585b9ac2e4561722b0b74585c8ac2ccd617a6b0b73585b9ac2c4d616e8b0b34585d9ac2e4d61626b0b75585c9ac2e4d616eab0b93585c9ac2f4d617a8b0bd45858a2c2cd561628b0b745859a2c2f51617a8b0bb340dc9ac2e4d61726b0b71585e8ac2dc561726b0b1358599ac2e4561726b0b13585ba2c2e4d61726b0b34585baac2dd1616e8b0bb4585da2c2e4d61626b0b33585c9ac2c5161726b0b93585c9ac2c4d616e8b0b93585c9ac2dcd81726b0b935859a2c2f51616e8b0b745858a2c2ed1616e8b0bb4585da2c2e5161628b0b74585d9ac2ecd61766b0b94585d9ac2ecd61766b0b34585ea2c2dd1616e8b0b14585caac2e5561768b0bd4585da2c2f5161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g4 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x728913914099a204e51026a2b0332581c92c0d4d206a690372481a8ac0cc960724b0353481a9a40dc9206a690353481b9240dc9206a2b0332581c92c0ccd40726a0371501c9a80d45606e69037348199a80e4d406e690373481b9a40d4560724b0392581a8ac0d45606a2b0351581d8ac0d45606a2b0392581c92c0dc5606e2b0371581aaac0d55606eab0336581baac0f5560724b0392581c9300d4d2076690372481a9a40ecd206e490372481a9a40ecd206a690353481d9a80ccd40726a0373501bb240dd920766a0353481aa240dc9206e490372481e9a40dc9206a2b0332581c92c0ccd40726a037150199a80e4d406e69037348199a80e4d406e690373481b9a40e4d40726a0333501a9ac0ecd40766a0393501ca280dcd206e890373481ba240e4d20666a0393501b9a40dcd206e690374481c9a40dcd206a2b0392581c92c0d45606a2b0371581a8ac0ec560664b0351581c92c0ccd606e2b0371581b8ac0cd96072cb03365819b2c0dd960766c0332581c92c0dc960664b0372581e8b00e4960724b0392581992c0f4d60764b03d3581c8ac0e4560668b0334581ba2c0cd160668b03d4581ca2c0cd1607a8b0351581992c0e4960726a0393501b8a80e4d40726a0333501b8ac0e4d40726a0333501baa80ecd406a6b0333581baa80d4d606eaa03b3581c9a80e5140666a0334501ba280ed140726a0393501c9a80ccd40668a03b3501d92c0e4d40726a0334501ca280dd140668a0374501da280dd1406e8a03d4501c9a80e4d40668a0334501d9a80ecd40726a0393501e9a80e4d40
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g4 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xdc921726a0b93505c9a82e49016a880bb4405a8a02ec5016a280b72485a9a42ecd2172680b93405b8a02e4d0172680b33405b9242e4d41726a0b93505a9a02ecd016e480b53405d9a02dc9016e480b53405d9a02d4d016a680b73485c82c2d4161760b0b11585d8ac2d4561724b0b12585992c2e49616a8b0b345859a2c2e4561722b0b545859a2c2d51616a8b0b34585da2c2dc541666a0bd4505c8282e41416e2b0b54485da242d512172490b54485da242dc1416a890b70505aa242ed1216a890b54485cb242f512162890bb4485aa242e492172490b94485c9242e4d41726a0b93505b8a82f45416e2a0b9350589a82dcd016e680b9350589a82dcd016e680b734059a282dd5416e890b74485ba242ed1416e890b74485b9a02dd1016e680b74405c9a02dd1216e890b73405b9a02dcd016e880b93405b9a02e41616a0b0bb058588ac2ec5616a0c0b92585892c2cc961724b0b54585cb2c2cd161722b0b91585aa2c2cd16166cb0b545859a2c2f5161724b0b125859a2c2e4961724b0b94585c92c2c5161628b0b34585ca2c2cd161728b0b90585c82c2c5161628b0b75605aa2c2cd1617a8b0b945858a2c2f5161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g4 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x72690b915859a2c2e5161662b0334581ca2c0ccd20726903b1409c8ac0e516072690b33481c9a40dc52066690393481b8a40dc520662b0334581ca2c0cc560726b037158198ac0e45606e2b033158199ac0e4d60766b0333581b9ac0e4560668b039458198ac0e45606e2b0391581c8ac0dcd206e690393581c9ac0dcd206e690373481caac0e51616e690373481b9a40e4d21728b0334601ca300e4d2072690371481c9a40e4d2066690331581c9a40e4d2066690375481d9a40e4d60726c0375481b8b00dd5206e2b0393481ca240ccd2066890374481da240e4d20722b0394581c82c2cc560726b037158198ac0e45606e2b033158199ac0e4d606e6b0333581b9ac0e4d60726b0371581b8ac0dc5606e2b0391581c8ac0cc560668b03b15819a2c0e4560726b0313585b9ac0ccd606e6b0333581c9ac0f4d61
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g4 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x72280b51405c9202e490166090b71485a8242e492162490b72485ca202e510172880b91405c8a02d452172490b12485aa242e492172480b54405da202d450176280b51405c9202e490166480b91485aaa02ed5016e890b55405c9a42dc9216a690bb348589a42dc9216e490b72485b9242dc9216e490b13485d9a42d4d2172490b92485bb242d51216a890b74485aa242f5121722a0b30505ea282e4d41626a0bb3505c9a82c4d41766a0bb1505c8282e4141766a0bb3505d8282dc5417a2a0b71505b8a82c5541722b0b9350589a82ed141726a0b1450599a82e4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g4 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x6e490b7150599a82e4d416a280b92405c9202e49016a280b51405b9242dc9216e490b33405c9a02dc50166680b93405b8a02dc501726a0b33505c9a82d4d016a680b72405a9a02d4d016e480b72405a9a02d4d016e480b72405b9202cc1616a0b0b50585b8ac2d45616a2b0b90585c82c2cc1616a2b0b50585d82c2d41616a0b0b715859a2c2cd1616a8b0b74585aa2c2ed161
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g4 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x351481c8a80cd140728a035148199240e492072490333481b9240d452072490392481c9240d45206a290351481d8a40d45206a290391501ca280e456066690393481b8a40ccd2072690371481b8a40ccd207269037348199a40dcd20
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g4 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x72290391601ca300e490166290334481ca2c0ccd20726903b3481c8a40cd12072890331481c9a40dc5207229039148199a40dc921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g4 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1c9240e452072890394501a8a40cc5207229039248199a40dc920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g4 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x6a2903315019a280e5140
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g4 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xe4520
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g4 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g4 := by
  apply of_words triKinds g4 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof4

namespace ToroidalSide49Mixed.Four.Proof5
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x66291352505a9282d49416a4a0b52505a9282d4d416a6a0bd3505a92c2d49416a4a0b52505a9282dc9416a6a0b52505b9282dc9416a4a0b52505a9282d49416a4a0b72505a9282d49416e4a0b52505a9282d49416e4a0b52505a9282d49616a4b0bb2585a9a82d4d416e4a0b53505a9a82dc9416e4a0b53505a9a82dc9416e4a0b72505a9a82d4d416a6a0b53505a9a82f4d416a4b0b52585a9282d4d616a4a0b72505a92c2d4d416a6a0b73505a92c2d49416a4a0b72505a9282d49616a6a0b72505b9282d4d416e4a0b54585a9a82dcd416e6a0b53505a9a82e4d22662b1352505a9282d49416a4a0b72505a9a82d49416a4a0b72505a9282d49416a4a0b52505a9282d4d41766a0b72505b9282dc9416e4a0b53505a9a82dcd416a6a0b53505a9a82e4d41666b1352505a9282dc9416a4a0bd2505b9282cc5256a4b0b52585d92c2d4d416a6a0b72505a9a82d4d416e4a0b72505a92c2d4d416e4a0b72505b9282d4d416a6a0b53505a9a82d4d417a6a0b53505a9a82dcd416a6a0b53505b9a82e4d416a4b0b53505b9282dc9416a6a0b72505b9282e49616a6a0b53505a9a82d4d416a6a0bd3505b9a82d4d4172691352505a9282ec9416a4a0b52505b9282d49416a4a0b52505a9282d4941764a0b52505a9282d49616aca0b56505b9282dc9416e4a0b72585a9a82d49416a4a0b72505a9282f49416e4a0b52505d9282d49416a4a0b54505e9282e4941724a0b53605aa282dc9416e4a0b72505aa282dc9416e4a0b72605aa282ecd416a6a0b54505aa282d4d41728a0b54505aa282ecd416a4d0b52585d92c2d4d416a6a0b72505a9a82d4d416e4a0b72505a9a82d4d416e4a0b72505b9282d4d41766a0b53505a9a82dd9417a6a0b53505a9a82dc9416e4a0b53505b9282dc9416a6a0b53505b9282dc9416e4a0bd3505b9282dc9416a6a0bb3505a9a82d4d416a8a0bd3505a9a82e4d41726a0b54505a9a82d4d416e6a0b53505e9a82e4941724a0b92505c9282d4d41766a0b53505a9a82d51417a6a0b93505c9a82dd141726a0bb3505a92c2d556176ab0b52585d92c2f49616a4b0bb2585b9a82dcd416a6d0b53685b9a82dcd416e6a0b52585d92c2dcd416e6a0b73505e92c2d5161764b0b73505b9a82dcd416e6a0b93505aa2c2ed1616e6a0b73505b9a82dcd416e6a0b73505a92c2ec9616e6a0b73505b9a82dd1416e6a0b73505c9a82d5161768b0b73505b9a82dd1416e6a0b73505ba282dcd41766a0b55585da2c2dcd416e6a0b73505ba282dcd416e6a0b74505c9a82ecd416aab0b96589baa82d59616eaa0b75505c9a82e4d41726a0b93505c9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g5 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x1a9242d4541664a0b92505a8a82cc9416a490b33505a9242dc9216a2a0b52485a9242d49216a490b72485a9a42d49216a490b72485a8a82cc941724a0b53485a9a42dc9216a690b53485b9242dc921664a0b53485b9242dc9216e490b51585a8ac2d4561666a0b93505b8a82ccd41726a0b71505b8a82ccd41726a0b7350599a82dcd41666a0b9350599a82ccd416e6a0bb3505a9242d492176490b52485a9242dc9216a490b52485a9242d49216a490bb2485a9242d4921764a0b56485ab242dc9216e490b72485d9a82d4d216a490b52485b9242d49217a490b72485a8a82cc941724a0b53485a9a42dc9216a690b53485b9242dc9216a690b53485b9242dc9216e490b53485d9a42d4d216a690b76485e9a42d4d216a690b72485b9242d4d216e490b72485a9a42d4d216e490b72485b9242f4d216e490b72485a8ac2d45616a2b0b33505c9a82d4561666a0b93505b8a82dc541666a0b51585b9a82dcd41766a0b33505c9a82dcd41666a0b73505d9a82ccd41726a0b71505b8a82dc5416e6a0b7150599a82ec5616e6a0b73505d9a82dcd41666a0b9158599a82e4d416e6a0b33505b9a82ecd416e6a0b73505e9a82d4541724a0b9250599282d45416a2a0b51505d8a82dcd216e690b92505c9282dcd216e690b73485aaa82d55416e690b73485b9a42f5541664a0b33505b9a42dcd216e690b73485c9a42e4941724a0b73485b9a42dcd216e690b73485b9a42cd141668a0b73485b9a42dcd216e890b73485b9a42e4d21668a0b33505b9a42dcd216e890b73485b9a42dd1216e690bb3485a8ac2d45616a2b0b33505c9a82dc541666a0b93505b8a82dc541666a0b93505b9a82ccd416e6a0b93505c9a82ccd416eaa0bb3505d9a82ccd41726a0b3350599a82dcd416e8a0b9150599a82e4d416e6a0b33505b9a82ecd416e6a0b73505c9a82e4d41666a0b74505d9a82ecd41726a0b93505c9a82ccd41728a0b73505b9a82ecd41766a0b73505ba282f4d41766a0b93505c9a82dd1416e8a0bb3505d9a82e4d41726a0bd3505c9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g5 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x6a290b315059a282e5141722a0b32485c8ac2cc92166690b72485a8a42cc92172490b32485c9242dc92166490b51485a8a42dc521662a0b34505ca282ccd2172690b7150599a42e4d216e290b7148599a42e4d416e690b73485d9a42d4561662b0b91585a9a42d4d216e490b53485a9a42dc9216e490b31585a9a42dc9216e490b72485a9a42d4d216a690b53485a9a42f4d216a290b92485c9242cc9216a290b51485a8a42ec5216a290b51485c9242e49216e290b71485b8a42d55216aa90b75485aaa42d55217aa90b3248599a42dc9216e490bb2485d9242dc921662a0b34505c8ac2ccd2172690b7148599a42e4d216e290b7148599a42e4d216e690b33485b9a42e4d2172690b33485baa42ecd2176690b33485c9a42ccd2166690b73485ba242e452166690b93485b9a42ccd216e690bb3485b9a42dcd216a2b0b31585c8ac2d4d216a690b72485a9a42d4d216e490b72485a9a42d4d216e490b72485b9242d4d2176690b53485a9a42dd9217a690b53485a9a42dc9216e490b53485b9242dc9216a690b53485b9242dc9216e490bd3485b9242dc9216a690bb3485a9a42d4d216a890bd3485a9a42e4d2172690b915059a282e5141662a0b93505b8a82e4541722a0b33505b9ac2e4d41726a0bb35059aa82ecd4166aa0b95505b8a82dc5416e2a0bb3585c9a82e4d41666a0b34505d9a82ccd41726a0b93505c9a82ecd41668a0bb350599a82e4d41726a0b34505cb282dd1416e8a0bb4505da282e4541722a0b915059a282e5141766a0b34505d9a82ecd417a6a0b74505e9a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g5 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xd49216a490b52485a9242d45416a2a0b5248599a82d49216e490b51505a9242ec9216a490b52485b9242d4d216a490b52485b9242d45416a490b52485a9242d49216e490b53485a9242d49216e490b52485a9242d49216a490b52485a8a82cc941724a0b92505a8a82d45416a2a0b51505a8a82d4541664a0b92505b8a82dc5416e2a0b5350599a82ccd416a6a0b33505d9a82d49216aa90bb5485a9242ec9217a490b52485d9242d49216a490b3250599282d49416e4a0b52505a9242ec9216a490b52485d9282f49216a890bb2485a9242d51216a6a0b52485c9a44d49216a490bb2485a9242d49216e490b52485a9242d49216a490b52485d9242d49216a490b51505ab242d59216e490b72485b9242ec9416a690b52485a9242dc9216a490bd2485b9242d492176490b52485a9242d51217a490b92485c9242d4541664a0b9250599282e49416e4a0b32505a8a82d45416e2a0b32505c9282dc5416e2a0b72505a9a82ccd416a6a0b5350599a82ecd416a2a0bb1505a8a82d4541666a0bd1505c8a82cc941666a0b71505b8a82dc541764a0b71505b8a82d4d41666a0b53505a9a82ccd41766a0b93505c9a82f4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g5 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x6a290b5148599242e49216a2a0b32485a8a42cc92166490b72485a8a42d45216a290b3248599242dc92166490bb1485a8a42dc9216a290b32485c9242cc92172490b7248599242d45216a290b7148599242e49216e290b71485b9242cc5416a490b52485a9242d49216e490b53485a9242d49216e490b52485a9242d49216a490b52485a9a42ecd216e490b72485b9242dc9216a490b51485d8a42d492176290b51485a9242cc9216a490b52485a8a42ec5216a290b51485d9282e492172490b32485aaa42ec92176490b5448599242d49217a490bb2485d9242f4d416a290b92485c9242cc9216a290b51485a8a42ec5216a290b51485c9242e49216e290b71485b8a42d55216aa90b75485aaa42d55217aa90b3248599a42dc9216e490bb2485d9242dc92172490b92485a9a42d4d2176490bb2485c8a42e4521
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g5 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x6a490b51485a8a42d45216a2a0b35485a8a42cc92166490b72485a8a82d452176290b5248599242f49216ac90b32485a9242f49216a290b51485a8a42cc92166490b7248599242ec5216a290b72485a9242d45216a290b71485a8a42d45416a490bb2485a9242d49216e490b53485a9242d49216e490b52485d9242d49216a490b71505a9242d49216a490b52485a9242f49216a4b0b3150598a82cc941664a0b725059b282ccd416a6a0bd35059aa82cc9416a4a0bd2505d9282cc94166aa0b72505b9282ec941764a0b5458599a82ecd417a6a0bb3505a9a82f4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g5 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x6a291351505a9242d49216a2a0b51505a8a82ccd41666a0bd3505a8ac2cc9416a490bd2505a9242dc921666a0b53485a9a42dcd216a2a0b51505a9242d49416a490b7248599282d4d216a690b7348599282d49216a490b72485a9242d4541664a0b92505c9282ccd416e4a0b32505a8a82d45416e2a0b32505c9282dc5416e2a0b7250599a82ccd416a6a0b3350599a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g5 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x351485a8a42cc92172490b51505c8a82e4941666a0b33505d9a82cc54166490b5148599242cc9216e490b3348599a42d4d216e690b3150599242e454166490b33485b9242ccd2166690b53485b9a42cc9216aa90b72485b9242ec921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g5 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x6a290b51485a8a42d45216a2a0b51505a8a82ccd41666a0bb350598a82cd5216a290b3248599242dc921666a0b33485a9a42f4d21
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g5 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1a9244cc54166490b51485e8a82f45416a2a0b3350599a82ecd41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g5 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x6a290b5148599242e4921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g5 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xd4521
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g5 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g5 := by
  apply of_words triKinds g5 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof5

namespace ToroidalSide49Mixed.Four.Proof6
open ToroidalSide49Pairs ToroidalSide49Mixed.Early

private def h0 : ℕ := 0x728b1394589ca2c4e516272691374489ea244e4d22626913b3511ca2c4e4162720b139158988ac4dc582728913944899a2c4f5904728b1390589c82c4cc582726c1371609ca2c4e5162768b1391689ca2c4e5162768b1395589da2c4e4582668c1393689c9b04e4d82766c1393609c9b04dd12272691335609cab04dd122726913934899ab04e55826e891374489bab04f5544728b1390589c82c4e4562622b1372411ca2c4e5162668b1391609ca2c4c5562668b1395589d8304e5162728b13b4589c8ac4e4562722b13945898a2c4cd162728b13945899a2c4f5162728b1390589c82c4cc5827a2c1371609ca2c4e5162768b1391609ca2c4e5162768b1395589da2c4e556262ab13b4589c8ac4e4562768b13945898a2c4ed162728b13945899a2c4f5162728b1314589da2c4e5162728b1334589ca2c4e5162722c1330609ea304dd582626c13b3609c9b04c4d82766c13b1609c8304e4182766c13b3609d8304dc5827a2c1371609b8b04c5582768e139360989b04ecd8272891394489ca244e4d82668c13d4609d9b04e512272891394489ca244e512266ac1395609bab04e512272891335609ca244e51227689139160998304e4182662c13d1609b8b04e556272ab13b4589c8b04e556262ab13b4589caac4ed16272ab1315589b8b04e556272ab13916899a304c5182768b1374409ba204ed16272681395589caac4dd1026e881374409da2c4e4d0272681395589caac4dd1026e8813744099aac4dd1026e8813d5589caac4c55626e881374409ba204cd56272681393409ca204e4d02722c1330609ea304e4d82626c13b3609c9b04c4d82766c13b1609c8304e4182766c13b3609d8304dc5827a2c1371609b8b04c5582722d139360989b04ed182726c131460999b04e4d82668c13d4609d9b04ecd82766c1335609e9b04ecd8272ac1316609bab04e4582722c1335609c8b04e4582762c13d4609ea304dc1826e0c13706099ab04dc1826e0c1334609c8304e558262ac13756099ab04c558266ac1395609eab04cd58262ac13d5609ca344e41a2720e1375609eab04ecd8266ac1311689d9b04ecd8266ac13d5609bab04dd582760c1335609eab04dd5826eac1315609c8b44dd9827acc13b3609d9b04ecd82668d13d36099ab04c4dc26eac1375609dab04ed5826eac13306919ab04f59826eac1375609dab04ed9827aac13b1609d8b04cd5827aac1370609b8304c558276ac1370609dab04cd582760c1335609eab04dd5826eac1315609db304f558276ac13356098ab04f55827aac13d5609bab04ed98262ac13b6609eab04f558266ac1315609eab04f5582
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p0 : table triKinds g6 21 ((words 12 3 0).map (0::·)) h0=true := by decide +kernel
private def h1 : ℕ := 0x1b9282d49616aab0bb5585b9282d4d41766a0b13505d9a82f4d446e4a0b53505d9a82c4d416e4a0b72505b9282dc9416e4a0b72505a82c2c556176ab0b12585d92c2dc9816a8a0bb4505aa282e49416a8a0bb4505aa2c2d514176891372705a9302ec9816a4c0b52605b9302d4d816a4c0b74505c9a82d4981764c0b74505c9a82e4d416acc0b56605ba282dd1416e8a0bd4489b9282dd541766a0b72505b9282dc9416e4a0bd2505b9282dc941766a0bb3505a9a82e4941724a0b76505bb282f51616eca0b76505c92c2c4d41766a0b54505ba202dd1017a6a0b93405a82c2c556176ab0b12585a9302dc9816a8a0bb4505aa282e49416a8a0bb4505aa282d5141724c0b16585da282d514172ca0b96505ea282c5141768a0b54505aa282e51417a4b0b905858a282ed1416a8a0b54505ca282f5141728a0b94505b9302c4981764c0b12605a9302dc9816a0c0bb0605ba282e4d41624c0bb2605ba282e4d41726a0b72605b9302dd1416e8a0b72605e8b04dd1416e8a0b70605c9a82e4d41726a0b93505ba282dd1416e8a0b93505c9a82f4981726a0b93505ba282f51416e8a0b74505baa82d55816e8a0bb4505da282ec96162ab0bb5585892c2ec9617a6c0bb2585d92c2d49616a0c0b56585da2c2d51616acb0bd26058b2c2ed9616acb0b92585c92c2e4981768b0bb4585aa2c2dc1817a8b0b54585c82c2ed161768b0b54585aaac2f51616a8b0b14585da2c2d556176ab0bd5585aaac2dc9816aab0b95585d92c2ec961768b0bb4585ea2c2d55617a8b0b545858a2c2ed1616aab0bb4585b9302c4981764c0b12605a9302dc9816a0c0bb0605a8302d4181624c0bb2605a9b02d4981724c0b72605b9302dc9816e4c0b72605c9342c4d816a8c0b70605ca282e5141728a0b70605d9302ec9816a4c0b94505ca282e5141728a0b94505b9302f49816e4c0b94505ca282f5581728a0b94505da282c55816a8c0b74605ca282e5141728a0b94505ca282e5141768a0b15605aab02dd581728a0b94505caa82e5141728a0bb4505ca282ed141
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p1 : table triKinds g6 21 ((words 12 3 1).map (1::·)) h1=true := by decide +kernel
private def h2 : ℕ := 0x6a4a0352501aaa80ed5406a4a0352501d9280d4d40766a03d3501a9280d4940764a0352501a9280dc9406a4a0352501b9280d49406a4a0355501daa80d4940764b03d2581a9280ec9406a4b0352501ca282e51416e890b93485c9a42d4581724c0b92605a9a80ecd406e4a0353501d9a80dc9406e4a0353501d9a80d4d406a6a03b2605aab02d55816eac0b76501bb280f55816a4b0352501d9280d49406a4a0372501a9a80d49406a4a0372501a9280ec9406a4a0352501d9a82d59406aca0372501b9280dc9407a4b0353501d9a80f4d406a6a0354501a9a80e4d406a4a0355501daa80d4940764a03d2581a9280ec9406a4a0352501a9300ec9807a4c0352601da282d594076ca0356501ab280d49807a4b0354501d9280d49406a8a0352601e9280dc9806a8a03b4501aa280d51406a8c0354501ca280e5140660c0b52601d9300d4d40766a0372501a9a80ecd406e4a0372501a9a80ecd406a6a0353501c9302d49806a4c0352601bb280dd9407a4c0353501d9a80dc9406e4a0354501e9a80dc9406a6a03b3501a9a80d4d406a8a03d3501c9280e494066ac0b54501aa280dd1406a8a03d4501ba280cd5817aac0b52601aaac0ed5606a4b03b2581e92c0d4980764b0352581a9340d4980766c03d2601a9b00ed1616a4b03b2581a92c0d49606e4c03d2581aa300ed1606a8b0372601a9300d51606e4d0352601da2c0d51606a4c0374601aa2c0e4980724c0352601d92c0d49606a4c0352601e92c0e49806a4c0392681aaac0ed1607a8b0355581bab00d51606aac0395581aaac0ed160
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p2 : table triKinds g6 21 ((words 12 3 2).map (2::·)) h2=true := by decide +kernel
private def h3 : ℕ := 0xd49016a0d0b15685dab42d414162aa0bd148999244f49226e4913505058aa82ed541624a0bb2605e9302c4941764a0b54505a9282d49816aac0bb5605a9302ed9817a4c0b52605d9302f49816a4c0b55409daa04d55026aa813b3489a8382d558176ac0b52605d9302f49816a8a0bb4505aa282e49416a8a0bb4505aa382d514172491354505da282d51416a8a0b96505ea282ec94162aa0bb550589282ec9417a4c0bb2505d9282d49416a4c0b56505da282d51416aca0bb05098b282ed9416aca0b92505c9282e49816a880bb4405aa202d51017a8a0b54505c9202d418162ac0bb560589302ed9817a4c0b12605d9302f49816a4c0b54605da302f51816a8c0bb340989302ec9816a8c0b52605c9302e49816a0c0bb0605a8302d41817a4c0bd0605a8302c5181768c0bd4605aa302e51816a8c0b14605ca302ec98162ac0bb560589302ec9817a4c0b54505da282d5141724a0b54505da282d51416a8a0bb060989302ed1416a8a0b96505cb282f5141628a0bb4505aa282d5141728a0bd0605c8302c5141768a0b54505aa282e51417a8a0b94505ca282ed141768a0b54505aaa82f51417a8a0b55505da282ed141
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p3 : table triKinds g6 21 ((words 12 3 3).map (3::·)) h3=true := by decide +kernel
private def h4 : ℕ := 0x6a490392501aa280ed1406a2a0352481d9240d49206a490372481a9240d552076a90352481d9240d45406a4903b2481a9240d4920724a0354501da280d4d2076690372481a9a40ecd206e490372481a9a40ecd206a690353481da244d49a06a4d03b2681c9a80e4d406e2a0393501c9a80ccd406a2e0393501c9a80ccd406eaa03b3501ab340d59a06eaa0356681baa80ed1416a2a0392501c9280cc940724a037250199280ec5406a2a0372501c9280e49406e2a0371501d9280d55406aaa0375501aaa80d55407aaa035350199a80d51406a6a0333501e9a80e4d40724a0354501da280e4940762a0351501c9280e49406acb0352581aaa80ed5406aaa0355501a8b00d554076aa0336501aaa80ed9407aaa0354481da240d51206a8903b2501d9280e49206a8903b4481aa240d5120668a03d4481aa240e5120
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p4 : table triKinds g6 21 ((words 12 3 4).map (4::·)) h4=true := by decide +kernel
private def h5 : ℕ := 0x72490394501ca280e51406a290392481c9240cc92072490372481c9240d512076890392481d8a40d45207249039248199a80ecd42728a0394501ca280e4d2072690371481c9a40e4d2066690351681c9a40e4d206ea90375481d9a40d45a0724d0392681a9a40ecd206e490353481d9a40dc9206e490353481d9a40d4d206a6903716819b340e59a066cd0376481bb240e4923722a0334501c8b00e4d40726a03b3501c9a80e4d40766a03516019aa80e5540766a0335501d9a80cd54072aa0371501b8a80dd5407a2b0393501c9a80ecd406e8a03b350199a80e4d40
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p5 : table triKinds g6 21 ((words 12 3 5).map (5::·)) h5=true := by decide +kernel
private def h6 : ℕ := 0x6e4a0b505058aa82ed5416a0a0b12505d9282c4d41766a0bd3505a9202d550176a80b52405d9202dc9416a480bb2405a9202d49016a0a0b15505daa82c4941764b0bd258589282ec9416a8a0b52505aa282ed1417a8a0b54505c9a44dc9416a6a0bb350589a82dc9416e4a0b72505b9282dc9416e4a0b13505d9a82d4d41724a0b92505bb282d51416a8a0b74505aa282f5141
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p6 : table triKinds g6 21 ((words 12 3 6).map (6::·)) h6=true := by decide +kernel
private def h7 : ℕ := 0x352501a9240d552076a90352501aaa40ed5206a4903b2481e9240d49406a2a03b1501a9280ec5406a2a035250199280d59406a4a0352481aaa40ed5206a4903b2481e9340d492076490352481a9240ecd2176690b53485c9242e4921
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p7 : table triKinds g6 21 ((words 12 3 7).map (7::·)) h7=true := by decide +kernel
private def h8 : ℕ := 0x724a0392481aa240ed120724a0351481d8a40d4920664903d2485c9280e4540722a039250198a80d4540724a0392501d9280ec941
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p8 : table triKinds g6 21 ((words 12 3 8).map (8::·)) h8=true := by decide +kernel
private def h9 : ℕ := 0x1d9242dc92162490bb240598282c45416a0a0b1350589a82f4d41
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p9 : table triKinds g6 21 ((words 12 3 9).map (9::·)) h9=true := by decide +kernel
private def h10 : ℕ := 0x6a490352481a9240ec920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p10 : table triKinds g6 21 ((words 12 3 10).map (10::·)) h10=true := by decide +kernel
private def h11 : ℕ := 0xd4920
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem p11 : table triKinds g6 21 ((words 12 3 11).map (11::·)) h11=true := by decide +kernel

theorem packed : EarlyGroup 4 g6 := by
  apply of_words triKinds g6 4 allTriKinds
  intro v hv
  change v∈(List.range 12).flatMap (fun i=>(words 12 3 (0+i)).map ((0+i)::·)) at hv
  simp only [Nat.zero_add] at hv
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  have bound:=List.mem_range.mp hi
  interval_cases i
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p0 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p1 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p2 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p3 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p4 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p5 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p6 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p7 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p8 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p9 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p10 _ hv
  · exact ToroidalSide49Mixed.Early.table_sound _ _ _ _ _ orientations p11 _ hv

end ToroidalSide49Mixed.Four.Proof6

namespace ToroidalSide49Mixed.Four

theorem ready : ∀g∈groups,EarlyGroup 4 g := by
  intro g hg
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Proof0.packed
  · exact Proof1.packed
  · exact Proof2.packed
  · exact Proof3.packed
  · exact Proof4.packed
  · exact Proof5.packed
  · exact Proof6.packed

end ToroidalSide49Mixed.Four

namespace ToroidalSide49Mixed.Four
open ToroidalSide49Layers ToroidalSide49Pairs

private def v0 : Shape := [3,3,1,3,2,3,1]
private def v1 : Shape := [3,3,1,3,3,2,1]
private def v2 : Shape := [3,2,3,3,3,1,1]
private def v3 : Shape := [3,2,3,3,1,3,1]
private def v4 : Shape := [3,3,3,1,3,2,1]
private def v5 : Shape := [3,3,2,3,3,3,0]
private def v6 : Shape := [2,3,2,2,2,1,1]
private def v7 : Shape := [3,2,1,2,2,2,1]
private def v8 : Shape := [2,2,3,1,3,1,1]
private def v9 : Shape := [3,1,2,3,2,1,1]
private def v10 : Shape := [2,1,2,3,3,1,1]
private def v11 : Shape := [3,1,2,2,3,1,1]
private def v12 : Shape := [3,2,3,1,2,1,1]
private def v13 : Shape := [3,3,1,3,1,1,1]
private def v14 : Shape := [1,3,3,3,1,3,0]
private def t0 : PairTail := ⟨[1,1,0,9],v14,[(vec23,5),(vec6,4),(vec19,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c0 : CheckedTail := ⟨t0,by decide +kernel⟩
private def t1 : PairTail := ⟨[1,1,0,10],v7,[(vec16,3),(vec24,2),(vec11,1),(vec10,4),(vec8,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c1 : CheckedTail := ⟨t1,by decide +kernel⟩
private def t2 : PairTail := ⟨[1,1,0,10],v9,[(vec10,4),(vec24,1),(vec16,5),(vec8,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c2 : CheckedTail := ⟨t2,by decide +kernel⟩
private def t3 : PairTail := ⟨[2,1,0,9],v10,[(vec16,5),(vec8,1),(vec10,4),(vec27,2)]⟩
set_option maxHeartbeats 0 in
private def c3 : CheckedTail := ⟨t3,by decide +kernel⟩
private def t4 : PairTail := ⟨[2,0,0,10],v6,[(vec10,4),(vec23,3),(vec16,3),(vec9,2)]⟩
set_option maxHeartbeats 0 in
private def c4 : CheckedTail := ⟨t4,by decide +kernel⟩
private def t5 : PairTail := ⟨[1,0,0,11],v13,[(vec10,5),(vec23,3),(vec16,3),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c5 : CheckedTail := ⟨t5,by decide +kernel⟩
private def t6 : PairTail := ⟨[1,0,2,9],v8,[(vec5,1),(vec6,5),(vec16,4),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c6 : CheckedTail := ⟨t6,by decide +kernel⟩
private def t7 : PairTail := ⟨[1,0,2,9],v11,[(vec16,5),(vec6,4),(vec25,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c7 : CheckedTail := ⟨t7,by decide +kernel⟩
private def t8 : PairTail := ⟨[1,2,0,9],v12,[(vec11,3),(vec6,5),(vec26,2),(vec17,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c8 : CheckedTail := ⟨t8,by decide +kernel⟩
private def t9 : PairTail := ⟨[0,1,1,8],v14,[(vec23,5),(vec10,3),(vec18,1),(vec1,1)]⟩
set_option maxHeartbeats 0 in
private def c9 : CheckedTail := ⟨t9,by decide +kernel⟩
private def t10 : PairTail := ⟨[0,1,1,8],v7,[(vec10,5),(vec24,2),(vec18,1),(vec4,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c10 : CheckedTail := ⟨t10,by decide +kernel⟩
private def t11 : PairTail := ⟨[1,0,3,8],v9,[(vec10,4),(vec17,4),(vec22,3),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c11 : CheckedTail := ⟨t11,by decide +kernel⟩
private def t12 : PairTail := ⟨[0,0,2,8],v10,[(vec16,5),(vec6,3),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c12 : CheckedTail := ⟨t12,by decide +kernel⟩
private def t13 : PairTail := ⟨[0,0,1,8],v6,[(vec10,4),(vec16,3),(vec7,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c13 : CheckedTail := ⟨t13,by decide +kernel⟩
private def t14 : PairTail := ⟨[0,1,1,8],v13,[(vec11,5),(vec6,3),(vec3,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c14 : CheckedTail := ⟨t14,by decide +kernel⟩
private def t15 : PairTail := ⟨[0,0,2,8],v12,[(vec6,5),(vec16,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c15 : CheckedTail := ⟨t15,by decide +kernel⟩
private def t16 : PairTail := ⟨[1,0,2,7],v14,[(vec23,5),(vec10,2),(vec15,2),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c16 : CheckedTail := ⟨t16,by decide +kernel⟩
private def t17 : PairTail := ⟨[0,0,2,8],v7,[(vec10,5),(vec17,3),(vec7,2)]⟩
set_option maxHeartbeats 0 in
private def c17 : CheckedTail := ⟨t17,by decide +kernel⟩
private def t18 : PairTail := ⟨[1,0,4,7],v10,[(vec17,3),(vec6,3),(vec22,4),(vec10,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c18 : CheckedTail := ⟨t18,by decide +kernel⟩
private def t19 : PairTail := ⟨[0,1,2,7],v6,[(vec6,4),(vec16,3),(vec25,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c19 : CheckedTail := ⟨t19,by decide +kernel⟩
private def t20 : PairTail := ⟨[0,0,3,7],v13,[(vec10,5),(vec7,3),(vec23,2)]⟩
set_option maxHeartbeats 0 in
private def c20 : CheckedTail := ⟨t20,by decide +kernel⟩
private def t21 : PairTail := ⟨[0,0,4,6],v14,[(vec23,5),(vec15,4),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c21 : CheckedTail := ⟨t21,by decide +kernel⟩
private def t22 : PairTail := ⟨[0,0,4,6],v7,[(vec10,5),(vec18,3),(vec22,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c22 : CheckedTail := ⟨t22,by decide +kernel⟩
private def t23 : PairTail := ⟨[2,0,4,6],v6,[(vec10,4),(vec22,4),(vec17,2),(vec9,2)]⟩
set_option maxHeartbeats 0 in
private def c23 : CheckedTail := ⟨t23,by decide +kernel⟩
private def t24 : PairTail := ⟨[0,0,4,6],v8,[(vec6,5),(vec22,4),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c24 : CheckedTail := ⟨t24,by decide +kernel⟩
private def t25 : PairTail := ⟨[0,1,3,6],v11,[(vec16,5),(vec3,3),(vec13,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c25 : CheckedTail := ⟨t25,by decide +kernel⟩
private def t26 : PairTail := ⟨[0,0,3,7],v12,[(vec6,5),(vec22,3),(vec17,2)]⟩
set_option maxHeartbeats 0 in
private def c26 : CheckedTail := ⟨t26,by decide +kernel⟩
private def t27 : PairTail := ⟨[0,1,4,5],v14,[(vec23,5),(vec15,4),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c27 : CheckedTail := ⟨t27,by decide +kernel⟩
private def t28 : PairTail := ⟨[1,0,4,5],v9,[(vec16,5),(vec3,4),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c28 : CheckedTail := ⟨t28,by decide +kernel⟩
private def t29 : PairTail := ⟨[1,1,5,5],v13,[(vec16,3),(vec3,5),(vec11,2),(vec13,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c29 : CheckedTail := ⟨t29,by decide +kernel⟩
private def t30 : PairTail := ⟨[0,0,4,6],v11,[(vec16,5),(vec3,3),(vec6,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c30 : CheckedTail := ⟨t30,by decide +kernel⟩
private def t31 : PairTail := ⟨[0,1,4,5],v12,[(vec6,5),(vec22,3),(vec4,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c31 : CheckedTail := ⟨t31,by decide +kernel⟩
private def t32 : PairTail := ⟨[0,0,6,4],v14,[(vec3,6),(vec24,3),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c32 : CheckedTail := ⟨t32,by decide +kernel⟩
private def t33 : PairTail := ⟨[0,1,5,4],v7,[(vec10,4),(vec18,3),(vec22,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c33 : CheckedTail := ⟨t33,by decide +kernel⟩
private def t34 : PairTail := ⟨[0,1,5,4],v9,[(vec15,5),(vec11,4),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c34 : CheckedTail := ⟨t34,by decide +kernel⟩
private def t35 : PairTail := ⟨[0,0,6,4],v10,[(vec15,5),(vec11,3),(vec22,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c35 : CheckedTail := ⟨t35,by decide +kernel⟩
private def t36 : PairTail := ⟨[1,0,7,4],v6,[(vec22,4),(vec6,4),(vec12,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c36 : CheckedTail := ⟨t36,by decide +kernel⟩
private def t37 : PairTail := ⟨[1,0,5,4],v8,[(vec7,5),(vec10,3),(vec17,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c37 : CheckedTail := ⟨t37,by decide +kernel⟩
private def t38 : PairTail := ⟨[1,0,5,4],v11,[(vec15,5),(vec11,4),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c38 : CheckedTail := ⟨t38,by decide +kernel⟩
private def t39 : PairTail := ⟨[0,0,6,4],v12,[(vec7,5),(vec10,3),(vec3,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c39 : CheckedTail := ⟨t39,by decide +kernel⟩
private def t40 : PairTail := ⟨[0,0,7,3],v7,[(vec3,4),(vec25,3),(vec16,3)]⟩
set_option maxHeartbeats 0 in
private def c40 : CheckedTail := ⟨t40,by decide +kernel⟩
private def t41 : PairTail := ⟨[0,0,6,4],v9,[(vec15,5),(vec23,2),(vec11,2),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c41 : CheckedTail := ⟨t41,by decide +kernel⟩
private def t42 : PairTail := ⟨[0,1,6,3],v10,[(vec15,5),(vec11,3),(vec22,1),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c42 : CheckedTail := ⟨t42,by decide +kernel⟩
private def t43 : PairTail := ⟨[1,0,8,3],v13,[(vec25,3),(vec17,3),(vec7,3),(vec3,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c43 : CheckedTail := ⟨t43,by decide +kernel⟩
private def t44 : PairTail := ⟨[1,0,8,3],v8,[(vec18,4),(vec11,3),(vec22,1),(vec3,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c44 : CheckedTail := ⟨t44,by decide +kernel⟩
private def t45 : PairTail := ⟨[0,0,7,3],v11,[(vec15,5),(vec7,2),(vec11,2),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c45 : CheckedTail := ⟨t45,by decide +kernel⟩
private def t46 : PairTail := ⟨[0,1,7,2],v14,[(vec3,6),(vec24,2),(vec22,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c46 : CheckedTail := ⟨t46,by decide +kernel⟩
private def t47 : PairTail := ⟨[0,1,7,2],v7,[(vec12,4),(vec15,3),(vec24,2),(vec1,1)]⟩
set_option maxHeartbeats 0 in
private def c47 : CheckedTail := ⟨t47,by decide +kernel⟩
private def t48 : PairTail := ⟨[0,1,7,2],v9,[(vec15,5),(vec7,2),(vec4,1),(vec11,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c48 : CheckedTail := ⟨t48,by decide +kernel⟩
private def t49 : PairTail := ⟨[0,1,7,2],v10,[(vec15,5),(vec7,2),(vec4,1),(vec23,1),(vec11,1)]⟩
set_option maxHeartbeats 0 in
private def c49 : CheckedTail := ⟨t49,by decide +kernel⟩
private def t50 : PairTail := ⟨[0,1,7,2],v11,[(vec15,5),(vec22,2),(vec11,2),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c50 : CheckedTail := ⟨t50,by decide +kernel⟩
private def t51 : PairTail := ⟨[0,1,7,2],v12,[(vec7,5),(vec10,2),(vec3,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c51 : CheckedTail := ⟨t51,by decide +kernel⟩
private def t52 : PairTail := ⟨[0,1,8,1],v14,[(vec3,6),(vec22,2),(vec19,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c52 : CheckedTail := ⟨t52,by decide +kernel⟩
private def t53 : PairTail := ⟨[0,1,8,1],v7,[(vec3,4),(vec25,3),(vec19,1),(vec7,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c53 : CheckedTail := ⟨t53,by decide +kernel⟩
private def t54 : PairTail := ⟨[0,0,8,2],v9,[(vec15,5),(vec7,3),(vec23,2)]⟩
set_option maxHeartbeats 0 in
private def c54 : CheckedTail := ⟨t54,by decide +kernel⟩
private def t55 : PairTail := ⟨[3,0,8,1],v10,[(vec15,5),(vec22,3),(vec11,1),(vec5,1),(vec14,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c55 : CheckedTail := ⟨t55,by decide +kernel⟩
private def t56 : PairTail := ⟨[1,0,8,1],v6,[(vec7,4),(vec15,3),(vec3,1),(vec23,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c56 : CheckedTail := ⟨t56,by decide +kernel⟩
private def t57 : PairTail := ⟨[2,0,8,1],v11,[(vec22,2),(vec6,1),(vec15,4),(vec12,2),(vec2,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c57 : CheckedTail := ⟨t57,by decide +kernel⟩
private def t58 : PairTail := ⟨[1,0,8,1],v12,[(vec7,5),(vec15,3),(vec23,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c58 : CheckedTail := ⟨t58,by decide +kernel⟩
private def t59 : PairTail := ⟨[1,0,10,0],v14,[(vec15,4),(vec12,3),(vec22,3),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c59 : CheckedTail := ⟨t59,by decide +kernel⟩
private def t60 : PairTail := ⟨[2,0,10,0],v7,[(vec3,4),(vec7,3),(vec25,3),(vec20,2)]⟩
set_option maxHeartbeats 0 in
private def c60 : CheckedTail := ⟨t60,by decide +kernel⟩
private def t61 : PairTail := ⟨[2,1,9,0],v9,[(vec3,4),(vec18,3),(vec1,1),(vec22,2),(vec14,2)]⟩
set_option maxHeartbeats 0 in
private def c61 : CheckedTail := ⟨t61,by decide +kernel⟩
private def t62 : PairTail := ⟨[3,0,9,0],v10,[(vec0,3),(vec18,3),(vec22,4),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c62 : CheckedTail := ⟨t62,by decide +kernel⟩
private def t63 : PairTail := ⟨[3,0,9,0],v6,[(vec7,4),(vec12,3),(vec15,2),(vec27,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c63 : CheckedTail := ⟨t63,by decide +kernel⟩
private def t64 : PairTail := ⟨[1,0,11,0],v13,[(vec15,3),(vec7,3),(vec12,5),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c64 : CheckedTail := ⟨t64,by decide +kernel⟩
private def t65 : PairTail := ⟨[1,1,10,0],v8,[(vec22,4),(vec15,4),(vec12,1),(vec7,1),(vec8,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c65 : CheckedTail := ⟨t65,by decide +kernel⟩
private def t66 : PairTail := ⟨[3,0,9,0],v11,[(vec7,4),(vec3,3),(vec20,3),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c66 : CheckedTail := ⟨t66,by decide +kernel⟩
private def t67 : PairTail := ⟨[4,0,9,0],v12,[(vec3,4),(vec7,5),(vec27,1),(vec20,2),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c67 : CheckedTail := ⟨t67,by decide +kernel⟩
private def t68 : PairTail := ⟨[2,2,0,8],v6,[(vec17,2),(vec6,4),(vec4,2),(vec27,2),(vec11,2)]⟩
set_option maxHeartbeats 0 in
private def c68 : CheckedTail := ⟨t68,by decide +kernel⟩
private def t69 : PairTail := ⟨[0,2,0,8],v8,[(vec6,5),(vec11,3),(vec26,2)]⟩
set_option maxHeartbeats 0 in
private def c69 : CheckedTail := ⟨t69,by decide +kernel⟩
private def t70 : PairTail := ⟨[1,2,0,9],v11,[(vec16,5),(vec10,4),(vec27,1),(vec8,2)]⟩
set_option maxHeartbeats 0 in
private def c70 : CheckedTail := ⟨t70,by decide +kernel⟩
private def t71 : PairTail := ⟨[0,2,1,7],v9,[(vec16,5),(vec21,2),(vec10,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c71 : CheckedTail := ⟨t71,by decide +kernel⟩
private def t72 : PairTail := ⟨[0,1,2,7],v10,[(vec16,5),(vec3,2),(vec24,1),(vec13,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c72 : CheckedTail := ⟨t72,by decide +kernel⟩
private def t73 : PairTail := ⟨[0,1,2,7],v8,[(vec6,5),(vec11,2),(vec22,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c73 : CheckedTail := ⟨t73,by decide +kernel⟩
private def t74 : PairTail := ⟨[1,1,1,7],v11,[(vec16,5),(vec6,2),(vec13,1),(vec25,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c74 : CheckedTail := ⟨t74,by decide +kernel⟩
private def t75 : PairTail := ⟨[0,2,1,7],v12,[(vec6,5),(vec11,2),(vec22,1),(vec26,1),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c75 : CheckedTail := ⟨t75,by decide +kernel⟩
private def t76 : PairTail := ⟨[0,2,2,6],v14,[(vec23,5),(vec1,2),(vec18,1),(vec15,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c76 : CheckedTail := ⟨t76,by decide +kernel⟩
private def t77 : PairTail := ⟨[1,3,2,6],v7,[(vec8,3),(vec10,5),(vec22,2),(vec16,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c77 : CheckedTail := ⟨t77,by decide +kernel⟩
private def t78 : PairTail := ⟨[1,1,2,6],v9,[(vec16,5),(vec3,2),(vec10,1),(vec13,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c78 : CheckedTail := ⟨t78,by decide +kernel⟩
private def t79 : PairTail := ⟨[1,1,2,6],v13,[(vec11,5),(vec3,2),(vec5,1),(vec6,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c79 : CheckedTail := ⟨t79,by decide +kernel⟩
private def t80 : PairTail := ⟨[0,2,2,6],v12,[(vec6,5),(vec22,2),(vec19,2),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c80 : CheckedTail := ⟨t80,by decide +kernel⟩
private def t81 : PairTail := ⟨[0,2,3,5],v7,[(vec10,5),(vec8,1),(vec18,2),(vec22,1),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c81 : CheckedTail := ⟨t81,by decide +kernel⟩
private def t82 : PairTail := ⟨[0,2,3,5],v9,[(vec16,5),(vec3,3),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c82 : CheckedTail := ⟨t82,by decide +kernel⟩
private def t83 : PairTail := ⟨[0,1,4,5],v10,[(vec16,5),(vec3,3),(vec25,1),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c83 : CheckedTail := ⟨t83,by decide +kernel⟩
private def t84 : PairTail := ⟨[1,1,3,5],v6,[(vec10,4),(vec22,3),(vec8,1),(vec17,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c84 : CheckedTail := ⟨t84,by decide +kernel⟩
private def t85 : PairTail := ⟨[1,3,3,5],v13,[(vec22,3),(vec10,5),(vec8,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c85 : CheckedTail := ⟨t85,by decide +kernel⟩
private def t86 : PairTail := ⟨[0,2,3,5],v8,[(vec6,5),(vec22,3),(vec19,2)]⟩
set_option maxHeartbeats 0 in
private def c86 : CheckedTail := ⟨t86,by decide +kernel⟩
private def t87 : PairTail := ⟨[0,1,5,4],v6,[(vec11,4),(vec3,4),(vec18,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c87 : CheckedTail := ⟨t87,by decide +kernel⟩
private def t88 : PairTail := ⟨[0,2,4,4],v8,[(vec15,4),(vec24,4),(vec4,2)]⟩
set_option maxHeartbeats 0 in
private def c88 : CheckedTail := ⟨t88,by decide +kernel⟩
private def t89 : PairTail := ⟨[0,2,4,4],v11,[(vec6,4),(vec22,3),(vec15,1),(vec19,2)]⟩
set_option maxHeartbeats 0 in
private def c89 : CheckedTail := ⟨t89,by decide +kernel⟩
private def t90 : PairTail := ⟨[0,1,5,3],v14,[(vec3,5),(vec24,3),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c90 : CheckedTail := ⟨t90,by decide +kernel⟩
private def t91 : PairTail := ⟨[1,3,5,3],v13,[(vec3,5),(vec16,3),(vec13,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c91 : CheckedTail := ⟨t91,by decide +kernel⟩
private def t92 : PairTail := ⟨[1,1,5,3],v8,[(vec7,5),(vec10,3),(vec26,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c92 : CheckedTail := ⟨t92,by decide +kernel⟩
private def t93 : PairTail := ⟨[0,2,5,3],v11,[(vec15,5),(vec11,3),(vec8,2)]⟩
set_option maxHeartbeats 0 in
private def c93 : CheckedTail := ⟨t93,by decide +kernel⟩
private def t94 : PairTail := ⟨[1,1,5,3],v12,[(vec7,5),(vec10,3),(vec26,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c94 : CheckedTail := ⟨t94,by decide +kernel⟩
private def t95 : PairTail := ⟨[0,2,6,2],v6,[(vec22,4),(vec15,2),(vec10,2),(vec8,2)]⟩
set_option maxHeartbeats 0 in
private def c95 : CheckedTail := ⟨t95,by decide +kernel⟩
private def t96 : PairTail := ⟨[0,1,6,3],v13,[(vec12,5),(vec6,3),(vec1,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c96 : CheckedTail := ⟨t96,by decide +kernel⟩
private def t97 : PairTail := ⟨[0,1,7,2],v8,[(vec7,5),(vec10,2),(vec15,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c97 : CheckedTail := ⟨t97,by decide +kernel⟩
private def t98 : PairTail := ⟨[0,1,7,1],v6,[(vec22,4),(vec15,3),(vec10,1),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c98 : CheckedTail := ⟨t98,by decide +kernel⟩
private def t99 : PairTail := ⟨[1,1,7,1],v13,[(vec3,5),(vec25,2),(vec2,1),(vec13,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c99 : CheckedTail := ⟨t99,by decide +kernel⟩
private def t100 : PairTail := ⟨[0,3,7,1],v8,[(vec7,5),(vec26,3),(vec15,1),(vec3,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c100 : CheckedTail := ⟨t100,by decide +kernel⟩
private def t101 : PairTail := ⟨[1,3,8,0],v9,[(vec22,3),(vec13,2),(vec15,5),(vec4,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c101 : CheckedTail := ⟨t101,by decide +kernel⟩
private def t102 : PairTail := ⟨[1,1,8,0],v10,[(vec15,5),(vec22,3),(vec13,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c102 : CheckedTail := ⟨t102,by decide +kernel⟩
private def t103 : PairTail := ⟨[1,3,8,0],v6,[(vec3,4),(vec22,4),(vec13,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c103 : CheckedTail := ⟨t103,by decide +kernel⟩
private def t104 : PairTail := ⟨[1,3,8,0],v13,[(vec12,5),(vec7,3),(vec21,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c104 : CheckedTail := ⟨t104,by decide +kernel⟩
private def t105 : PairTail := ⟨[1,1,8,0],v11,[(vec15,5),(vec22,3),(vec13,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c105 : CheckedTail := ⟨t105,by decide +kernel⟩
private def t106 : PairTail := ⟨[0,2,8,0],v12,[(vec7,5),(vec3,3),(vec26,2)]⟩
set_option maxHeartbeats 0 in
private def c106 : CheckedTail := ⟨t106,by decide +kernel⟩
private def t107 : PairTail := ⟨[0,3,0,7],v14,[(vec23,5),(vec1,2),(vec6,2),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c107 : CheckedTail := ⟨t107,by decide +kernel⟩
private def t108 : PairTail := ⟨[2,3,0,7],v7,[(vec10,5),(vec20,2),(vec24,2),(vec4,3)]⟩
set_option maxHeartbeats 0 in
private def c108 : CheckedTail := ⟨t108,by decide +kernel⟩
private def t109 : PairTail := ⟨[1,2,0,8],v10,[(vec13,2),(vec11,2),(vec23,2),(vec16,3),(vec6,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c109 : CheckedTail := ⟨t109,by decide +kernel⟩
private def t110 : PairTail := ⟨[3,2,0,8],v13,[(vec10,5),(vec17,3),(vec9,1),(vec4,2),(vec2,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c110 : CheckedTail := ⟨t110,by decide +kernel⟩
private def t111 : PairTail := ⟨[0,3,1,6],v10,[(vec16,5),(vec21,3),(vec10,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c111 : CheckedTail := ⟨t111,by decide +kernel⟩
private def t112 : PairTail := ⟨[1,2,1,6],v6,[(vec10,4),(vec16,2),(vec8,2),(vec22,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c112 : CheckedTail := ⟨t112,by decide +kernel⟩
private def t113 : PairTail := ⟨[0,2,1,6],v13,[(vec11,5),(vec21,2),(vec23,1),(vec3,1)]⟩
set_option maxHeartbeats 0 in
private def c113 : CheckedTail := ⟨t113,by decide +kernel⟩
private def t114 : PairTail := ⟨[0,3,1,6],v8,[(vec6,5),(vec4,3),(vec16,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c114 : CheckedTail := ⟨t114,by decide +kernel⟩
private def t115 : PairTail := ⟨[0,3,1,6],v11,[(vec16,5),(vec21,3),(vec6,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c115 : CheckedTail := ⟨t115,by decide +kernel⟩
private def t116 : PairTail := ⟨[1,3,2,5],v14,[(vec18,1),(vec24,2),(vec4,3),(vec25,1),(vec10,3),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c116 : CheckedTail := ⟨t116,by decide +kernel⟩
private def t117 : PairTail := ⟨[0,3,2,5],v10,[(vec16,5),(vec21,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c117 : CheckedTail := ⟨t117,by decide +kernel⟩
private def t118 : PairTail := ⟨[1,2,2,5],v6,[(vec11,4),(vec15,2),(vec21,2),(vec23,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c118 : CheckedTail := ⟨t118,by decide +kernel⟩
private def t119 : PairTail := ⟨[0,3,2,5],v11,[(vec16,5),(vec21,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c119 : CheckedTail := ⟨t119,by decide +kernel⟩
private def t120 : PairTail := ⟨[0,2,3,5],v14,[(vec23,5),(vec15,3),(vec13,1),(vec1,1)]⟩
set_option maxHeartbeats 0 in
private def c120 : CheckedTail := ⟨t120,by decide +kernel⟩
private def t121 : PairTail := ⟨[0,3,3,4],v10,[(vec11,4),(vec3,3),(vec26,3)]⟩
set_option maxHeartbeats 0 in
private def c121 : CheckedTail := ⟨t121,by decide +kernel⟩
private def t122 : PairTail := ⟨[0,3,3,4],v6,[(vec10,4),(vec7,3),(vec26,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c122 : CheckedTail := ⟨t122,by decide +kernel⟩
private def t123 : PairTail := ⟨[0,2,3,5],v12,[(vec6,5),(vec22,3),(vec19,2)]⟩
set_option maxHeartbeats 0 in
private def c123 : CheckedTail := ⟨t123,by decide +kernel⟩
private def t124 : PairTail := ⟨[0,3,4,3],v14,[(vec15,4),(vec4,3),(vec24,3)]⟩
set_option maxHeartbeats 0 in
private def c124 : CheckedTail := ⟨t124,by decide +kernel⟩
private def t125 : PairTail := ⟨[1,2,4,3],v7,[(vec3,4),(vec11,3),(vec26,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c125 : CheckedTail := ⟨t125,by decide +kernel⟩
private def t126 : PairTail := ⟨[1,3,4,3],v9,[(vec6,3),(vec12,1),(vec22,3),(vec19,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c126 : CheckedTail := ⟨t126,by decide +kernel⟩
private def t127 : PairTail := ⟨[0,2,4,4],v10,[(vec11,4),(vec3,3),(vec26,2),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c127 : CheckedTail := ⟨t127,by decide +kernel⟩
private def t128 : PairTail := ⟨[1,2,4,3],v6,[(vec7,4),(vec10,3),(vec26,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c128 : CheckedTail := ⟨t128,by decide +kernel⟩
private def t129 : PairTail := ⟨[1,4,4,3],v13,[(vec16,3),(vec27,1),(vec13,3),(vec1,1),(vec3,4)]⟩
set_option maxHeartbeats 0 in
private def c129 : CheckedTail := ⟨t129,by decide +kernel⟩
private def t130 : PairTail := ⟨[0,3,4,3],v8,[(vec15,4),(vec4,3),(vec24,3)]⟩
set_option maxHeartbeats 0 in
private def c130 : CheckedTail := ⟨t130,by decide +kernel⟩
private def t131 : PairTail := ⟨[1,2,4,3],v12,[(vec15,4),(vec11,3),(vec8,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c131 : CheckedTail := ⟨t131,by decide +kernel⟩
private def t132 : PairTail := ⟨[0,2,6,2],v14,[(vec3,6),(vec26,2),(vec11,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c132 : CheckedTail := ⟨t132,by decide +kernel⟩
private def t133 : PairTail := ⟨[0,3,5,2],v7,[(vec3,4),(vec13,3),(vec11,1),(vec22,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c133 : CheckedTail := ⟨t133,by decide +kernel⟩
private def t134 : PairTail := ⟨[0,2,6,2],v9,[(vec15,5),(vec4,2),(vec12,1),(vec11,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c134 : CheckedTail := ⟨t134,by decide +kernel⟩
private def t135 : PairTail := ⟨[0,3,5,2],v10,[(vec15,5),(vec4,3),(vec24,2)]⟩
set_option maxHeartbeats 0 in
private def c135 : CheckedTail := ⟨t135,by decide +kernel⟩
private def t136 : PairTail := ⟨[1,2,5,2],v8,[(vec7,5),(vec10,2),(vec26,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c136 : CheckedTail := ⟨t136,by decide +kernel⟩
private def t137 : PairTail := ⟨[1,2,5,2],v12,[(vec7,5),(vec21,2),(vec17,2),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c137 : CheckedTail := ⟨t137,by decide +kernel⟩
private def t138 : PairTail := ⟨[0,3,6,1],v7,[(vec3,4),(vec13,3),(vec22,2),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c138 : CheckedTail := ⟨t138,by decide +kernel⟩
private def t139 : PairTail := ⟨[0,2,6,1],v10,[(vec15,5),(vec4,2),(vec25,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c139 : CheckedTail := ⟨t139,by decide +kernel⟩
private def t140 : PairTail := ⟨[1,2,6,1],v13,[(vec12,5),(vec1,2),(vec15,1),(vec24,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c140 : CheckedTail := ⟨t140,by decide +kernel⟩
private def t141 : PairTail := ⟨[0,3,6,1],v11,[(vec15,5),(vec4,3),(vec7,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c141 : CheckedTail := ⟨t141,by decide +kernel⟩
private def t142 : PairTail := ⟨[0,3,6,1],v12,[(vec7,5),(vec21,3),(vec17,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c142 : CheckedTail := ⟨t142,by decide +kernel⟩
private def t143 : PairTail := ⟨[1,2,8,0],v14,[(vec14,1),(vec3,6),(vec18,1),(vec26,2),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c143 : CheckedTail := ⟨t143,by decide +kernel⟩
private def t144 : PairTail := ⟨[1,4,7,0],v7,[(vec18,3),(vec12,4),(vec1,4),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c144 : CheckedTail := ⟨t144,by decide +kernel⟩
private def t145 : PairTail := ⟨[0,3,7,0],v10,[(vec15,5),(vec4,3),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c145 : CheckedTail := ⟨t145,by decide +kernel⟩
private def t146 : PairTail := ⟨[2,2,7,0],v11,[(vec15,5),(vec13,1),(vec22,2),(vec9,1),(vec4,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c146 : CheckedTail := ⟨t146,by decide +kernel⟩
private def t147 : PairTail := ⟨[0,3,0,7],v9,[(vec16,5),(vec21,2),(vec10,2),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c147 : CheckedTail := ⟨t147,by decide +kernel⟩
private def t148 : PairTail := ⟨[0,3,0,7],v6,[(vec11,4),(vec21,3),(vec17,2),(vec6,1)]⟩
set_option maxHeartbeats 0 in
private def c148 : CheckedTail := ⟨t148,by decide +kernel⟩
private def t149 : PairTail := ⟨[1,3,0,6],v13,[(vec11,5),(vec21,3),(vec5,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c149 : CheckedTail := ⟨t149,by decide +kernel⟩
private def t150 : PairTail := ⟨[0,3,0,7],v12,[(vec6,5),(vec11,2),(vec4,2),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c150 : CheckedTail := ⟨t150,by decide +kernel⟩
private def t151 : PairTail := ⟨[1,5,1,5],v9,[(vec17,4),(vec1,5),(vec24,1),(vec25,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c151 : CheckedTail := ⟨t151,by decide +kernel⟩
private def t152 : PairTail := ⟨[0,4,1,5],v6,[(vec1,4),(vec24,3),(vec17,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c152 : CheckedTail := ⟨t152,by decide +kernel⟩
private def t153 : PairTail := ⟨[0,3,2,5],v12,[(vec6,5),(vec22,2),(vec19,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c153 : CheckedTail := ⟨t153,by decide +kernel⟩
private def t154 : PairTail := ⟨[0,3,2,5],v9,[(vec16,5),(vec21,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c154 : CheckedTail := ⟨t154,by decide +kernel⟩
private def t155 : PairTail := ⟨[0,3,2,5],v8,[(vec6,5),(vec4,3),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c155 : CheckedTail := ⟨t155,by decide +kernel⟩
private def t156 : PairTail := ⟨[0,4,3,3],v14,[(vec1,4),(vec12,3),(vec24,3)]⟩
set_option maxHeartbeats 0 in
private def c156 : CheckedTail := ⟨t156,by decide +kernel⟩
private def t157 : PairTail := ⟨[1,3,3,3],v7,[(vec10,3),(vec18,3),(vec4,3),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c157 : CheckedTail := ⟨t157,by decide +kernel⟩
private def t158 : PairTail := ⟨[0,4,3,3],v11,[(vec19,4),(vec22,3),(vec6,3)]⟩
set_option maxHeartbeats 0 in
private def c158 : CheckedTail := ⟨t158,by decide +kernel⟩
private def t159 : PairTail := ⟨[1,3,3,3],v12,[(vec11,3),(vec21,3),(vec18,3),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c159 : CheckedTail := ⟨t159,by decide +kernel⟩
private def t160 : PairTail := ⟨[0,4,4,2],v6,[(vec1,4),(vec12,3),(vec18,1),(vec24,2)]⟩
set_option maxHeartbeats 0 in
private def c160 : CheckedTail := ⟨t160,by decide +kernel⟩
private def t161 : PairTail := ⟨[2,3,4,2],v11,[(vec7,2),(vec18,2),(vec11,2),(vec21,3),(vec5,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c161 : CheckedTail := ⟨t161,by decide +kernel⟩
private def t162 : PairTail := ⟨[1,4,4,2],v12,[(vec18,4),(vec1,4),(vec23,2),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c162 : CheckedTail := ⟨t162,by decide +kernel⟩
private def t163 : PairTail := ⟨[1,3,5,1],v14,[(vec3,5),(vec26,3),(vec11,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c163 : CheckedTail := ⟨t163,by decide +kernel⟩
private def t164 : PairTail := ⟨[0,4,5,1],v9,[(vec15,5),(vec4,4),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c164 : CheckedTail := ⟨t164,by decide +kernel⟩
private def t165 : PairTail := ⟨[2,4,5,1],v6,[(vec12,3),(vec18,2),(vec11,1),(vec1,4),(vec27,2)]⟩
set_option maxHeartbeats 0 in
private def c165 : CheckedTail := ⟨t165,by decide +kernel⟩
private def t166 : PairTail := ⟨[1,4,6,0],v14,[(vec25,3),(vec1,4),(vec3,2),(vec18,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c166 : CheckedTail := ⟨t166,by decide +kernel⟩
private def t167 : PairTail := ⟨[1,5,6,0],v10,[(vec19,4),(vec15,1),(vec22,4),(vec8,1),(vec3,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c167 : CheckedTail := ⟨t167,by decide +kernel⟩
private def t168 : PairTail := ⟨[1,5,6,0],v11,[(vec1,5),(vec25,2),(vec18,4),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c168 : CheckedTail := ⟨t168,by decide +kernel⟩
private def t169 : PairTail := ⟨[1,5,0,5],v14,[(vec23,5),(vec9,1),(vec1,4),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c169 : CheckedTail := ⟨t169,by decide +kernel⟩
private def t170 : PairTail := ⟨[0,4,1,5],v7,[(vec10,5),(vec4,3),(vec18,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c170 : CheckedTail := ⟨t170,by decide +kernel⟩
private def t171 : PairTail := ⟨[0,5,0,5],v10,[(vec16,5),(vec21,4),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c171 : CheckedTail := ⟨t171,by decide +kernel⟩
private def t172 : PairTail := ⟨[1,6,0,5],v13,[(vec4,5),(vec10,5),(vec26,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c172 : CheckedTail := ⟨t172,by decide +kernel⟩
private def t173 : PairTail := ⟨[0,5,0,5],v8,[(vec6,5),(vec4,3),(vec26,2)]⟩
set_option maxHeartbeats 0 in
private def c173 : CheckedTail := ⟨t173,by decide +kernel⟩
private def t174 : PairTail := ⟨[1,5,0,5],v11,[(vec16,5),(vec21,3),(vec13,1),(vec8,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c174 : CheckedTail := ⟨t174,by decide +kernel⟩
private def t175 : PairTail := ⟨[2,4,0,5],v12,[(vec11,3),(vec8,2),(vec1,2),(vec17,1),(vec24,1),(vec20,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c175 : CheckedTail := ⟨t175,by decide +kernel⟩
private def t176 : PairTail := ⟨[1,4,1,4],v14,[(vec10,4),(vec8,3),(vec21,1),(vec22,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c176 : CheckedTail := ⟨t176,by decide +kernel⟩
private def t177 : PairTail := ⟨[0,5,1,4],v10,[(vec1,5),(vec17,3),(vec25,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c177 : CheckedTail := ⟨t177,by decide +kernel⟩
private def t178 : PairTail := ⟨[0,4,1,5],v13,[(vec10,5),(vec4,4),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c178 : CheckedTail := ⟨t178,by decide +kernel⟩
private def t179 : PairTail := ⟨[0,4,1,4],v8,[(vec24,4),(vec1,4),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c179 : CheckedTail := ⟨t179,by decide +kernel⟩
private def t180 : PairTail := ⟨[0,5,1,4],v11,[(vec1,5),(vec17,3),(vec18,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c180 : CheckedTail := ⟨t180,by decide +kernel⟩
private def t181 : PairTail := ⟨[0,5,1,4],v12,[(vec1,5),(vec24,3),(vec17,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c181 : CheckedTail := ⟨t181,by decide +kernel⟩
private def t182 : PairTail := ⟨[0,5,2,3],v7,[(vec19,4),(vec6,3),(vec22,2),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c182 : CheckedTail := ⟨t182,by decide +kernel⟩
private def t183 : PairTail := ⟨[0,4,3,3],v9,[(vec19,4),(vec22,3),(vec6,3)]⟩
set_option maxHeartbeats 0 in
private def c183 : CheckedTail := ⟨t183,by decide +kernel⟩
private def t184 : PairTail := ⟨[0,4,3,3],v10,[(vec26,4),(vec7,3),(vec10,3)]⟩
set_option maxHeartbeats 0 in
private def c184 : CheckedTail := ⟨t184,by decide +kernel⟩
private def t185 : PairTail := ⟨[0,5,2,3],v6,[(vec1,5),(vec24,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c185 : CheckedTail := ⟨t185,by decide +kernel⟩
private def t186 : PairTail := ⟨[0,5,2,3],v8,[(vec1,5),(vec24,3),(vec18,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c186 : CheckedTail := ⟨t186,by decide +kernel⟩
private def t187 : PairTail := ⟨[0,5,2,3],v12,[(vec1,5),(vec24,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c187 : CheckedTail := ⟨t187,by decide +kernel⟩
private def t188 : PairTail := ⟨[0,4,4,2],v7,[(vec12,4),(vec1,4),(vec24,2)]⟩
set_option maxHeartbeats 0 in
private def c188 : CheckedTail := ⟨t188,by decide +kernel⟩
private def t189 : PairTail := ⟨[0,4,4,2],v8,[(vec21,4),(vec7,4),(vec17,2)]⟩
set_option maxHeartbeats 0 in
private def c189 : CheckedTail := ⟨t189,by decide +kernel⟩
private def t190 : PairTail := ⟨[0,4,4,1],v14,[(vec1,4),(vec12,3),(vec23,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c190 : CheckedTail := ⟨t190,by decide +kernel⟩
private def t191 : PairTail := ⟨[0,5,4,1],v10,[(vec1,5),(vec18,3),(vec25,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c191 : CheckedTail := ⟨t191,by decide +kernel⟩
private def t192 : PairTail := ⟨[0,5,4,1],v11,[(vec1,5),(vec18,4),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c192 : CheckedTail := ⟨t192,by decide +kernel⟩
private def t193 : PairTail := ⟨[0,5,5,0],v13,[(vec12,5),(vec1,5)]⟩
set_option maxHeartbeats 0 in
private def c193 : CheckedTail := ⟨t193,by decide +kernel⟩
private def t194 : PairTail := ⟨[0,4,6,0],v8,[(vec7,5),(vec21,4),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c194 : CheckedTail := ⟨t194,by decide +kernel⟩
private def t195 : PairTail := ⟨[1,5,5,0],v12,[(vec13,3),(vec3,4),(vec26,2),(vec7,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c195 : CheckedTail := ⟨t195,by decide +kernel⟩
private def t196 : PairTail := ⟨[1,6,0,4],v14,[(vec8,3),(vec10,4),(vec26,3),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c196 : CheckedTail := ⟨t196,by decide +kernel⟩
private def t197 : PairTail := ⟨[2,6,0,4],v7,[(vec21,3),(vec11,4),(vec8,3),(vec20,2)]⟩
set_option maxHeartbeats 0 in
private def c197 : CheckedTail := ⟨t197,by decide +kernel⟩
private def t198 : PairTail := ⟨[0,6,0,4],v6,[(vec1,5),(vec24,3),(vec17,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c198 : CheckedTail := ⟨t198,by decide +kernel⟩
private def t199 : PairTail := ⟨[1,7,0,4],v8,[(vec21,4),(vec8,3),(vec16,4),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c199 : CheckedTail := ⟨t199,by decide +kernel⟩
private def t200 : PairTail := ⟨[1,7,0,4],v12,[(vec14,1),(vec16,4),(vec21,3),(vec8,4)]⟩
set_option maxHeartbeats 0 in
private def c200 : CheckedTail := ⟨t200,by decide +kernel⟩
private def t201 : PairTail := ⟨[1,5,1,3],v14,[(vec21,5),(vec17,3),(vec7,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c201 : CheckedTail := ⟨t201,by decide +kernel⟩
private def t202 : PairTail := ⟨[0,6,1,3],v13,[(vec4,5),(vec6,3),(vec25,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c202 : CheckedTail := ⟨t202,by decide +kernel⟩
private def t203 : PairTail := ⟨[0,5,2,2],v14,[(vec21,5),(vec17,2),(vec12,1),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c203 : CheckedTail := ⟨t203,by decide +kernel⟩
private def t204 : PairTail := ⟨[0,6,2,2],v9,[(vec1,5),(vec18,2),(vec23,2),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c204 : CheckedTail := ⟨t204,by decide +kernel⟩
private def t205 : PairTail := ⟨[1,5,2,2],v10,[(vec1,5),(vec18,2),(vec23,2),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c205 : CheckedTail := ⟨t205,by decide +kernel⟩
private def t206 : PairTail := ⟨[0,5,3,2],v13,[(vec4,5),(vec25,3),(vec10,2)]⟩
set_option maxHeartbeats 0 in
private def c206 : CheckedTail := ⟨t206,by decide +kernel⟩
private def t207 : PairTail := ⟨[0,5,2,3],v11,[(vec1,5),(vec17,3),(vec25,2)]⟩
set_option maxHeartbeats 0 in
private def c207 : CheckedTail := ⟨t207,by decide +kernel⟩
private def t208 : PairTail := ⟨[0,5,3,1],v14,[(vec21,5),(vec12,3),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c208 : CheckedTail := ⟨t208,by decide +kernel⟩
private def t209 : PairTail := ⟨[1,5,3,1],v7,[(vec19,4),(vec3,3),(vec1,1),(vec24,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c209 : CheckedTail := ⟨t209,by decide +kernel⟩
private def t210 : PairTail := ⟨[0,5,3,2],v9,[(vec1,5),(vec18,3),(vec23,2)]⟩
set_option maxHeartbeats 0 in
private def c210 : CheckedTail := ⟨t210,by decide +kernel⟩
private def t211 : PairTail := ⟨[0,6,3,1],v10,[(vec1,5),(vec18,3),(vec19,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c211 : CheckedTail := ⟨t211,by decide +kernel⟩
private def t212 : PairTail := ⟨[0,6,3,1],v6,[(vec1,5),(vec12,3),(vec24,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c212 : CheckedTail := ⟨t212,by decide +kernel⟩
private def t213 : PairTail := ⟨[0,6,3,1],v8,[(vec1,5),(vec18,2),(vec26,1),(vec24,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c213 : CheckedTail := ⟨t213,by decide +kernel⟩
private def t214 : PairTail := ⟨[0,6,3,1],v11,[(vec1,5),(vec18,3),(vec19,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c214 : CheckedTail := ⟨t214,by decide +kernel⟩
private def t215 : PairTail := ⟨[0,6,3,1],v12,[(vec1,5),(vec18,3),(vec8,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c215 : CheckedTail := ⟨t215,by decide +kernel⟩
private def t216 : PairTail := ⟨[0,6,4,0],v14,[(vec21,6),(vec12,3),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c216 : CheckedTail := ⟨t216,by decide +kernel⟩
private def t217 : PairTail := ⟨[0,6,4,0],v7,[(vec3,4),(vec13,4),(vec26,2)]⟩
set_option maxHeartbeats 0 in
private def c217 : CheckedTail := ⟨t217,by decide +kernel⟩
private def t218 : PairTail := ⟨[2,5,5,0],v9,[(vec15,5),(vec4,4),(vec13,1),(vec14,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c218 : CheckedTail := ⟨t218,by decide +kernel⟩
private def t219 : PairTail := ⟨[0,5,5,0],v6,[(vec1,5),(vec12,3),(vec18,2)]⟩
set_option maxHeartbeats 0 in
private def c219 : CheckedTail := ⟨t219,by decide +kernel⟩
private def t220 : PairTail := ⟨[2,6,4,0],v13,[(vec8,3),(vec26,1),(vec3,2),(vec22,1),(vec1,2),(vec25,1),(vec14,2)]⟩
set_option maxHeartbeats 0 in
private def c220 : CheckedTail := ⟨t220,by decide +kernel⟩
private def t221 : PairTail := ⟨[2,6,4,0],v8,[(vec18,4),(vec21,4),(vec4,2),(vec14,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c221 : CheckedTail := ⟨t221,by decide +kernel⟩
private def t222 : PairTail := ⟨[0,6,1,3],v7,[(vec1,4),(vec17,3),(vec13,2),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c222 : CheckedTail := ⟨t222,by decide +kernel⟩
private def t223 : PairTail := ⟨[0,7,0,4],v9,[(vec19,4),(vec6,2),(vec1,3),(vec23,2)]⟩
set_option maxHeartbeats 0 in
private def c223 : CheckedTail := ⟨t223,by decide +kernel⟩
private def t224 : PairTail := ⟨[0,6,1,3],v10,[(vec1,5),(vec17,3),(vec25,1),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c224 : CheckedTail := ⟨t224,by decide +kernel⟩
private def t225 : PairTail := ⟨[1,8,0,3],v6,[(vec16,3),(vec21,4),(vec4,1),(vec8,2),(vec13,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c225 : CheckedTail := ⟨t225,by decide +kernel⟩
private def t226 : PairTail := ⟨[0,6,1,3],v11,[(vec1,5),(vec17,3),(vec13,1),(vec25,1)]⟩
set_option maxHeartbeats 0 in
private def c226 : CheckedTail := ⟨t226,by decide +kernel⟩
private def t227 : PairTail := ⟨[0,7,1,2],v14,[(vec26,3),(vec1,3),(vec13,1),(vec23,2),(vec3,1)]⟩
set_option maxHeartbeats 0 in
private def c227 : CheckedTail := ⟨t227,by decide +kernel⟩
private def t228 : PairTail := ⟨[0,7,1,2],v6,[(vec1,5),(vec19,2),(vec24,2),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c228 : CheckedTail := ⟨t228,by decide +kernel⟩
private def t229 : PairTail := ⟨[0,7,1,2],v8,[(vec1,5),(vec13,2),(vec23,2),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c229 : CheckedTail := ⟨t229,by decide +kernel⟩
private def t230 : PairTail := ⟨[1,7,1,2],v12,[(vec1,5),(vec18,1),(vec23,2),(vec13,2),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c230 : CheckedTail := ⟨t230,by decide +kernel⟩
private def t231 : PairTail := ⟨[1,6,2,1],v14,[(vec21,6),(vec12,2),(vec9,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c231 : CheckedTail := ⟨t231,by decide +kernel⟩
private def t232 : PairTail := ⟨[0,7,2,1],v7,[(vec19,4),(vec21,3),(vec6,1),(vec7,2)]⟩
set_option maxHeartbeats 0 in
private def c232 : CheckedTail := ⟨t232,by decide +kernel⟩
private def t233 : PairTail := ⟨[0,6,2,1],v13,[(vec4,5),(vec15,2),(vec19,1),(vec10,1)]⟩
set_option maxHeartbeats 0 in
private def c233 : CheckedTail := ⟨t233,by decide +kernel⟩
private def t234 : PairTail := ⟨[0,7,3,0],v9,[(vec1,5),(vec26,2),(vec18,1),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c234 : CheckedTail := ⟨t234,by decide +kernel⟩
private def t235 : PairTail := ⟨[1,9,0,2],v7,[(vec19,4),(vec1,4),(vec24,2),(vec8,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c235 : CheckedTail := ⟨t235,by decide +kernel⟩
private def t236 : PairTail := ⟨[0,7,0,3],v10,[(vec1,5),(vec17,3),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c236 : CheckedTail := ⟨t236,by decide +kernel⟩
private def t237 : PairTail := ⟨[0,7,0,3],v13,[(vec4,5),(vec6,3),(vec19,2)]⟩
set_option maxHeartbeats 0 in
private def c237 : CheckedTail := ⟨t237,by decide +kernel⟩
private def t238 : PairTail := ⟨[1,9,0,2],v11,[(vec24,2),(vec1,5),(vec19,4),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c238 : CheckedTail := ⟨t238,by decide +kernel⟩
private def t239 : PairTail := ⟨[0,7,2,1],v9,[(vec1,5),(vec26,2),(vec18,1),(vec17,1),(vec12,1)]⟩
set_option maxHeartbeats 0 in
private def c239 : CheckedTail := ⟨t239,by decide +kernel⟩
private def t240 : PairTail := ⟨[0,7,1,1],v10,[(vec1,5),(vec19,2),(vec25,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c240 : CheckedTail := ⟨t240,by decide +kernel⟩
private def t241 : PairTail := ⟨[0,8,1,1],v13,[(vec1,5),(vec13,3),(vec12,1),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c241 : CheckedTail := ⟨t241,by decide +kernel⟩
private def t242 : PairTail := ⟨[0,8,1,1],v11,[(vec1,5),(vec19,3),(vec18,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c242 : CheckedTail := ⟨t242,by decide +kernel⟩
private def t243 : PairTail := ⟨[0,8,1,1],v12,[(vec1,5),(vec13,3),(vec18,1),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c243 : CheckedTail := ⟨t243,by decide +kernel⟩
private def t244 : PairTail := ⟨[1,8,2,0],v14,[(vec1,4),(vec26,3),(vec13,1),(vec3,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c244 : CheckedTail := ⟨t244,by decide +kernel⟩
private def t245 : PairTail := ⟨[1,9,2,0],v7,[(vec13,4),(vec4,3),(vec26,2),(vec3,1),(vec15,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c245 : CheckedTail := ⟨t245,by decide +kernel⟩
private def t246 : PairTail := ⟨[0,8,2,0],v10,[(vec1,5),(vec26,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c246 : CheckedTail := ⟨t246,by decide +kernel⟩
private def t247 : PairTail := ⟨[0,7,2,0],v6,[(vec1,5),(vec26,2),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c247 : CheckedTail := ⟨t247,by decide +kernel⟩
private def t248 : PairTail := ⟨[0,7,2,0],v13,[(vec4,5),(vec15,2),(vec13,2)]⟩
set_option maxHeartbeats 0 in
private def c248 : CheckedTail := ⟨t248,by decide +kernel⟩
private def t249 : PairTail := ⟨[1,8,2,0],v8,[(vec7,1),(vec1,4),(vec26,3),(vec12,1),(vec13,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c249 : CheckedTail := ⟨t249,by decide +kernel⟩
private def t250 : PairTail := ⟨[1,7,4,0],v11,[(vec19,4),(vec21,3),(vec7,4),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c250 : CheckedTail := ⟨t250,by decide +kernel⟩
private def t251 : PairTail := ⟨[4,7,2,0],v12,[(vec21,3),(vec5,2),(vec19,2),(vec1,2),(vec18,2),(vec9,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c251 : CheckedTail := ⟨t251,by decide +kernel⟩
private def t252 : PairTail := ⟨[1,9,0,1],v14,[(vec21,6),(vec16,1),(vec8,3),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c252 : CheckedTail := ⟨t252,by decide +kernel⟩
private def t253 : PairTail := ⟨[0,9,0,1],v9,[(vec1,5),(vec19,4),(vec23,1)]⟩
set_option maxHeartbeats 0 in
private def c253 : CheckedTail := ⟨t253,by decide +kernel⟩
private def t254 : PairTail := ⟨[0,9,0,1],v10,[(vec1,5),(vec26,2),(vec13,2),(vec17,1)]⟩
set_option maxHeartbeats 0 in
private def c254 : CheckedTail := ⟨t254,by decide +kernel⟩
private def t255 : PairTail := ⟨[1,8,0,2],v8,[(vec1,5),(vec27,1),(vec13,3),(vec17,2)]⟩
set_option maxHeartbeats 0 in
private def c255 : CheckedTail := ⟨t255,by decide +kernel⟩
private def t256 : PairTail := ⟨[0,8,2,0],v9,[(vec1,5),(vec26,3),(vec12,2)]⟩
set_option maxHeartbeats 0 in
private def c256 : CheckedTail := ⟨t256,by decide +kernel⟩
private def t257 : PairTail := ⟨[0,9,1,0],v6,[(vec1,5),(vec8,3),(vec25,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c257 : CheckedTail := ⟨t257,by decide +kernel⟩
private def t258 : PairTail := ⟨[1,10,1,0],v8,[(vec21,4),(vec8,3),(vec19,2),(vec1,1),(vec7,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c258 : CheckedTail := ⟨t258,by decide +kernel⟩
private def t259 : PairTail := ⟨[1,11,0,0],v13,[(vec13,3),(vec4,5),(vec21,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c259 : CheckedTail := ⟨t259,by decide +kernel⟩
private def t260 : PairTail := ⟨[2,10,0,0],v12,[(vec21,3),(vec13,1),(vec1,2),(vec8,3),(vec19,1),(vec2,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c260 : CheckedTail := ⟨t260,by decide +kernel⟩
private def t261 : PairTail := ⟨[1,0,0,8],v0,[(vec23,2),(vec10,5),(vec16,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c261 : CheckedTail := ⟨t261,by decide +kernel⟩
private def t262 : PairTail := ⟨[1,0,1,7],v0,[(vec10,5),(vec23,2),(vec2,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c262 : CheckedTail := ⟨t262,by decide +kernel⟩
private def t263 : PairTail := ⟨[1,0,2,6],v0,[(vec10,5),(vec22,1),(vec23,1),(vec5,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c263 : CheckedTail := ⟨t263,by decide +kernel⟩
private def t264 : PairTail := ⟨[1,0,3,5],v0,[(vec11,3),(vec15,3),(vec23,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c264 : CheckedTail := ⟨t264,by decide +kernel⟩
private def t265 : PairTail := ⟨[1,0,4,4],v0,[(vec12,4),(vec6,3),(vec16,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c265 : CheckedTail := ⟨t265,by decide +kernel⟩
private def t266 : PairTail := ⟨[1,0,5,3],v0,[(vec12,4),(vec6,3),(vec22,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c266 : CheckedTail := ⟨t266,by decide +kernel⟩
private def t267 : PairTail := ⟨[1,0,6,2],v0,[(vec3,4),(vec10,1),(vec25,2),(vec16,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c267 : CheckedTail := ⟨t267,by decide +kernel⟩
private def t268 : PairTail := ⟨[1,0,7,1],v0,[(vec3,4),(vec9,1),(vec25,3),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c268 : CheckedTail := ⟨t268,by decide +kernel⟩
private def t269 : PairTail := ⟨[1,0,8,0],v0,[(vec22,1),(vec15,3),(vec12,4),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c269 : CheckedTail := ⟨t269,by decide +kernel⟩
private def t270 : PairTail := ⟨[1,1,0,7],v0,[(vec16,1),(vec10,5),(vec4,1),(vec23,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c270 : CheckedTail := ⟨t270,by decide +kernel⟩
private def t271 : PairTail := ⟨[1,1,1,6],v2,[(vec16,4),(vec1,1),(vec6,2),(vec12,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c271 : CheckedTail := ⟨t271,by decide +kernel⟩
private def t272 : PairTail := ⟨[1,1,2,5],v0,[(vec10,5),(vec18,1),(vec8,1),(vec22,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c272 : CheckedTail := ⟨t272,by decide +kernel⟩
private def t273 : PairTail := ⟨[1,1,3,4],v2,[(vec16,4),(vec3,3),(vec27,1),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c273 : CheckedTail := ⟨t273,by decide +kernel⟩
private def t274 : PairTail := ⟨[1,1,4,3],v0,[(vec3,4),(vec11,3),(vec9,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c274 : CheckedTail := ⟨t274,by decide +kernel⟩
private def t275 : PairTail := ⟨[1,1,5,2],v1,[(vec15,3),(vec10,2),(vec22,2),(vec5,1),(vec13,1)]⟩
set_option maxHeartbeats 0 in
private def c275 : CheckedTail := ⟨t275,by decide +kernel⟩
private def t276 : PairTail := ⟨[1,1,6,1],v1,[(vec15,3),(vec25,3),(vec11,1),(vec2,1),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c276 : CheckedTail := ⟨t276,by decide +kernel⟩
private def t277 : PairTail := ⟨[1,1,7,0],v1,[(vec15,3),(vec12,3),(vec1,1),(vec7,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c277 : CheckedTail := ⟨t277,by decide +kernel⟩
private def t278 : PairTail := ⟨[1,2,0,6],v0,[(vec16,1),(vec8,2),(vec11,2),(vec27,1),(vec10,3)]⟩
set_option maxHeartbeats 0 in
private def c278 : CheckedTail := ⟨t278,by decide +kernel⟩
private def t279 : PairTail := ⟨[1,2,1,5],v0,[(vec10,5),(vec4,2),(vec18,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c279 : CheckedTail := ⟨t279,by decide +kernel⟩
private def t280 : PairTail := ⟨[1,2,2,4],v2,[(vec16,4),(vec1,1),(vec3,2),(vec13,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c280 : CheckedTail := ⟨t280,by decide +kernel⟩
private def t281 : PairTail := ⟨[1,2,3,3],v2,[(vec22,3),(vec6,3),(vec19,2),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c281 : CheckedTail := ⟨t281,by decide +kernel⟩
private def t282 : PairTail := ⟨[1,2,4,2],v0,[(vec12,4),(vec10,1),(vec1,2),(vec20,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c282 : CheckedTail := ⟨t282,by decide +kernel⟩
private def t283 : PairTail := ⟨[1,2,5,1],v0,[(vec12,4),(vec10,1),(vec21,2),(vec2,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c283 : CheckedTail := ⟨t283,by decide +kernel⟩
private def t284 : PairTail := ⟨[1,2,6,0],v0,[(vec25,3),(vec8,2),(vec15,3),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c284 : CheckedTail := ⟨t284,by decide +kernel⟩
private def t285 : PairTail := ⟨[1,3,0,5],v0,[(vec21,3),(vec17,2),(vec11,3),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c285 : CheckedTail := ⟨t285,by decide +kernel⟩
private def t286 : PairTail := ⟨[1,3,1,4],v1,[(vec21,3),(vec18,1),(vec11,4),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c286 : CheckedTail := ⟨t286,by decide +kernel⟩
private def t287 : PairTail := ⟨[1,3,2,3],v2,[(vec10,3),(vec4,3),(vec18,2),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c287 : CheckedTail := ⟨t287,by decide +kernel⟩
private def t288 : PairTail := ⟨[1,3,3,2],v0,[(vec1,3),(vec25,3),(vec17,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c288 : CheckedTail := ⟨t288,by decide +kernel⟩
private def t289 : PairTail := ⟨[1,3,4,1],v0,[(vec13,3),(vec16,1),(vec3,4),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c289 : CheckedTail := ⟨t289,by decide +kernel⟩
private def t290 : PairTail := ⟨[1,3,5,0],v0,[(vec21,3),(vec12,4),(vec7,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c290 : CheckedTail := ⟨t290,by decide +kernel⟩
private def t291 : PairTail := ⟨[1,4,0,4],v1,[(vec19,3),(vec6,3),(vec11,1),(vec27,1),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c291 : CheckedTail := ⟨t291,by decide +kernel⟩
private def t292 : PairTail := ⟨[1,4,1,3],v1,[(vec19,3),(vec6,3),(vec1,1),(vec22,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c292 : CheckedTail := ⟨t292,by decide +kernel⟩
private def t293 : PairTail := ⟨[1,4,2,2],v1,[(vec19,3),(vec22,2),(vec8,1),(vec10,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c293 : CheckedTail := ⟨t293,by decide +kernel⟩
private def t294 : PairTail := ⟨[1,4,3,1],v1,[(vec1,4),(vec12,3),(vec24,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c294 : CheckedTail := ⟨t294,by decide +kernel⟩
private def t295 : PairTail := ⟨[1,4,4,0],v0,[(vec12,4),(vec1,3),(vec9,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c295 : CheckedTail := ⟨t295,by decide +kernel⟩
private def t296 : PairTail := ⟨[1,5,0,3],v0,[(vec19,3),(vec6,3),(vec4,2),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c296 : CheckedTail := ⟨t296,by decide +kernel⟩
private def t297 : PairTail := ⟨[1,5,1,2],v0,[(vec13,3),(vec10,2),(vec4,2),(vec15,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c297 : CheckedTail := ⟨t297,by decide +kernel⟩
private def t298 : PairTail := ⟨[1,5,2,1],v1,[(vec1,4),(vec10,1),(vec25,2),(vec8,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c298 : CheckedTail := ⟨t298,by decide +kernel⟩
private def t299 : PairTail := ⟨[1,5,3,0],v0,[(vec15,3),(vec13,3),(vec4,2),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c299 : CheckedTail := ⟨t299,by decide +kernel⟩
private def t300 : PairTail := ⟨[1,6,0,2],v0,[(vec23,2),(vec13,3),(vec1,3),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c300 : CheckedTail := ⟨t300,by decide +kernel⟩
private def t301 : PairTail := ⟨[1,6,1,1],v0,[(vec1,3),(vec19,3),(vec12,1),(vec5,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c301 : CheckedTail := ⟨t301,by decide +kernel⟩
private def t302 : PairTail := ⟨[1,6,2,0],v0,[(vec19,3),(vec21,3),(vec12,1),(vec7,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c302 : CheckedTail := ⟨t302,by decide +kernel⟩
private def t303 : PairTail := ⟨[1,7,0,1],v0,[(vec24,1),(vec8,1),(vec13,1),(vec4,1),(vec1,2),(vec19,2),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c303 : CheckedTail := ⟨t303,by decide +kernel⟩
private def t304 : PairTail := ⟨[1,7,1,0],v0,[(vec13,3),(vec1,3),(vec26,1),(vec12,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c304 : CheckedTail := ⟨t304,by decide +kernel⟩
private def t305 : PairTail := ⟨[1,8,0,0],v0,[(vec21,3),(vec8,2),(vec19,3),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c305 : CheckedTail := ⟨t305,by decide +kernel⟩
private def t306 : PairTail := ⟨[3,0,0,7],v0,[(vec23,2),(vec10,5),(vec2,1),(vec9,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c306 : CheckedTail := ⟨t306,by decide +kernel⟩
private def t307 : PairTail := ⟨[2,0,1,6],v0,[(vec10,5),(vec17,1),(vec22,1),(vec9,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c307 : CheckedTail := ⟨t307,by decide +kernel⟩
private def t308 : PairTail := ⟨[2,0,2,5],v0,[(vec10,5),(vec5,2),(vec22,1),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c308 : CheckedTail := ⟨t308,by decide +kernel⟩
private def t309 : PairTail := ⟨[3,0,3,4],v1,[(vec3,3),(vec9,1),(vec11,4),(vec20,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c309 : CheckedTail := ⟨t309,by decide +kernel⟩
private def t310 : PairTail := ⟨[3,0,4,3],v0,[(vec12,4),(vec6,3),(vec27,1),(vec20,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c310 : CheckedTail := ⟨t310,by decide +kernel⟩
private def t311 : PairTail := ⟨[2,0,5,2],v0,[(vec3,4),(vec25,1),(vec11,2),(vec20,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c311 : CheckedTail := ⟨t311,by decide +kernel⟩
private def t312 : PairTail := ⟨[2,0,6,1],v0,[(vec3,4),(vec25,2),(vec9,1),(vec16,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c312 : CheckedTail := ⟨t312,by decide +kernel⟩
private def t313 : PairTail := ⟨[3,0,7,0],v0,[(vec9,1),(vec12,4),(vec15,3),(vec2,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c313 : CheckedTail := ⟨t313,by decide +kernel⟩
private def t314 : PairTail := ⟨[2,1,0,6],v0,[(vec10,5),(vec17,1),(vec8,1),(vec27,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c314 : CheckedTail := ⟨t314,by decide +kernel⟩
private def t315 : PairTail := ⟨[2,1,1,5],v0,[(vec10,5),(vec5,2),(vec26,1),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c315 : CheckedTail := ⟨t315,by decide +kernel⟩
private def t316 : PairTail := ⟨[2,1,2,4],v2,[(vec16,4),(vec3,2),(vec13,1),(vec0,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c316 : CheckedTail := ⟨t316,by decide +kernel⟩
private def t317 : PairTail := ⟨[2,1,3,3],v2,[(vec11,3),(vec3,3),(vec26,1),(vec9,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c317 : CheckedTail := ⟨t317,by decide +kernel⟩
private def t318 : PairTail := ⟨[2,1,4,2],v0,[(vec3,4),(vec11,2),(vec9,1),(vec27,1),(vec19,1)]⟩
set_option maxHeartbeats 0 in
private def c318 : CheckedTail := ⟨t318,by decide +kernel⟩
private def t319 : PairTail := ⟨[2,1,5,1],v0,[(vec3,4),(vec10,1),(vec14,2),(vec26,1),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c319 : CheckedTail := ⟨t319,by decide +kernel⟩
private def t320 : PairTail := ⟨[2,1,6,0],v0,[(vec3,4),(vec25,2),(vec20,1),(vec13,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c320 : CheckedTail := ⟨t320,by decide +kernel⟩
private def t321 : PairTail := ⟨[3,2,0,5],v0,[(vec11,3),(vec20,1),(vec10,2),(vec8,2),(vec27,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c321 : CheckedTail := ⟨t321,by decide +kernel⟩
private def t322 : PairTail := ⟨[2,2,1,4],v2,[(vec16,4),(vec21,2),(vec12,1),(vec9,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c322 : CheckedTail := ⟨t322,by decide +kernel⟩
private def t323 : PairTail := ⟨[2,2,2,3],v2,[(vec6,3),(vec1,2),(vec20,2),(vec12,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c323 : CheckedTail := ⟨t323,by decide +kernel⟩
private def t324 : PairTail := ⟨[2,2,3,2],v0,[(vec15,3),(vec10,2),(vec8,2),(vec27,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c324 : CheckedTail := ⟨t324,by decide +kernel⟩
private def t325 : PairTail := ⟨[2,2,4,1],v0,[(vec3,4),(vec13,2),(vec11,1),(vec20,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c325 : CheckedTail := ⟨t325,by decide +kernel⟩
private def t326 : PairTail := ⟨[2,2,5,0],v0,[(vec3,4),(vec13,2),(vec20,1),(vec25,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c326 : CheckedTail := ⟨t326,by decide +kernel⟩
private def t327 : PairTail := ⟨[2,3,0,4],v2,[(vec16,4),(vec21,3),(vec9,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c327 : CheckedTail := ⟨t327,by decide +kernel⟩
private def t328 : PairTail := ⟨[2,3,1,3],v3,[(vec21,3),(vec16,2),(vec3,1),(vec17,1),(vec9,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c328 : CheckedTail := ⟨t328,by decide +kernel⟩
private def t329 : PairTail := ⟨[2,3,2,2],v0,[(vec19,3),(vec10,2),(vec3,2),(vec2,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c329 : CheckedTail := ⟨t329,by decide +kernel⟩
private def t330 : PairTail := ⟨[2,3,3,1],v0,[(vec25,3),(vec1,3),(vec17,1),(vec5,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c330 : CheckedTail := ⟨t330,by decide +kernel⟩
private def t331 : PairTail := ⟨[3,3,4,0],v0,[(vec1,3),(vec9,1),(vec25,3),(vec12,1),(vec5,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c331 : CheckedTail := ⟨t331,by decide +kernel⟩
private def t332 : PairTail := ⟨[2,4,0,3],v1,[(vec1,4),(vec10,1),(vec14,2),(vec17,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c332 : CheckedTail := ⟨t332,by decide +kernel⟩
private def t333 : PairTail := ⟨[2,4,1,2],v0,[(vec21,3),(vec10,2),(vec5,2),(vec19,1),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c333 : CheckedTail := ⟨t333,by decide +kernel⟩
private def t334 : PairTail := ⟨[2,4,2,1],v1,[(vec1,4),(vec25,2),(vec17,1),(vec9,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c334 : CheckedTail := ⟨t334,by decide +kernel⟩
private def t335 : PairTail := ⟨[3,4,3,0],v1,[(vec1,4),(vec25,3),(vec5,1),(vec20,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c335 : CheckedTail := ⟨t335,by decide +kernel⟩
private def t336 : PairTail := ⟨[2,5,0,2],v0,[(vec1,3),(vec10,2),(vec8,2),(vec27,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c336 : CheckedTail := ⟨t336,by decide +kernel⟩
private def t337 : PairTail := ⟨[2,5,1,1],v0,[(vec19,3),(vec21,2),(vec12,1),(vec2,1),(vec6,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c337 : CheckedTail := ⟨t337,by decide +kernel⟩
private def t338 : PairTail := ⟨[2,5,2,0],v0,[(vec8,2),(vec12,2),(vec1,2),(vec26,1),(vec0,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c338 : CheckedTail := ⟨t338,by decide +kernel⟩
private def t339 : PairTail := ⟨[2,6,0,1],v0,[(vec19,3),(vec1,3),(vec5,2),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c339 : CheckedTail := ⟨t339,by decide +kernel⟩
private def t340 : PairTail := ⟨[2,6,1,0],v0,[(vec1,3),(vec19,3),(vec3,1),(vec5,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c340 : CheckedTail := ⟨t340,by decide +kernel⟩
private def t341 : PairTail := ⟨[2,7,0,0],v0,[(vec13,3),(vec21,1),(vec4,2),(vec21,1),(vec0,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c341 : CheckedTail := ⟨t341,by decide +kernel⟩
private def t342 : PairTail := ⟨[3,0,1,5],v0,[(vec10,5),(vec5,2),(vec22,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c342 : CheckedTail := ⟨t342,by decide +kernel⟩
private def t343 : PairTail := ⟨[4,0,3,3],v0,[(vec11,3),(vec5,2),(vec15,3),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c343 : CheckedTail := ⟨t343,by decide +kernel⟩
private def t344 : PairTail := ⟨[3,0,5,1],v0,[(vec3,4),(vec10,1),(vec14,2),(vec7,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c344 : CheckedTail := ⟨t344,by decide +kernel⟩
private def t345 : PairTail := ⟨[3,1,1,4],v2,[(vec3,1),(vec16,4),(vec13,1),(vec0,2),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c345 : CheckedTail := ⟨t345,by decide +kernel⟩
private def t346 : PairTail := ⟨[3,1,2,3],v2,[(vec10,3),(vec7,2),(vec20,2),(vec4,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c346 : CheckedTail := ⟨t346,by decide +kernel⟩
private def t347 : PairTail := ⟨[3,1,3,2],v0,[(vec25,3),(vec0,3),(vec16,1),(vec17,1),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c347 : CheckedTail := ⟨t347,by decide +kernel⟩
private def t348 : PairTail := ⟨[3,1,4,1],v0,[(vec12,4),(vec10,1),(vec0,2),(vec2,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c348 : CheckedTail := ⟨t348,by decide +kernel⟩
private def t349 : PairTail := ⟨[3,1,5,0],v0,[(vec5,2),(vec22,1),(vec15,3),(vec25,1),(vec13,1),(vec14,1)]⟩
set_option maxHeartbeats 0 in
private def c349 : CheckedTail := ⟨t349,by decide +kernel⟩
private def t350 : PairTail := ⟨[3,2,1,3],v2,[(vec10,3),(vec2,3),(vec15,1),(vec8,1),(vec26,1)]⟩
set_option maxHeartbeats 0 in
private def c350 : CheckedTail := ⟨t350,by decide +kernel⟩
private def t351 : PairTail := ⟨[3,2,2,2],v5,[(vec11,2),(vec1,2),(vec3,2),(vec27,1),(vec9,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c351 : CheckedTail := ⟨t351,by decide +kernel⟩
private def t352 : PairTail := ⟨[3,2,3,1],v0,[(vec25,3),(vec0,3),(vec8,2),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c352 : CheckedTail := ⟨t352,by decide +kernel⟩
private def t353 : PairTail := ⟨[3,3,0,3],v0,[(vec14,3),(vec6,3),(vec26,1),(vec4,2)]⟩
set_option maxHeartbeats 0 in
private def c353 : CheckedTail := ⟨t353,by decide +kernel⟩
private def t354 : PairTail := ⟨[3,3,1,2],v0,[(vec21,3),(vec14,3),(vec17,2),(vec7,1)]⟩
set_option maxHeartbeats 0 in
private def c354 : CheckedTail := ⟨t354,by decide +kernel⟩
private def t355 : PairTail := ⟨[3,3,2,1],v0,[(vec13,3),(vec0,3),(vec12,1),(vec17,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c355 : CheckedTail := ⟨t355,by decide +kernel⟩
private def t356 : PairTail := ⟨[3,4,0,2],v0,[(vec21,3),(vec14,3),(vec16,1),(vec17,1),(vec8,1)]⟩
set_option maxHeartbeats 0 in
private def c356 : CheckedTail := ⟨t356,by decide +kernel⟩
private def t357 : PairTail := ⟨[3,4,1,1],v0,[(vec21,3),(vec14,3),(vec3,1),(vec8,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c357 : CheckedTail := ⟨t357,by decide +kernel⟩
private def t358 : PairTail := ⟨[3,4,2,0],v0,[(vec13,3),(vec15,2),(vec5,2),(vec21,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c358 : CheckedTail := ⟨t358,by decide +kernel⟩
private def t359 : PairTail := ⟨[3,5,0,1],v0,[(vec0,3),(vec13,3),(vec26,1),(vec17,1),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c359 : CheckedTail := ⟨t359,by decide +kernel⟩
private def t360 : PairTail := ⟨[3,5,1,0],v0,[(vec21,3),(vec14,3),(vec4,2),(vec18,1)]⟩
set_option maxHeartbeats 0 in
private def c360 : CheckedTail := ⟨t360,by decide +kernel⟩
private def t361 : PairTail := ⟨[3,6,0,0],v0,[(vec21,3),(vec13,3),(vec5,2),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c361 : CheckedTail := ⟨t361,by decide +kernel⟩
private def t362 : PairTail := ⟨[5,0,0,5],v0,[(vec11,3),(vec0,3),(vec23,2),(vec20,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c362 : CheckedTail := ⟨t362,by decide +kernel⟩
private def t363 : PairTail := ⟨[4,0,1,4],v0,[(vec14,2),(vec17,2),(vec24,1),(vec10,1),(vec3,1),(vec0,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c363 : CheckedTail := ⟨t363,by decide +kernel⟩
private def t364 : PairTail := ⟨[5,0,4,1],v0,[(vec3,4),(vec14,3),(vec27,1),(vec9,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c364 : CheckedTail := ⟨t364,by decide +kernel⟩
private def t365 : PairTail := ⟨[5,0,5,0],v0,[(vec3,4),(vec14,3),(vec20,1),(vec7,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c365 : CheckedTail := ⟨t365,by decide +kernel⟩
private def t366 : PairTail := ⟨[4,2,0,4],v0,[(vec6,3),(vec4,2),(vec11,1),(vec14,2),(vec20,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c366 : CheckedTail := ⟨t366,by decide +kernel⟩
private def t367 : PairTail := ⟨[5,1,1,3],v2,[(vec6,3),(vec2,3),(vec15,1),(vec14,1),(vec26,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c367 : CheckedTail := ⟨t367,by decide +kernel⟩
private def t368 : PairTail := ⟨[4,1,2,2],v4,[(vec9,3),(vec3,2),(vec16,2),(vec14,1),(vec21,1)]⟩
set_option maxHeartbeats 0 in
private def c368 : CheckedTail := ⟨t368,by decide +kernel⟩
private def t369 : PairTail := ⟨[4,1,3,1],v0,[(vec15,3),(vec14,3),(vec23,1),(vec9,1),(vec4,1)]⟩
set_option maxHeartbeats 0 in
private def c369 : CheckedTail := ⟨t369,by decide +kernel⟩
private def t370 : PairTail := ⟨[5,1,4,0],v0,[(vec14,3),(vec15,3),(vec22,1),(vec4,1),(vec5,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c370 : CheckedTail := ⟨t370,by decide +kernel⟩
private def t371 : PairTail := ⟨[4,2,1,2],v0,[(vec14,3),(vec6,2),(vec4,2),(vec27,1),(vec15,1)]⟩
set_option maxHeartbeats 0 in
private def c371 : CheckedTail := ⟨t371,by decide +kernel⟩
private def t372 : PairTail := ⟨[4,2,2,1],v0,[(vec14,3),(vec15,2),(vec4,2),(vec6,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c372 : CheckedTail := ⟨t372,by decide +kernel⟩
private def t373 : PairTail := ⟨[4,2,3,0],v0,[(vec15,3),(vec14,3),(vec4,2),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c373 : CheckedTail := ⟨t373,by decide +kernel⟩
private def t374 : PairTail := ⟨[5,3,0,2],v0,[(vec0,3),(vec13,3),(vec27,1),(vec16,1),(vec17,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c374 : CheckedTail := ⟨t374,by decide +kernel⟩
private def t375 : PairTail := ⟨[4,3,1,1],v0,[(vec19,3),(vec0,3),(vec12,1),(vec5,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c375 : CheckedTail := ⟨t375,by decide +kernel⟩
private def t376 : PairTail := ⟨[4,3,2,0],v0,[(vec13,3),(vec0,3),(vec12,1),(vec22,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c376 : CheckedTail := ⟨t376,by decide +kernel⟩
private def t377 : PairTail := ⟨[4,4,0,1],v0,[(vec1,3),(vec14,3),(vec17,1),(vec8,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c377 : CheckedTail := ⟨t377,by decide +kernel⟩
private def t378 : PairTail := ⟨[5,4,1,0],v0,[(vec1,3),(vec14,3),(vec3,1),(vec9,1),(vec26,1),(vec5,1)]⟩
set_option maxHeartbeats 0 in
private def c378 : CheckedTail := ⟨t378,by decide +kernel⟩
private def t379 : PairTail := ⟨[5,5,0,0],v0,[(vec13,3),(vec4,2),(vec0,3),(vec27,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c379 : CheckedTail := ⟨t379,by decide +kernel⟩
private def t380 : PairTail := ⟨[6,0,1,3],v0,[(vec11,3),(vec0,3),(vec18,1),(vec27,1),(vec5,2)]⟩
set_option maxHeartbeats 0 in
private def c380 : CheckedTail := ⟨t380,by decide +kernel⟩
private def t381 : PairTail := ⟨[5,0,3,2],v0,[(vec15,3),(vec14,3),(vec23,2),(vec9,1),(vec2,1)]⟩
set_option maxHeartbeats 0 in
private def c381 : CheckedTail := ⟨t381,by decide +kernel⟩
private def t382 : PairTail := ⟨[5,1,0,3],v1,[(vec10,3),(vec1,1),(vec9,1),(vec5,1),(vec2,1),(vec27,1),(vec20,1)]⟩
set_option maxHeartbeats 0 in
private def c382 : CheckedTail := ⟨t382,by decide +kernel⟩
private def t383 : PairTail := ⟨[5,1,1,2],v0,[(vec0,3),(vec11,2),(vec12,1),(vec5,1),(vec26,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c383 : CheckedTail := ⟨t383,by decide +kernel⟩
private def t384 : PairTail := ⟨[5,1,3,1],v1,[(vec3,3),(vec14,3),(vec1,1),(vec9,1),(vec16,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c384 : CheckedTail := ⟨t384,by decide +kernel⟩
private def t385 : PairTail := ⟨[5,2,1,1],v0,[(vec0,3),(vec13,2),(vec5,2),(vec25,1),(vec16,1)]⟩
set_option maxHeartbeats 0 in
private def c385 : CheckedTail := ⟨t385,by decide +kernel⟩
private def t386 : PairTail := ⟨[7,2,2,0],v0,[(vec4,2),(vec9,1),(vec14,3),(vec3,2),(vec0,1),(vec20,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c386 : CheckedTail := ⟨t386,by decide +kernel⟩
private def t387 : PairTail := ⟨[6,0,2,1],v0,[(vec0,3),(vec14,3),(vec18,1),(vec17,1),(vec22,1)]⟩
set_option maxHeartbeats 0 in
private def c387 : CheckedTail := ⟨t387,by decide +kernel⟩
private def t388 : PairTail := ⟨[7,0,4,0],v0,[(vec3,4),(vec14,3),(vec2,1),(vec20,1),(vec9,1),(vec27,1)]⟩
set_option maxHeartbeats 0 in
private def c388 : CheckedTail := ⟨t388,by decide +kernel⟩
private def t389 : PairTail := ⟨[6,1,0,2],v0,[(vec14,3),(vec0,3),(vec17,1),(vec4,1),(vec24,1)]⟩
set_option maxHeartbeats 0 in
private def c389 : CheckedTail := ⟨t389,by decide +kernel⟩
private def t390 : PairTail := ⟨[8,1,1,1],v0,[(vec9,1),(vec14,3),(vec27,1),(vec21,1),(vec16,1),(vec5,2),(vec15,1),(vec0,1)]⟩
set_option maxHeartbeats 0 in
private def c390 : CheckedTail := ⟨t390,by decide +kernel⟩
private def t391 : PairTail := ⟨[6,3,0,1],v0,[(vec14,3),(vec16,1),(vec5,2),(vec21,3),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c391 : CheckedTail := ⟨t391,by decide +kernel⟩
private def t392 : PairTail := ⟨[9,0,0,2],v0,[(vec23,2),(vec0,3),(vec20,1),(vec14,3),(vec2,1),(vec9,1)]⟩
set_option maxHeartbeats 0 in
private def c392 : CheckedTail := ⟨t392,by decide +kernel⟩
private def lib0 : List CheckedTail := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23]
private def lib1 : List CheckedTail := [c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47]
private def lib2 : List CheckedTail := [c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71]
private def lib3 : List CheckedTail := [c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95]
private def lib4 : List CheckedTail := [c96,c97,c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c119]
private def lib5 : List CheckedTail := [c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,c132,c133,c134,c135,c136,c137,c138,c139,c140,c141,c142,c143]
private def lib6 : List CheckedTail := [c144,c145,c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,c161,c162,c163,c164,c165,c166,c167]
private def lib7 : List CheckedTail := [c168,c169,c170,c171,c172,c173,c174,c175,c176,c177,c178,c179,c180,c181,c182,c183,c184,c185,c186,c187,c188,c189,c190,c191]
private def lib8 : List CheckedTail := [c192,c193,c194,c195,c196,c197,c198,c199,c200,c201,c202,c203,c204,c205,c206,c207,c208,c209,c210,c211,c212,c213,c214,c215]
private def lib9 : List CheckedTail := [c216,c217,c218,c219,c220,c221,c222,c223,c224,c225,c226,c227,c228,c229,c230,c231,c232,c233,c234,c235,c236,c237,c238,c239]
private def lib10 : List CheckedTail := [c240,c241,c242,c243,c244,c245,c246,c247,c248,c249,c250,c251,c252,c253,c254,c255,c256,c257,c258,c259,c260,c261,c262,c263]
private def lib11 : List CheckedTail := [c264,c265,c266,c267,c268,c269,c270,c271,c272,c273,c274,c275,c276,c277,c278,c279,c280,c281,c282,c283,c284,c285,c286,c287]
private def lib12 : List CheckedTail := [c288,c289,c290,c291,c292,c293,c294,c295,c296,c297,c298,c299,c300,c301,c302,c303,c304,c305,c306,c307,c308,c309,c310,c311]
private def lib13 : List CheckedTail := [c312,c313,c314,c315,c316,c317,c318,c319,c320,c321,c322,c323,c324,c325,c326,c327,c328,c329,c330,c331,c332,c333,c334,c335]
private def lib14 : List CheckedTail := [c336,c337,c338,c339,c340,c341,c342,c343,c344,c345,c346,c347,c348,c349,c350,c351,c352,c353,c354,c355,c356,c357,c358,c359]
private def lib15 : List CheckedTail := [c360,c361,c362,c363,c364,c365,c366,c367,c368,c369,c370,c371,c372,c373,c374,c375,c376,c377,c378,c379,c380,c381,c382,c383]
private def lib16 : List CheckedTail := [c384,c385,c386,c387,c388,c389,c390,c391,c392]
private def libs : List (List CheckedTail) := [lib0,lib1,lib2,lib3,lib4,lib5,lib6,lib7,lib8,lib9,lib10,lib11,lib12,lib13,lib14,lib15,lib16]
private def readTail (i : ℕ) : CheckedTail := (libs.getD (i/24) []).getD (i%24) c0
private def tags0 : ℕ := 0x411dd0281c05fcfd7abf01e6f2813c602f6803d5e80f3773fde2e17f3f5d6fc07dbe9f2f87bbd9def57a03cde4e578b91e0ef7438c190ee63bb5c2ec6fbadc60d76b355b8d469ba9b2d806bb59aae96a34d98e8738399c4e565391c0cc6f38c190e263ab1c2e06fb79880c354375b8db53b69b2d806bb59aace6a34da4d16802ed9eba672e59acc5b32c176b45d32972b14bad9920c85a31d58c658a5d8ac4061aa184c152a9d489053028980bd40a957ea45e2f81449e5ea0540b85baf1380bb4f2e902b95c2dd6c9c05aad166b24c2c52eaa5802bd5cad562615697552a411ca8321a0cea732a414c08e46990b6a543a910aa305128504815021cfc853e027d3c82409e8f27e4ea70132774d954f4794d134e8099399c8aa9837a5c9a7404b1cce4954a1bd264d3581a924643419d22654823c11c8d32230be8b43229080892ea20b65f43a190a840419650481401fcfc7d3e01ecb2562a9e8f252289e00a0772b154ec7529134e8050399c8e2703791c9a4c0041188a6e221b48e6c3581a8d2413419ccc651a8d0066323218cc431180d45c03319184c05f150c05e2e02f174b85b2b8a844212d007cb2580e95ca6221086c03e192b154a85329144360500c9249e13241389a4c025928920e099208e0a0480208c450711006020502408642209007e3e1e8f07603a1c8b056381b8d86a340198c8582b120c4602f17009c5a2c1589054291408004e26128744823110844001f0f0603a17090702c1b00d06430140b84816160a803c0e060a04c240b0884001e07030381a0c0582812008038180a040180802000
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass0 : tailTable readTail groups 38685626227668133590597632 0 (parts 3 9) tags0=true := by decide +kernel
private def tags1 : ℕ := 0x13110000000000000000009808000000000000000004bc40000000000000000025c20000000000000000012d10000000000000000009608000000000000000004ac400000000000000000254600000000000000000129100000000000000000094080000000000000000049c40000000000000000024c600000000000000000125300000000000000000092180000000000000000048cc00000000000000000244200000000000000000121100000000000000000090080000000000000000047c80000000000000000023c60000000000000000011d10000000000000000008e080000000000000000046c40000000000000000023420000000000000000011920000000000000000008c100000000000000000045c40000000000000000022c20000000000000000011530000000000000000008a180000000000000000044cc00000000000000000224200000000000000000111200000000000000000088080000000000000000043c80000000000000000021c20000000000000000010d100000000000000000086080000000000000000042c400000000000000000214200000000000000000109100000000000000000084080000000000000000041c40000000000000000020c2000000000000000001051
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass1 : tailTable readTail groups 38685626227668133590597632 1 (parts 3 8) tags1=true := by decide +kernel
private def tags2 : ℕ := 0xaa88000000000000000005504000000000000000002a62000000000000000001521000000000000000000a8880000000000000000054040000000000000000029e60000000000000000014e3000000000000000000a68800000000000000000530c0000000000000000029620000000000000000014a1000000000000000000a4880000000000000000052100000000000000000028e4000000000000000001461000000000000000000a288000000000000000005104000000000000000002864000000000000000001422000000000000000000a0880000000000000000050040000000000000000027e20000000000000000013e10000000000000000009e90000000000000000004f080000000000000000027620000000000000000013a10000000000000000009c88000000000000000004e040000000000000000026e20000000000000000013610000000000000000009a98000000000000000004d04000000000000000002662000000000000000001321
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass2 : tailTable readTail groups 38685626227668133590597632 2 (parts 3 7) tags2=true := by decide +kernel
private def tags3 : ℕ := 0xb488000000000000000005a04000000000000000002ce2000000000000000001661000000000000000000b288000000000000000005904000000000000000002962000000000000000001631000000000000000000b108000000000000000005844000000000000000002962000000000000000001601000000000000000000afa80000000000000000057880000000000000000028220000000000000000015d1000000000000000000ae080000000000000000056c4000000000000000002b44000000000000000001592000000000000000000a088000000000000000004e44000000000000000002b02000000000000000001361000000000000000000ab88000000000000000004d4c000000000000000002ac2000000000000000001321
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass3 : tailTable readTail groups 38685626227668133590597632 3 (parts 3 6) tags3=true := by decide +kernel
private def tags4 : ℕ := 0x17b1000000000000000000bd08000000000000000005e44000000000000000002f02000000000000000001771000000000000000000bb08000000000000000005d44000000000000000002e82000000000000000001731000000000000000000b708000000000000000005c84000000000000000002e22000000000000000001706000000000000000000b790000000000000000005b84000000000000000002da20000000000000000016c1000000000000000000ab880000000000000000055c4000000000000000002d620000000000000000016a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass4 : tailTable readTail groups 38685626227668133590597632 4 (parts 3 5) tags4=true := by decide +kernel
private def tags5 : ℕ := 0x5e84000000000000000002f42000000000000000001761000000000000000000c108000000000000000006044000000000000000002ec2000000000000000001721000000000000000000c018000000000000000005fc4000000000000000002fc6000000000000000001721000000000000000000b608000000000000000005f44000000000000000002f820000000000000000016a1
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass5 : tailTable readTail groups 38685626227668133590597632 5 (parts 3 4) tags5=true := by decide +kernel
private def tags6 : ℕ := 0x30e2000000000000000001821000000000000000000c3880000000000000000060840000000000000000030c2000000000000000001851000000000000000000c2080000000000000000060c4000000000000000002f820000000000000000017c1
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass6 : tailTable readTail groups 38685626227668133590597632 6 (parts 3 3) tags6=true := by decide +kernel
private def tags7 : ℕ := 0x3042000000000000000001861000000000000000000c3080000000000000000060840000000000000000030c2000000000000000001881
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass7 : tailTable readTail groups 38685626227668133590597632 7 (parts 3 2) tags7=true := by decide +kernel
private def tags8 : ℕ := 0x61840000000000000000030c2000000000000000001861
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass8 : tailTable readTail groups 38685626227668133590597632 8 (parts 3 1) tags8=true := by decide +kernel
private def tags9 : ℕ := 0x1881
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem pass9 : tailTable readTail groups 38685626227668133590597632 9 (parts 3 0) tags9=true := by decide +kernel

theorem pairCovered (v : Shape) (mem : v∈parts 4 9) : ∃g∈groups,GroupTail g v := by
  change v∈(List.range 10).flatMap (fun a=>(parts 3 (9-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
  have lt:=List.mem_range.mp ha
  interval_cases a
  · exact table_sound _ _ _ _ _ _ pass0 r hr
  · exact table_sound _ _ _ _ _ _ pass1 r hr
  · exact table_sound _ _ _ _ _ _ pass2 r hr
  · exact table_sound _ _ _ _ _ _ pass3 r hr
  · exact table_sound _ _ _ _ _ _ pass4 r hr
  · exact table_sound _ _ _ _ _ _ pass5 r hr
  · exact table_sound _ _ _ _ _ _ pass6 r hr
  · exact table_sound _ _ _ _ _ _ pass7 r hr
  · exact table_sound _ _ _ _ _ _ pass8 r hr
  · exact table_sound _ _ _ _ _ _ pass9 r hr

end ToroidalSide49Mixed.Four

namespace ToroidalSide49Mixed.Four
open ToroidalSide49Layers ToroidalSide49Pairs

theorem pack_rows (R : K→Finset K) (xs ys : List K) (nd : (xs++ys).Nodup)
    (ct : xs.length=4) (size : ys.length ≤ 9)
    (tri : ∀i∈xs,(R i).card=3) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (xs++ys).toFinset := by
  apply groups_pack 9 groups pairCovered R xs ys nd _ size pairs
  intro g hg
  apply ready g hg (xs.map fun i=>canon (counts 7 (R i))) (by simpa using ct)
  intro z hz
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz
  exact triple_type _ (tri i hi)

end ToroidalSide49Mixed.Four

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

end ToroidalSide35Difference

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]


theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩


theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel


theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _


structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
open scoped Pointwise
abbrev K := Fin 49

/-- A finite set fixed by a translation has cardinality annihilating that translation. -/
theorem boundary {S : Finset K} {d : K} (nz : S.card • d≠0) :
    ∃x∈S,x+d∉S := by
  by_contra! stable
  have sub : shift S d⊆S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact stable x hx
  have eq : shift S d=S := eq_of_subset_of_card_le sub (by simp [shift])
  have h := congrArg (fun T : Finset K=>∑x∈T,x) eq
  change (∑x∈S.map (Equiv.addRight d).toEmbedding,x)=∑x∈S,x at h
  rw [Finset.sum_map] at h
  change (∑x∈S,(x+d))=(∑x∈S,x) at h
  rw [sum_add_distrib,sum_const] at h
  exact nz (add_left_cancel (b:=S.card • d) (c:=0) (h.trans (add_zero _).symm))

private theorem sum_escape (U V D : Finset K) (vne : V.Nonempty)
    (total : D.card+1 < U.card+V.card)
    (period : ∀n,U.card ≤ n → n ≤ D.card → ∀d:K,d≠0 → n • d≠0) :
    ¬ U+V⊆D := by
  intro stuck
  have upper : U.card ≤ D.card := (Finset.card_le_card_add_right vne).trans (card_le_card stuck)
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
  obtain ⟨x,hx,out⟩ := boundary (S:=U) (period _ le_rfl upper (b-a) (sub_ne_zero.mpr ne.symm))
  let e := x-a
  let P := Finset.addDysonETransform e (U,V)
  have hiA : e+b∈e +ᵥ V := by exact (Finset.vadd_mem_vadd_finset_iff e).mpr hb
  have fresh : e+b∉U := by convert out using 1 <;> dsimp [e] <;> abel
  have more : U.card < P.1.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left,fun eq=>fresh (eq.symm ▸ (mem_union_right _ hiA))⟩)
  have hit : a∈P.2 := by
    apply mem_inter.mpr
    refine ⟨ha,?_⟩
    have z : -e+x∈(-e) +ᵥ U := (Finset.vadd_mem_vadd_finset_iff (-e)).mpr hx
    convert z using 1 <;> dsimp [e] <;> abel
  have card : P.1.card+P.2.card=U.card+V.card := Finset.addDysonETransform.card e (U,V)
  exact sum_escape P.1 P.2 D ⟨a,hit⟩ (by omega)
    (fun n lo hi=>period n (more.le.trans lo) hi) ((Finset.addDysonETransform.subset e (U,V)).trans stuck)
termination_by 49-U.card
decreasing_by
  change 49-P.1.card<49-U.card
  have c : P.1.card ≤ 49 := by simpa using Finset.card_le_univ P.1
  omega

private theorem prime_to {n : ℕ} (low : (3 ≤ n ∧ n ≤ 4) ∨ (8 ≤ n ∧ n ≤ 9)) :
    ∀d:K,d≠0 → n • d≠0 := by
  rcases low with ⟨_,_⟩|⟨_,_⟩ <;> interval_cases n <;> decide +kernel

/-- Two legal-offset sets escape a forbidden set of at most nine differences
at cardinalities eight and four, or at most four at cardinalities three and three. -/
theorem escape_two (P Q D : Finset K)
    (sizes : (8 ≤ P.card ∧ 4 ≤ Q.card ∧ D.card ≤ 9) ∨
             (3 ≤ P.card ∧ 3 ≤ Q.card ∧ D.card ≤ 4)) :
    ∃u∈P,∃v∈Q,u-v∉D := by
  classical
  by_contra! stuck
  have sub : P+(-Q) ⊆ D := by
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_neg.mp hq
    simpa [sub_eq_add_neg] using stuck p hp v hv
  have cardQ : (-Q).card=Q.card := Finset.card_neg _
  have avail : 0 < Q.card := by rcases sizes with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  exact sum_escape P (-Q) D (card_pos.mp (by omega))
    (by rcases sizes with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
    (fun n lo hi=>prime_to (by rcases sizes with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)) sub

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I]

def unitStep (d : K) : Prop := d.val % 7 ≠ 0

private theorem units : ∀d n : K, d.val%7≠0 → n≠0 → n.val • d≠0 := by decide +kernel

/-- Link a newly placed row to the occupied cells along a prescribed unit difference. -/
theorem save_link (F T A : Finset K) (fn : F.Nonempty) (tn : T.Nonempty)
    (space : F.card*T.card<49) (a b : K) (ha:a∈A) (hb:b∈A) (step : unitStep (b-a)) :
    ∃u, Disjoint F (shift T u) ∧
      (diff (F∪shift T u) A).card+1 ≤ (diff F A).card+T.card*A.card := by
  classical
  obtain ⟨x,hx⟩ := fn
  obtain ⟨y,hy⟩ := tn
  have count := (diff_le F T).trans_lt space
  have pos := card_pos.mpr (show (diff F T).Nonempty from ⟨x-y,member.mpr ⟨x,hx,y,hy,rfl⟩⟩)
  let n : K := ⟨(diff F T).card,count⟩
  have nz : n≠0 := fun e => Nat.ne_of_gt pos (congrArg Fin.val e)
  obtain ⟨u,away,z,hz,hit⟩ := ToroidalLinkedPairs.link_of_boundary (F:=F) (A:=T)
    (boundary (S:=diff F T) (units (b-a) n step nz))
  have both : z-a∈diff F A ∩ diff (shift T u) A := mem_inter.mpr
    ⟨member.mpr ⟨z,hz,a,ha,rfl⟩,member.mpr ⟨z+(b-a),hit,b,hb,by abel⟩⟩
  have strict := card_pos.mpr (show (diff F A ∩ diff (shift T u) A).Nonempty from ⟨_,both⟩)
  have identity := card_union_add_card_inter (diff F A) (diff (shift T u) A)
  have bound := diff_le (shift T u) A
  rw [show (shift T u).card=T.card from card_map _] at bound
  refine ⟨u,away,?_⟩
  rw [diff_union]
  omega

/-- The first triple costs at most nine shifts. Linking each subsequent triple costs at most eight. -/
theorem five_before (R : I→Finset K) (s : Finset I) (small : s.card ≤ 5)
    (sizes : ∀i∈s,(R i).card=3) (A : Finset K) (card : A.card=3)
    (a b : K) (ha:a∈A) (hb:b∈A) (step : unitStep (b-a)) :
    ∃p : Pack R, p.rows=s ∧ p.occupied.card=3*s.card ∧ (diff p.occupied A).card ≤ 8*s.card+1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Pack.empty R,by rfl,by simp [Pack.empty],by simp [Pack.empty,diff]⟩
  | @insert i s fresh ih =>
    have cardS := card_insert_of_notMem fresh
    have tri := sizes i (mem_insert_self ..)
    obtain ⟨p,rows,occ,charge⟩ := ih (by omega) (fun j hj=>sizes j (mem_insert_of_mem hj))
    have get : ∃u, Disjoint p.occupied (shift (R i) u) ∧
        (diff (p.occupied∪shift (R i) u) A).card ≤ 8*(s.card+1)+1 := by
      by_cases empty : p.occupied=∅
      · refine ⟨0,by simp [empty],?_⟩
        have bound := diff_le (shift (R i) 0) A
        rw [show (shift (R i) 0).card=3 from (card_map _).trans tri,card] at bound
        simp only [empty,empty_union]
        omega
      · obtain ⟨u,away,less⟩ := save_link p.occupied (R i) A (nonempty_iff_ne_empty.mpr empty)
          (card_pos.mp (by omega)) (by rw [occ,tri]; omega) a b ha hb step
        rw [tri,card] at less
        exact ⟨u,away,by omega⟩
    obtain ⟨u,away,less⟩ := get
    let q := p.put i (rows ▸ fresh) u away
    refine ⟨q,congrArg (insert i) rows,?_,by change (diff (p.occupied∪shift (R i) u) A).card ≤ _; simpa only [cardS] using less⟩
    change (p.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint away,cardS,occ,show (shift (R i) u).card=3 by simp [shift,tri]]
    omega

/-- Place two last rows at offsets in the complement of their forbidden sets. -/
theorem append_two {R : I→Finset K} (p : Pack R) (i j : I) (fi : i∉p.rows) (fj : j∉p.rows)
    (ne : i≠j)
    (room : (8 ≤ 49-(diff p.occupied (R i)).card ∧ 4 ≤ 49-(diff p.occupied (R j)).card ∧ (diff (R j) (R i)).card ≤ 9) ∨
      (3 ≤ 49-(diff p.occupied (R i)).card ∧ 3 ≤ 49-(diff p.occupied (R j)).card ∧ (diff (R j) (R i)).card ≤ 4)) :
    ∃q : Pack R, q.rows=insert j (insert i p.rows) ∧
      q.occupied.card=p.occupied.card+(R i).card+(R j).card := by
  classical
  let P := (diff p.occupied (R i))ᶜ
  let Q := (diff p.occupied (R j))ᶜ
  obtain ⟨u,hu,v,hv,good⟩ := escape_two P Q (diff (R j) (R i)) (by
    simpa only [P,Q,card_compl,Fintype.card_fin] using room)
  have away := avoid (mem_compl.mp hu)
  have clear := avoid (mem_compl.mp hv)
  have sep : Disjoint (shift (R i) u) (shift (R j) v) := by
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨x,hx,ex⟩ := mem_map.mp zi
    obtain ⟨y,hy,ey⟩ := mem_map.mp zj
    change x+u=z at ex
    change y+v=z at ey
    exact good (member.mpr ⟨y,hy,x,hx,sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using ey.trans ex.symm)⟩)
  let t := p.put i fi u away
  have fresh : j∉t.rows := by change j∉insert i p.rows; simp [ne.symm,fj]
  have next : Disjoint t.occupied (shift (R j) v) := disjoint_union_left.mpr ⟨clear,sep⟩
  refine ⟨t.put j fresh v next,rfl,?_⟩
  change ((p.occupied∪shift (R i) u)∪shift (R j) v).card=_
  change Disjoint (p.occupied∪shift (R i) u) (shift (R j) v) at next
  rw [card_union_of_disjoint next,card_union_of_disjoint away]
  simp [shift]

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I]

private def res (x : K) : Fin 7 := ⟨x.val%7,by omega⟩
private theorem res_add : ∀x y:K,res (x+y)=res x+res y := by decide +kernel
private theorem res_sub : ∀x y:K,res (x-y)=res x-res y := by decide +kernel
private theorem res_up : ∀ e:Fin 7,res (Fin.castLE (by decide : 7 ≤ 49) e)=e := by decide
private theorem same_res (x y : K) (h : ¬ unitStep (x-y)) : res x=res y := by
  have zero : res (x-y)=0 := by apply Fin.ext; simpa [unitStep,res] using h
  exact sub_eq_zero.mp (res_sub x y ▸ zero)

private theorem mono_seven (R : I→Finset K) (s : Finset I) (cs:s.card=7)
    (size : ∀i∈s,(R i).card=3)
    (one : ∀i∈s,∀a∈R i,∀b∈R i,¬unitStep (b-a)) :
    ∃p : Pack R, p.rows=s ∧ p.occupied.card=21 := by
  classical
  let lab := s.equivFinOfCardEq cs
  have row (i:s) : (R i.val).Nonempty := card_pos.mp (by rw [size _ i.property]; decide)
  let a (i:s) := (row i).choose
  let h (i:I) := if hi:i∈s then (Fin.castLE (by decide : 7 ≤ 49) (lab ⟨i,hi⟩))-a ⟨i,hi⟩ else 0
  let T := fun i=>shift (R i) (h i)
  have in_res (i:s) (x:K) (hx:x∈T i.val) : res x=lab i := by
    obtain ⟨b,hb,eq⟩ := mem_map.mp hx
    change b+h i.val=x at eq
    have same := same_res b (a i) (one _ i.property _ (row i).choose_spec _ hb)
    rw [←eq,res_add,show h i.val=Fin.castLE (by decide : 7 ≤ 49) (lab i)-a i by simp [h,i.property],res_sub,res_up,same]
    abel
  have apart (i) (hi:i∈s) (j) (hj:j∈s) (ne:i≠j) : Disjoint (T i) (T j) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (congrArg Subtype.val (lab.injective ((in_res ⟨i,hi⟩ x hx).symm.trans (in_res ⟨j,hj⟩ x hy))))
  let p : Pack R := ⟨s,s.biUnion T,h,fun i hi x hx=>mem_biUnion.mpr ⟨i,hi,hx⟩,apart⟩
  refine ⟨p,rfl,?_⟩
  change (s.biUnion T).card=21
  rw [card_biUnion (fun i hi j hj neq=>apart i hi j hj neq)]
  calc
    (∑i∈s,(T i).card)=∑_i∈s,3 := sum_congr rfl (fun i hi=>by simp [T,shift,size i hi])
    _=21 := by simp [cs]

theorem seven (R : I→Finset K) (s : Finset I) (cs:s.card=7)
    (sizes : ∀i∈s,(R i).card=3) : ∃p : Pack R, p.rows=s ∧ p.occupied.card=21 := by
  classical
  by_cases mixed : ∃i∈s,∃a∈R i,∃b∈R i,unitStep (b-a)
  · obtain ⟨i,hi,a,ha,b,hb,hstep⟩ := mixed
    let others := s.erase i
    have n : others.card=6 := by simp [others,card_erase_of_mem hi,cs]
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < others.card)
    let pool := others.erase j
    have m : pool.card=5 := by simp [pool,card_erase_of_mem hj,n]
    have jr := mem_of_mem_erase hj
    obtain ⟨p,rows,used,bill⟩ := five_before R pool (by omega)
      (fun x hx=>sizes x (mem_of_mem_erase (mem_of_mem_erase hx))) (R i) (sizes _ hi) a b ha hb hstep
    have fi : i∉p.rows := by rw [rows]; exact fun h=>notMem_erase i s (mem_of_mem_erase h)
    have fj : j∉p.rows := by rw [rows]; exact notMem_erase j others
    have ne : i≠j := (ne_of_mem_erase hj).symm
    obtain ⟨q,fin,card⟩ := append_two p i j fi fj ne (Or.inl (by
      have b1:=diff_le p.occupied (R j)
      have b2:=diff_le (R j) (R i)
      rw [m] at used bill
      rw [used,sizes _ jr] at b1
      rw [sizes _ jr,sizes _ hi] at b2
      omega))
    refine ⟨q,?_,?_⟩
    · rw [fin,rows,insert_comm,show insert j pool=others from insert_erase hj]
      exact insert_erase hi
    · rw [card,used,m,sizes _ jr,sizes _ hi]
  · push Not at mixed
    exact mono_seven R s cs sizes mixed

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I→Finset K}

/-- Append a small list of pairs when their usual one-at-a-time bounds suffice. -/
theorem plain {p : Pack R} (pairs : Finset I) (sep : Disjoint pairs p.rows)
    (size : ∀i∈pairs,(R i).card=2) (room : p.occupied.card+2*pairs.card ≤ 26) :
    ∃q : Pack R,q.rows=pairs∪p.rows ∧ q.occupied.card=p.occupied.card+2*pairs.card := by
  classical
  induction pairs using Finset.induction_on with
  | empty => exact ⟨p,by simp,by simp⟩
  | @insert i a fresh ih =>
    have cnt := card_insert_of_notMem fresh
    have small := size i (mem_insert_self ..)
    have ni : i∉p.rows := fun h=>disjoint_left.mp sep (mem_insert_self ..) h
    obtain ⟨q,rows,used⟩ := ih (sep.mono_left (subset_insert ..)) (fun j hj=>size j (mem_insert_of_mem hj)) (by omega)
    have nq : i∉q.rows := by simp [rows,fresh,ni]
    obtain ⟨u,away⟩ := any_shift q.occupied (R i) ((diff_le _ _).trans_lt (by
      change q.occupied.card*(R i).card<49
      rw [used,small]
      omega))
    refine ⟨q.put i nq u away,by change insert i q.rows=_; rw [rows,insert_union],?_⟩
    change (q.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint away,used,show (shift (R i) u).card=2 by simp [shift,small],cnt]
    omega

/-- Seven triple rows and up to three pair rows can all be translated apart. -/
theorem seven_three (R : I→Finset K) (T P : Finset I) (sep : Disjoint P T)
    (ts:T.card=7) (ps:P.card ≤ 3) (tri:∀i∈T,(R i).card=3) (pair:∀i∈P,(R i).card=2) :
    joint R (T∪P) := by
  classical
  obtain ⟨p,pr,used⟩ := seven R T ts tri
  have sepP : Disjoint P p.rows := pr ▸ sep
  by_cases atMost : P.card ≤ 2
  · obtain ⟨q,rows,_⟩ := plain P sepP pair (by omega)
    rw [pr,union_comm] at rows
    exact ⟨q.move,rows ▸ q.apart⟩
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1 < P.card)
    let a := P.erase i
    have ja : j∈a := mem_erase.mpr ⟨ne.symm,hj⟩
    let rem := a.erase j
    have remCard : rem.card=1 := by
      simp only [rem,a,card_erase_of_mem ja,card_erase_of_mem hi]
      omega
    have inside : rem⊆P := (erase_subset ..).trans (erase_subset ..)
    obtain ⟨q,rows,mass⟩ := plain rem (sepP.mono_left inside) (fun k hk=>pair k (inside hk)) (by omega)
    have ni : i∉q.rows := by
      rw [rows]
      rintro h
      rcases mem_union.mp h with hr|hp
      · exact notMem_erase i P (mem_of_mem_erase hr)
      · exact disjoint_left.mp sepP hi hp
    have nj : j∉q.rows := by
      rw [rows]
      rintro h
      rcases mem_union.mp h with hr|hp
      · exact notMem_erase j a hr
      · exact disjoint_left.mp sepP hj hp
    have ci := pair i hi
    have cj := pair j hj
    have b1:=diff_le q.occupied (R i)
    have b2:=diff_le q.occupied (R j)
    have b3:=diff_le (R j) (R i)
    rw [mass,used,remCard,ci] at b1
    rw [mass,used,remCard,cj] at b2
    rw [cj,ci] at b3
    obtain ⟨t,tr,_⟩ := append_two q i j ni nj ne (Or.inr (by omega))
    have allRows : t.rows=T∪P := by
      rw [tr,rows,pr,←insert_union,←insert_union,insert_comm,show insert j rem=a from insert_erase ja,
        show insert i a=P from insert_erase hi,union_comm]
    exact ⟨t.move,allRows ▸ t.apart⟩

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I]

/-- Six or fewer triples can be linked in sequence to save one offset apiece. -/
theorem linked_triples (R : I→Finset K) (s : Finset I) (small:s.card ≤ 6)
    (sizes:∀i∈s,(R i).card=3) (A : Finset K) (card:A.card=2)
    (a b:K) (ha:a∈A) (hb:b∈A) (step:unitStep (b-a)) :
    ∃p : Pack R,p.rows=s ∧ p.occupied.card=3*s.card ∧ (diff p.occupied A).card ≤ 5*s.card+1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Pack.empty R,rfl,by simp [Pack.empty],by simp [Pack.empty,diff]⟩
  | @insert i s fresh ih =>
    have cnt := card_insert_of_notMem fresh
    have tri := sizes i (mem_insert_self ..)
    obtain ⟨p,rows,occ,charge⟩ := ih (by omega) (fun j hj=>sizes j (mem_insert_of_mem hj))
    have get : ∃u, Disjoint p.occupied (shift (R i) u) ∧
        (diff (p.occupied∪shift (R i) u) A).card ≤ 5*(s.card+1)+1 := by
      by_cases empty : p.occupied=∅
      · refine ⟨0,by simp [empty],?_⟩
        have bound := diff_le (shift (R i) 0) A
        rw [show (shift (R i) 0).card=3 from (card_map _).trans tri,card] at bound
        simp only [empty,empty_union]
        omega
      · obtain ⟨u,away,less⟩ := save_link p.occupied (R i) A (nonempty_iff_ne_empty.mpr empty)
          (card_pos.mp (by omega)) (by rw [occ,tri]; omega) a b ha hb step
        rw [tri,card] at less
        exact ⟨u,away,by omega⟩
    obtain ⟨u,away,less⟩ := get
    let q := p.put i (rows ▸ fresh) u away
    refine ⟨q,congrArg (insert i) rows,?_,by change (diff (p.occupied∪shift (R i) u) A).card ≤ _; simpa only [cnt] using less⟩
    change (p.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint away,cnt,occ,show (shift (R i) u).card=3 by simp [shift,tri]]
    omega

private theorem linked_pairs {R : I→Finset K} (p : Pack R) (s : Finset I) (sep : Disjoint s p.rows)
    (old:p.occupied.Nonempty) (room: p.occupied.card+2*s.card ≤ 26)
    (pair:∀i∈s,(R i).card=2) (A B : Finset K) (ca:A.card=2) (cb:B.card=2)
    (a b : K) (ha:a∈B) (hb:b∈B) (step:unitStep (b-a)) :
    ∃q : Pack R,q.rows=s∪p.rows ∧ q.occupied.card=p.occupied.card+2*s.card ∧
      (diff q.occupied A).card≤(diff p.occupied A).card+4*s.card ∧
      (diff q.occupied B).card≤(diff p.occupied B).card+3*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,by simp,by simp,by simp,by simp⟩
  | @insert i s fresh ih =>
    have cnt := card_insert_of_notMem fresh
    have sz:=pair i (mem_insert_self ..)
    obtain ⟨q,rows,occ,chargeA,chargeB⟩ := ih (sep.mono_left (subset_insert ..)) (by omega)
      (fun j hj=>pair j (mem_insert_of_mem hj))
    have pos:=card_pos.mpr old
    have ni : i∉p.rows := fun h=>disjoint_left.mp sep (mem_insert_self ..) h
    have nq : i∉q.rows := by simp [rows,fresh,ni]
    obtain ⟨u,away,win⟩:=save_link q.occupied (R i) B (card_pos.mp (by omega))
      (card_pos.mp (by omega)) (by rw [sz,occ]; omega) a b ha hb step
    have plain:=add_forbidden q.occupied (shift (R i) u) A
    have cost:=diff_le (shift (R i) u) A
    rw [show (shift (R i) u).card=2 by simp [shift,sz],ca] at cost
    rw [sz,cb] at win
    refine ⟨q.put i nq u away,by change insert i q.rows=_; rw [rows,insert_union],?_,?_,?_⟩
    · change (q.occupied∪shift (R i) u).card=_
      rw [card_union_of_disjoint away,occ,show (shift (R i) u).card=2 by simp [shift,sz],cnt]
      omega
    · change (diff (q.occupied∪shift (R i) u) A).card ≤ _; omega
    · change (diff (q.occupied∪shift (R i) u) B).card ≤ _; omega

/-- Two reserve pairs with unit differences suffice when there are five or six triples. -/
theorem mixed_units (R:I→Finset K) (T P:Finset I) (sep:Disjoint P T)
    (tj:T.card=5 ∨ T.card=6) (count:P.card+2*T.card ≤ 17)
    (tri:∀i∈T,(R i).card=3) (pair:∀i∈P,(R i).card=2)
    (i j:I) (hi:i∈P) (hj:j∈P) (ne:i≠j)
    (a b c d:K) (ha:a∈R i) (hb:b∈R i) (hc:c∈R j) (hd:d∈R j)
    (first:unitStep (b-a)) (last:unitStep (d-c)) : joint R (T∪P) := by
  classical
  obtain ⟨p,rows,used,charge⟩:=linked_triples R T (by omega) tri (R i) (pair _ hi) a b ha hb first
  let rest:=(P.erase i).erase j
  have jr:j∈P.erase i:=mem_erase.mpr ⟨ne.symm,hj⟩
  have sub : rest⊆P := (erase_subset ..).trans (erase_subset ..)
  have len : rest.card=P.card-2 := by simp [rest,card_erase_of_mem jr,card_erase_of_mem hi]; omega
  have dp : Disjoint rest p.rows := rows ▸ sep.mono_left sub
  have bs:=diff_le p.occupied (R j)
  rw [used,pair _ hj] at bs
  obtain ⟨q,qr,qu,estA,estB⟩:=linked_pairs p rest dp (card_pos.mp (by omega)) (by omega)
    (fun k hk=>pair k (sub hk)) (R i) (R j) (pair _ hi) (pair _ hj) c d hc hd last
  have fi:i∉q.rows := by
    rw [qr,rows];intro h;rcases mem_union.mp h with r|t
    · exact notMem_erase i P (mem_of_mem_erase r)
    · exact disjoint_left.mp sep hi t
  have fj:j∉q.rows := by
    rw [qr,rows];intro h;rcases mem_union.mp h with r|t
    · exact notMem_erase j (P.erase i) r
    · exact disjoint_left.mp sep hj t
  have lim:=diff_le (R j) (R i)
  rw [pair _ hj,pair _ hi] at lim
  obtain ⟨t,tr,_⟩:=append_two q i j fi fj ne (Or.inr (by omega))
  have allRows : t.rows=T∪P := by
    rw [tr,qr,rows,←insert_union,←insert_union,insert_comm,
      show insert j rest=P.erase i from insert_erase jr,insert_erase hi,union_comm]
  exact ⟨t.move,allRows ▸ t.apart⟩

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal
open ToroidalSide49Layers
private abbrev C := Fin 7

private def capacity (u:ℕ) := min 3 (4-u)
private def tone (r:C) (i:C) := if i=r then 2 else 0
private theorem mono_rot : ∀r:C, canon (List.ofFn (tone r))=ToroidalSide49Pairs.mono := by decide +kernel
private theorem from_pair : ∀x y:K,x≠y → ¬unitStep (y-x) →
    canon (counts 7 {x,y})=ToroidalSide49Pairs.mono := by unfold unitStep; decide +kernel

private theorem internal_type (A : Finset K) (sz:A.card=2)
    (small : ∀a∈A,∀b∈A,¬unitStep (b-a)) :
    canon (counts 7 A)=ToroidalSide49Pairs.mono := by
  obtain ⟨x,y,ne,eq⟩:=Finset.card_eq_two.mp sz
  rw [eq]
  exact from_pair x y ne (small x (by simp [eq]) y (by simp [eq]))

private theorem keep (A : Finset K) (r:C) (cnt:counts 7 A=List.ofFn (tone r))
    (x:K) (hx:x∈A) : ToroidalPrimeFibers.residue 7 7 x=r := by
  let u:=ToroidalPrimeFibers.residue 7 7 x
  by_contra no
  have whole : ToroidalPrimeFibers.counts 7 7 A=tone r := List.ofFn_injective ((ofFn_counts A).trans cnt)
  have eq : (ToroidalPrimeFibers.layer 7 7 A u).card=0 := (congrFun whole u).trans (if_neg no)
  have h : x∈ToroidalPrimeFibers.layer 7 7 A u := mem_filter.mpr ⟨hx,rfl⟩
  have pos := card_pos.mpr (show (ToroidalPrimeFibers.layer 7 7 A u).Nonempty from ⟨x,h⟩)
  exact (Nat.ne_of_gt pos) eq

/-- With M occupied sites, any list of internal pairs of size at most (84−3M)/4
fits. Each residue containing u old sites independently takes min(3,4−u) pairs. -/
theorem internal_after (R : K→Finset K) (p : Pack R) (P : Finset K)
    (free : Disjoint P p.rows) (pair : ∀i∈P,(R i).card=2)
    (mono : ∀i∈P,∀a∈R i,∀b∈R i,¬unitStep (b-a))
    (room : 4*P.card+3*p.occupied.card ≤ 84) : joint R (P∪p.rows) := by
  classical
  let old:=p.occupied
  let used:=ToroidalPrimeFibers.counts 7 7 old
  have sumUsed : (∑r,used r)=old.card := by
    rw [←List.sum_ofFn]
    exact (congrArg List.sum (ofFn_counts old)).trans (counts_sum 7 (by decide) old)
  have enough : P.card≤∑r,capacity (used r) := by
    have num (u:ℕ) : 12 ≤ 4*capacity u+3*u := by unfold capacity; omega
    have add:=Finset.sum_le_sum (s:= (univ : Finset C)) (fun r _=>num (used r))
    simp only [sum_const,card_univ,Fintype.card_fin, nsmul_eq_mul,sum_add_distrib,←Finset.mul_sum,sumUsed] at add
    change 4*P.card+3*old.card ≤ 84 at room
    have cmp : 4*P.card+3*old.card ≤ 4*(∑r:C,capacity (used r))+3*old.card := room.trans add
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right cmp) (by decide)
  let Slots:= (r:C) × Fin (capacity (used r))
  obtain ⟨assign⟩ := Function.Embedding.nonempty_of_card_le (α:=P) (β:=Slots)
    (by simpa [Slots,Fintype.card_sigma] using enough)
  let tag (i:K) := if hi:i∈P then (assign ⟨i,hi⟩).1 else 0
  let group (r:C) := P.filter (fun i=>tag i=r)
  have limit (r:C) : (group r).card ≤ capacity (used r) := by
    let f (i:group r) : Fin (capacity (used r)) :=
      let member:=mem_filter.mp i.property
      let z:=assign ⟨i.val,member.1⟩
      Fin.cast (congrArg (fun v=>capacity (used v)) (by simpa [tag,member.1] using member.2 : z.1=r)) z.2
    have inj : Function.Injective f := by
      intro i j same
      have hi:=mem_filter.mp i.property
      have hj:=mem_filter.mp j.property
      have ei : (assign ⟨i.val,hi.1⟩).1=r := by simpa [tag,hi.1] using hi.2
      have ej : (assign ⟨j.val,hj.1⟩).1=r := by simpa [tag,hj.1] using hj.2
      have eqVal : (assign ⟨i.val,hi.1⟩).2.val=(assign ⟨j.val,hj.1⟩).2.val := congrArg Fin.val same
      have eqS : assign ⟨i.val,hi.1⟩=assign ⟨j.val,hj.1⟩ := Sigma.ext (ei.trans ej.symm) (by
        exact (Fin.heq_ext_iff (congrArg (fun w=>capacity (used w)) (ei.trans ej.symm))).mpr eqVal)
      exact Subtype.ext (congrArg (fun k:P=>k.val) (assign.injective eqS))
    simpa using Fintype.card_le_of_injective f inj
  have one (r:C) : ∃h : K→K, (∀i∈group r,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈group r,∀j∈group r,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈group r,∀x∈shift (R i) (h i),ToroidalPrimeFibers.residue 7 7 x=r := by
    by_cases empty : group r=∅
    · exact ⟨fun _=>0,by simp [empty],by simp [empty],by simp [empty]⟩
    have sz := limit r
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have prod : dot (List.ofFn (tone r)) (counts 7 old)=2*used r := by
      rw [←ofFn_counts,ofFn_dot]
      simp [tone,ToroidalPrimeFibers.dot,used]
    have self : dot (List.ofFn (tone r)) (List.ofFn (tone r))=4 := by
      rw [ofFn_dot]
      simp [tone,ToroidalPrimeFibers.dot]
    have yes : permitted 7 (counts 7 old) (List.ofFn (tone r)) (group r).card=true := by
      apply decide_eq_true
      rw [prod,self]
      simp only [List.length_ofFn]
      change True ∧ 0<(group r).card ∧ True ∧ 2*used r+((group r).card-1)*2<7 ∧ ((group r).card=1 ∨ (group r).card*2<7)
      have a : (group r).card ≤ 3 := sz.trans (min_le_left ..)
      have b : (group r).card ≤ 4-used r := sz.trans (min_le_right ..)
      have arithmetic (u k : ℕ) (p0:0 < k) (a0:k ≤ 3) (b0:k ≤ 4-u) : 2*u+(k-1)*2<7 ∧ k*2<7 := by omega
      have both:=arithmetic (used r) _ pos a b
      exact ⟨True.intro,pos,True.intro,both.1,Or.inr both.2⟩
    obtain ⟨h,away,apart,counts⟩ := batch R (group r) old (List.ofFn (tone r)) (fun i hi=>
      (internal_type _ (pair _ (mem_filter.mp hi).1) (mono _ (mem_filter.mp hi).1)).trans (mono_rot r).symm) yes
    exact ⟨h,away,apart,fun i hi=>keep _ r (counts i hi)⟩
  choose h away apart location using one
  let g (i:K):=if i∈P then h (tag i) i else p.move i
  have grp (i:K) (hi:i∈P) : i∈group (tag i) := mem_filter.mpr ⟨hi,rfl⟩
  refine ⟨g,fun i hi j hj ne=>?_⟩
  rcases mem_union.mp hi with ip|ir <;> rcases mem_union.mp hj with jp|jr
  · simp only [g,if_pos ip,if_pos jp]
    by_cases eq:tag i=tag j
    · rw [←eq]
      exact apart _ _ (grp _ ip) _ (eq ▸ grp _ jp) ne
    · exact disjoint_left.mpr (fun z za zb=>eq ((location _ _ (grp _ ip) _ za).symm.trans (location _ _ (grp _ jp) _ zb)))
  · have nj : j∉P := fun m=>disjoint_left.mp free m jr
    simpa only [g,if_pos ip,if_neg nj] using ((away _ _ (grp _ ip)).mono_left (p.kept _ jr)).symm
  · have ni : i∉P := fun m=>disjoint_left.mp free m ir
    simpa only [g,if_neg ni,if_pos jp] using (away _ _ (grp _ jp)).mono_left (p.kept _ ir)
  · have ni : i∉P := fun m=>disjoint_left.mp free m ir
    have nj : j∉P := fun m=>disjoint_left.mp free m jr
    simpa only [g,if_neg ni,if_neg nj] using p.apart _ ir _ jr ne

end ToroidalSide49Packing

namespace ToroidalSide49Packing
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal

/-- For five or six triples, every mixed row family in the side-49 budget packs. -/
theorem five_six (R:K→Finset K) (T P:Finset K) (sep:Disjoint P T)
    (tj:T.card=5 ∨ T.card=6) (count:P.card+2*T.card ≤ 17)
    (tri:∀i∈T,(R i).card=3) (pair:∀i∈P,(R i).card=2) : joint R (T∪P) := by
  classical
  let U := P.filter (fun i=>∃a∈R i,∃b∈R i,unitStep (b-a))
  have sub : U⊆P := filter_subset .. 
  by_cases many : 1 < U.card
  · obtain ⟨i,hi,j,hj,ne⟩:=one_lt_card.mp many
    obtain ⟨ip,a,ha,b,hb,ab⟩:=mem_filter.mp hi
    obtain ⟨jp,c,hc,d,hd,cd⟩:=mem_filter.mp hj
    exact mixed_units R T P sep tj count tri pair i j ip jp ne a b c d ha hb hc hd ab cd
  · obtain ⟨p,rows,used,_⟩:=linked_triples R T (by omega) tri ({0,1} : Finset K) (by decide)
      0 1 (by decide) (by decide) (by decide : (1-0:K).val%7≠0)
    have clear : Disjoint U p.rows := rows ▸ sep.mono_left sub
    obtain ⟨q,qr,qu⟩:=plain U clear (fun i hi=>pair _ (sub hi)) (by omega)
    let M:=P\U
    have mp : M⊆P := sdiff_subset
    have away : Disjoint M q.rows := by
      rw [qr,rows]
      apply disjoint_left.mpr
      intro i hi hj
      rcases mem_union.mp hj with a|b
      · exact (mem_sdiff.mp hi).2 a
      · exact disjoint_left.mp sep (mp hi) b
    have mono : ∀i∈M,∀a∈R i,∀b∈R i,¬unitStep (b-a) := by
      intro i hi a ha b hb unit
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mp hi,a,ha,b,hb,unit⟩)
    have len : M.card ≤ P.card:=card_le_card mp
    have fit := internal_after R q M away (fun i hi=>pair _ (mp hi)) mono (by omega)
    have eq : M∪q.rows=T∪P := by
      rw [qr,rows,←union_assoc,show M∪U=P from sdiff_union_of_subset sub,union_comm]
    exact eq ▸ fit

end ToroidalSide49Packing

namespace ToroidalSide49Pairs

open ToroidalSide49Layers

private def p0 : Policy := ([3,12,3,6], [(vec19,6),(vec12,1),(vec4,6),(vec15,1),(vec6,6),(vec22,1),(vec27,3)])

private def p1 : Policy := ([3,6,12,3], [(vec12,6),(vec17,1),(vec18,6),(vec11,1),(vec1,6),(vec24,1),(vec27,3)])

private def p2 : Policy := ([3,3,6,12], [(vec17,6),(vec19,1),(vec10,6),(vec8,1),(vec7,6),(vec21,1),(vec27,3)])

private def p3 : Policy := ([9,3,5,7], [(vec24,6),(vec23,1),(vec13,1),(vec12,5),(vec19,1),(vec20,3),(vec4,1),(vec0,3),(vec2,3)])

private def p4 : Policy := ([9,7,3,5], [(vec21,6),(vec26,1),(vec3,1),(vec17,5),(vec12,1),(vec14,3),(vec18,1),(vec2,3),(vec9,3)])

private def p5 : Policy := ([9,5,7,3], [(vec22,6),(vec25,1),(vec16,1),(vec19,5),(vec17,1),(vec5,3),(vec10,1),(vec9,3),(vec0,3)])

private def p6 : Policy := ([3,13,6,2], [(vec8,6),(vec6,1),(vec1,6),(vec11,1),(vec25,6),(vec26,1),(vec20,3)])

private def p7 : Policy := ([3,2,13,6], [(vec15,6),(vec1,1),(vec7,6),(vec8,1),(vec23,6),(vec25,1),(vec14,3)])

private def p8 : Policy := ([3,6,2,13], [(vec11,6),(vec7,1),(vec6,6),(vec15,1),(vec26,6),(vec23,1),(vec5,3)])

private def p9 : Policy := ([8,2,3,11], [(vec16,5),(vec1,1),(vec18,2),(vec9,2),(vec13,1),(vec22,1),(vec23,6),(vec14,3),(vec0,3)])

private def p10 : Policy := ([8,11,2,3], [(vec13,5),(vec7,1),(vec10,2),(vec0,2),(vec3,1),(vec24,1),(vec26,6),(vec5,3),(vec2,3)])

private def p11 : Policy := ([8,3,11,2], [(vec3,5),(vec6,1),(vec4,2),(vec2,2),(vec16,1),(vec21,1),(vec25,6),(vec20,3),(vec9,3)])

private def p12 : Policy := ([13,2,3,6], [(vec17,6),(vec0,3),(vec1,1),(vec12,1),(vec18,1),(vec2,3),(vec13,1),(vec14,2),(vec25,1),(vec27,3),(vec9,2)])

private def p13 : Policy := ([13,6,2,3], [(vec19,6),(vec2,3),(vec7,1),(vec17,1),(vec10,1),(vec9,3),(vec3,1),(vec5,2),(vec23,1),(vec27,3),(vec0,2)])

private def p14 : Policy := ([13,3,6,2], [(vec12,6),(vec9,3),(vec6,1),(vec19,1),(vec4,1),(vec0,3),(vec16,1),(vec20,2),(vec26,1),(vec27,3),(vec2,2)])

private def p15 : Policy := ([7,8,7,2], [(vec25,5),(vec13,2),(vec8,5),(vec17,2),(vec22,2),(vec20,2),(vec2,2),(vec1,1),(vec0,3)])

private def p16 : Policy := ([7,2,8,7], [(vec23,5),(vec3,2),(vec15,5),(vec19,2),(vec24,2),(vec14,2),(vec9,2),(vec7,1),(vec2,3)])

private def p17 : Policy := ([7,7,2,8], [(vec26,5),(vec16,2),(vec11,5),(vec12,2),(vec21,2),(vec5,2),(vec0,2),(vec6,1),(vec9,3)])

private def p18 : Policy := ([3,6,6,9], [(vec13,6),(vec6,1),(vec3,6),(vec23,1),(vec11,1),(vec16,6),(vec27,3)])

private def p19 : Policy := ([3,9,6,6], [(vec3,6),(vec1,1),(vec16,6),(vec26,1),(vec8,1),(vec13,6),(vec27,3)])

private def p20 : Policy := ([3,6,9,6], [(vec16,6),(vec7,1),(vec13,6),(vec25,1),(vec15,1),(vec3,6),(vec27,3)])

private def p21 : Policy := ([3,17,2,2], [(vec19,6),(vec10,1),(vec21,6),(vec18,1),(vec23,1),(vec8,5),(vec7,1),(vec2,3)])

private def p22 : Policy := ([3,2,17,2], [(vec12,6),(vec4,1),(vec22,6),(vec10,1),(vec26,1),(vec15,5),(vec6,1),(vec9,3)])

private def p23 : Policy := ([3,2,2,17], [(vec17,6),(vec18,1),(vec24,6),(vec4,1),(vec25,1),(vec11,5),(vec1,1),(vec0,3)])

private def p24 : Policy := ([3,11,1,9], [(vec26,6),(vec16,1),(vec23,1),(vec4,5),(vec7,1),(vec6,6),(vec10,1),(vec14,3)])

private def p25 : Policy := ([3,9,11,1], [(vec25,6),(vec13,1),(vec26,1),(vec18,5),(vec6,1),(vec1,6),(vec4,1),(vec5,3)])

private def p26 : Policy := ([3,1,9,11], [(vec23,6),(vec3,1),(vec25,1),(vec10,5),(vec1,1),(vec7,6),(vec18,1),(vec20,3)])

private def p27 : Policy := ([11,1,9,3], [(vec9,2),(vec25,6),(vec21,1),(vec0,3),(vec11,1),(vec18,3),(vec20,1),(vec17,2),(vec2,3),(vec5,2)])

private def p28 : Policy := ([11,3,1,9], [(vec0,2),(vec23,6),(vec22,1),(vec2,3),(vec8,1),(vec10,3),(vec14,1),(vec19,2),(vec9,3),(vec20,2)])

private def p29 : Policy := ([11,9,3,1], [(vec2,2),(vec26,6),(vec24,1),(vec9,3),(vec15,1),(vec4,3),(vec5,1),(vec12,2),(vec0,3),(vec14,2)])

private def p30 : Policy := ([7,12,4,1], [(vec14,2),(vec25,2),(vec11,1),(vec21,5),(vec4,6),(vec15,2),(vec8,1),(vec9,3),(vec20,2)])

private def p31 : Policy := ([7,1,12,4], [(vec5,2),(vec23,2),(vec8,1),(vec22,5),(vec18,6),(vec11,2),(vec15,1),(vec0,3),(vec14,2)])

private def p32 : Policy := ([7,4,1,12], [(vec20,2),(vec26,2),(vec15,1),(vec24,5),(vec10,6),(vec8,2),(vec11,1),(vec2,3),(vec5,2)])

private def p33 : Policy := ([5,3,6,9], [(vec25,5),(vec26,1),(vec17,6),(vec22,1),(vec13,2),(vec2,3),(vec9,1),(vec6,3),(vec0,1)])

private def p34 : Policy := ([5,9,3,6], [(vec23,5),(vec25,1),(vec19,6),(vec24,1),(vec3,2),(vec9,3),(vec0,1),(vec1,3),(vec2,1)])

private def p35 : Policy := ([5,6,9,3], [(vec26,5),(vec23,1),(vec12,6),(vec21,1),(vec16,2),(vec0,3),(vec2,1),(vec7,3),(vec9,1)])

private def p36 : Policy := ([2,4,14,3], [(vec22,5),(vec21,2),(vec7,2),(vec18,5),(vec19,2),(vec10,3),(vec3,2),(vec5,2)])

private def p37 : Policy := ([2,3,4,14], [(vec24,5),(vec22,2),(vec6,2),(vec10,5),(vec12,2),(vec4,3),(vec16,2),(vec20,2)])

private def p38 : Policy := ([2,14,3,4], [(vec21,5),(vec24,2),(vec1,2),(vec4,5),(vec17,2),(vec18,3),(vec13,2),(vec14,2)])

private def p39 : Policy := ([2,4,9,8], [(vec25,6),(vec11,1),(vec23,1),(vec17,6),(vec15,1),(vec1,4),(vec7,2),(vec9,2)])

private def p40 : Policy := ([2,8,4,9], [(vec23,6),(vec8,1),(vec26,1),(vec19,6),(vec11,1),(vec7,4),(vec6,2),(vec0,2)])

private def p41 : Policy := ([2,9,8,4], [(vec26,6),(vec15,1),(vec25,1),(vec12,6),(vec8,1),(vec6,4),(vec1,2),(vec2,2)])

private def p42 : Policy := ([16,1,5,1], [(vec2,2),(vec22,2),(vec27,2),(vec24,1),(vec9,3),(vec1,1),(vec0,3),(vec5,2),(vec20,3),(vec12,3),(vec14,1)])

private def p43 : Policy := ([16,1,1,5], [(vec9,2),(vec24,2),(vec27,2),(vec21,1),(vec0,3),(vec7,1),(vec2,3),(vec20,2),(vec14,3),(vec17,3),(vec5,1)])

private def p44 : Policy := ([16,5,1,1], [(vec0,2),(vec21,2),(vec27,2),(vec22,1),(vec2,3),(vec6,1),(vec9,3),(vec14,2),(vec5,3),(vec19,3),(vec20,1)])

private def p45 : Policy := ([7,13,0,4], [(vec26,6),(vec24,1),(vec9,3),(vec17,1),(vec5,2),(vec4,2),(vec1,5),(vec10,2),(vec14,2)])

private def p46 : Policy := ([7,4,13,0], [(vec25,6),(vec21,1),(vec0,3),(vec19,1),(vec20,2),(vec18,2),(vec7,5),(vec4,2),(vec5,2)])

private def p47 : Policy := ([7,0,4,13], [(vec23,6),(vec22,1),(vec2,3),(vec12,1),(vec14,2),(vec10,2),(vec6,5),(vec18,2),(vec20,2)])

private def p48 : Policy := ([6,5,8,4], [(vec22,5),(vec16,2),(vec24,2),(vec8,4),(vec20,2),(vec19,1),(vec12,2),(vec3,1),(vec0,3),(vec14,1)])

private def p49 : Policy := ([6,4,5,8], [(vec24,5),(vec13,2),(vec21,2),(vec15,4),(vec14,2),(vec12,1),(vec17,2),(vec16,1),(vec2,3),(vec5,1)])

private def p50 : Policy := ([6,8,4,5], [(vec21,5),(vec3,2),(vec22,2),(vec11,4),(vec5,2),(vec17,1),(vec19,2),(vec13,1),(vec9,3),(vec20,1)])

private def p51 : Policy := ([2,9,1,11], [(vec23,6),(vec12,1),(vec19,5),(vec10,1),(vec16,2),(vec1,4),(vec6,2),(vec9,2)])

private def p52 : Policy := ([2,11,9,1], [(vec26,6),(vec17,1),(vec12,5),(vec4,1),(vec13,2),(vec7,4),(vec1,2),(vec0,2)])

private def p53 : Policy := ([2,1,11,9], [(vec25,6),(vec19,1),(vec17,5),(vec18,1),(vec3,2),(vec6,4),(vec7,2),(vec2,2)])

private def p54 : Policy := ([2,6,4,11], [(vec16,5),(vec26,2),(vec7,2),(vec27,2),(vec23,1),(vec8,4),(vec12,2),(vec6,1),(vec10,4)])

private def p55 : Policy := ([2,11,6,4], [(vec13,5),(vec25,2),(vec6,2),(vec27,2),(vec26,1),(vec15,4),(vec17,2),(vec1,1),(vec4,4)])

private def p56 : Policy := ([2,4,11,6], [(vec3,5),(vec23,2),(vec1,2),(vec27,2),(vec25,1),(vec11,4),(vec19,2),(vec7,1),(vec18,4)])

private def p57 : Policy := ([10,7,5,1], [(vec27,1),(vec0,3),(vec14,3),(vec6,1),(vec19,1),(vec8,6),(vec20,3),(vec22,5)])

private def p58 : Policy := ([10,1,7,5], [(vec27,1),(vec2,3),(vec5,3),(vec1,1),(vec12,1),(vec15,6),(vec14,3),(vec24,5)])

private def p59 : Policy := ([10,5,1,7], [(vec27,1),(vec9,3),(vec20,3),(vec7,1),(vec17,1),(vec11,6),(vec5,3),(vec21,5)])

private def p60 : Policy := ([6,15,1,1], [(vec19,6),(vec2,2),(vec25,1),(vec17,1),(vec1,3),(vec8,6),(vec27,3),(vec0,1)])

private def p61 : Policy := ([6,1,15,1], [(vec12,6),(vec9,2),(vec23,1),(vec19,1),(vec7,3),(vec15,6),(vec27,3),(vec2,1)])

private def p62 : Policy := ([6,1,1,15], [(vec17,6),(vec0,2),(vec26,1),(vec12,1),(vec6,3),(vec11,6),(vec27,3),(vec9,1)])

private def p63 : Policy := ([1,15,5,1], [(vec8,6),(vec23,1),(vec25,1),(vec19,6),(vec22,4),(vec1,3),(vec0,1)])

private def p64 : Policy := ([1,1,15,5], [(vec15,6),(vec26,1),(vec23,1),(vec12,6),(vec24,4),(vec7,3),(vec2,1)])

private def p65 : Policy := ([1,5,1,15], [(vec11,6),(vec25,1),(vec26,1),(vec17,6),(vec21,4),(vec6,3),(vec9,1)])

private def p66 : Policy := ([2,15,0,6], [(vec21,5),(vec26,2),(vec17,5),(vec1,1),(vec6,1),(vec4,1),(vec2,2),(vec13,6)])

private def p67 : Policy := ([2,6,15,0], [(vec22,5),(vec25,2),(vec19,5),(vec7,1),(vec1,1),(vec18,1),(vec9,2),(vec3,6)])

private def p68 : Policy := ([2,0,6,15], [(vec24,5),(vec23,2),(vec12,5),(vec6,1),(vec7,1),(vec10,1),(vec0,2),(vec16,6)])

private def p69 : Policy := ([18,0,3,2], [(vec0,3),(vec5,3),(vec9,2),(vec18,3),(vec23,1),(vec14,3),(vec27,3),(vec11,1),(vec2,3),(vec20,1)])

private def p70 : Policy := ([18,2,0,3], [(vec2,3),(vec20,3),(vec0,2),(vec10,3),(vec26,1),(vec5,3),(vec27,3),(vec8,1),(vec9,3),(vec14,1)])

private def p71 : Policy := ([18,3,2,0], [(vec9,3),(vec14,3),(vec2,2),(vec4,3),(vec25,1),(vec20,3),(vec27,3),(vec15,1),(vec0,3),(vec5,1)])

private def p72 : Policy := ([4,10,2,7], [(vec1,3),(vec2,1),(vec7,2),(vec13,5),(vec19,2),(vec0,1),(vec17,5),(vec23,2),(vec27,2)])

private def p73 : Policy := ([4,7,10,2], [(vec7,3),(vec9,1),(vec6,2),(vec3,5),(vec12,2),(vec2,1),(vec19,5),(vec26,2),(vec27,2)])

private def p74 : Policy := ([4,2,7,10], [(vec6,3),(vec0,1),(vec1,2),(vec16,5),(vec17,2),(vec9,1),(vec12,5),(vec25,2),(vec27,2)])

private def p75 : Policy := ([4,5,2,12], [(vec11,6),(vec7,1),(vec12,1),(vec17,6),(vec0,1),(vec21,5),(vec9,3)])

private def p76 : Policy := ([4,12,5,2], [(vec8,6),(vec6,1),(vec17,1),(vec19,6),(vec2,1),(vec22,5),(vec0,3)])

private def p77 : Policy := ([4,2,12,5], [(vec15,6),(vec1,1),(vec19,1),(vec12,6),(vec9,1),(vec24,5),(vec2,3)])

private def p78 : Policy := ([14,2,7,1], [(vec3,2),(vec3,3),(vec9,3),(vec15,2),(vec23,1),(vec20,2),(vec4,1),(vec13,1),(vec2,3),(vec14,3),(vec27,3)])

private def p79 : Policy := ([14,1,2,7], [(vec16,2),(vec16,3),(vec0,3),(vec11,2),(vec26,1),(vec14,2),(vec18,1),(vec3,1),(vec9,3),(vec5,3),(vec27,3)])

private def p80 : Policy := ([14,7,1,2], [(vec13,2),(vec13,3),(vec2,3),(vec8,2),(vec25,1),(vec5,2),(vec10,1),(vec16,1),(vec0,3),(vec20,3),(vec27,3)])

private def p81 : Policy := ([3,1,1,19], [(vec24,6),(vec7,1),(vec16,6),(vec17,1),(vec5,3),(vec21,1),(vec10,6)])

private def p82 : Policy := ([3,19,1,1], [(vec21,6),(vec6,1),(vec13,6),(vec19,1),(vec20,3),(vec22,1),(vec4,6)])

private def p83 : Policy := ([3,1,19,1], [(vec22,6),(vec1,1),(vec3,6),(vec12,1),(vec14,3),(vec24,1),(vec18,6)])

private def p84 : Policy := ([5,5,6,7], [(vec22,6),(vec26,1),(vec4,1),(vec17,5),(vec19,1),(vec8,1),(vec6,2),(vec0,2),(vec9,1),(vec13,1),(vec14,2)])

private def p85 : Policy := ([5,7,5,6], [(vec24,6),(vec25,1),(vec18,1),(vec19,5),(vec12,1),(vec15,1),(vec1,2),(vec2,2),(vec0,1),(vec3,1),(vec5,2)])

private def p86 : Policy := ([5,6,7,5], [(vec21,6),(vec23,1),(vec10,1),(vec12,5),(vec17,1),(vec11,1),(vec7,2),(vec9,2),(vec2,1),(vec16,1),(vec20,2)])

private def p87 : Policy := ([10,5,4,4], [(vec2,2),(vec1,3),(vec25,1),(vec6,4),(vec13,2),(vec18,1),(vec27,3),(vec14,1),(vec20,3),(vec12,2),(vec5,1)])

private def p88 : Policy := ([9,12,1,2], [(vec27,3),(vec24,1),(vec13,6),(vec1,6),(vec16,1),(vec3,1),(vec20,3),(vec5,3)])

private def p89 : Policy := ([9,2,12,1], [(vec27,3),(vec21,1),(vec3,6),(vec7,6),(vec13,1),(vec16,1),(vec14,3),(vec20,3)])

private def p90 : Policy := ([9,1,2,12], [(vec27,3),(vec22,1),(vec16,6),(vec6,6),(vec3,1),(vec13,1),(vec5,3),(vec14,3)])

private def p91 : Policy := ([8,1,9,6], [(vec12,6),(vec3,1),(vec6,5),(vec21,1),(vec18,2),(vec11,1),(vec27,3),(vec2,3),(vec20,2)])

private def p92 : Policy := ([8,6,1,9], [(vec17,6),(vec16,1),(vec1,5),(vec22,1),(vec10,2),(vec8,1),(vec27,3),(vec9,3),(vec14,2)])

private def p93 : Policy := ([8,9,6,1], [(vec19,6),(vec13,1),(vec7,5),(vec24,1),(vec4,2),(vec15,1),(vec27,3),(vec0,3),(vec5,2)])

private def p94 : Policy := ([14,4,6,0], [(vec3,5),(vec12,1),(vec20,3),(vec26,1),(vec14,3),(vec21,1),(vec8,1),(vec9,3),(vec1,1),(vec2,3),(vec27,2)])

private def p95 : Policy := ([14,0,4,6], [(vec16,5),(vec17,1),(vec14,3),(vec25,1),(vec5,3),(vec22,1),(vec15,1),(vec0,3),(vec7,1),(vec9,3),(vec27,2)])

private def p96 : Policy := ([14,6,0,4], [(vec13,5),(vec19,1),(vec5,3),(vec23,1),(vec20,3),(vec24,1),(vec11,1),(vec2,3),(vec6,1),(vec0,3),(vec27,2)])

private def p97 : Policy := ([3,1,7,13], [(vec11,6),(vec22,1),(vec10,1),(vec15,6),(vec24,6),(vec8,1),(vec5,3)])

private def p98 : Policy := ([3,13,1,7], [(vec8,6),(vec24,1),(vec4,1),(vec11,6),(vec21,6),(vec15,1),(vec20,3)])

private def p99 : Policy := ([3,7,13,1], [(vec15,6),(vec21,1),(vec18,1),(vec8,6),(vec22,6),(vec11,1),(vec14,3)])

private def p100 : Policy := ([2,4,7,10], [(vec7,5),(vec4,2),(vec23,5),(vec13,2),(vec10,5),(vec15,2),(vec20,2)])

private def p101 : Policy := ([2,10,4,7], [(vec6,5),(vec18,2),(vec26,5),(vec3,2),(vec4,5),(vec11,2),(vec14,2)])

private def p102 : Policy := ([2,7,10,4], [(vec1,5),(vec10,2),(vec25,5),(vec16,2),(vec18,5),(vec8,2),(vec5,2)])

private def p103 : Policy := ([2,1,3,16], [(vec27,2),(vec22,3),(vec17,6),(vec11,4),(vec8,1),(vec6,6)])

private def p104 : Policy := ([2,16,1,3], [(vec27,2),(vec24,3),(vec19,6),(vec8,4),(vec15,1),(vec1,6)])

private def p105 : Policy := ([2,3,16,1], [(vec27,2),(vec21,3),(vec12,6),(vec15,4),(vec11,1),(vec7,6)])

private def p106 : Policy := ([3,7,7,7], [(vec13,6),(vec6,1),(vec3,6),(vec19,1),(vec16,6),(vec22,1),(vec27,3)])

private def p107 : Policy := ([9,13,2,0], [(vec19,6),(vec5,3),(vec15,1),(vec21,6),(vec22,1),(vec8,1),(vec9,3),(vec2,3)])

private def p108 : Policy := ([9,0,13,2], [(vec12,6),(vec20,3),(vec11,1),(vec22,6),(vec24,1),(vec15,1),(vec0,3),(vec9,3)])

private def p109 : Policy := ([9,2,0,13], [(vec17,6),(vec14,3),(vec8,1),(vec24,6),(vec21,1),(vec11,1),(vec2,3),(vec0,3)])

private def p110 : Policy := ([3,1,13,7], [(vec10,6),(vec13,1),(vec3,1),(vec18,6),(vec5,3),(vec16,1),(vec22,6)])

private def p111 : Policy := ([3,7,1,13], [(vec4,6),(vec3,1),(vec16,1),(vec10,6),(vec20,3),(vec13,1),(vec24,6)])

private def p112 : Policy := ([3,13,7,1], [(vec18,6),(vec16,1),(vec13,1),(vec4,6),(vec14,3),(vec3,1),(vec21,6)])

private def p113 : Policy := ([21,1,2,0], [(vec26,1),(vec12,1),(vec7,1),(vec27,3),(vec20,3),(vec14,3),(vec9,3),(vec5,3),(vec2,3),(vec0,3)])

private def p114 : Policy := ([3,2,8,11], [(vec6,6),(vec13,1),(vec25,6),(vec15,1),(vec22,1),(vec16,5),(vec4,1),(vec5,3)])

private def p115 : Policy := ([3,11,2,8], [(vec1,6),(vec3,1),(vec23,6),(vec11,1),(vec24,1),(vec13,5),(vec18,1),(vec20,3)])

private def p116 : Policy := ([3,8,11,2], [(vec7,6),(vec16,1),(vec26,6),(vec8,1),(vec21,1),(vec3,5),(vec10,1),(vec14,3)])

private def p117 : Policy := ([3,3,0,18], [(vec11,6),(vec1,1),(vec6,6),(vec19,1),(vec8,1),(vec23,6),(vec20,3)])

private def p118 : Policy := ([3,18,3,0], [(vec8,6),(vec7,1),(vec1,6),(vec12,1),(vec15,1),(vec26,6),(vec14,3)])

private def p119 : Policy := ([3,0,18,3], [(vec15,6),(vec6,1),(vec7,6),(vec17,1),(vec11,1),(vec25,6),(vec5,3)])

private def p120 : Policy := ([3,2,11,7], [(vec6,6),(vec12,6),(vec1,1),(vec23,1),(vec22,5),(vec26,1),(vec20,3)])

private def p121 : Policy := ([3,7,2,11], [(vec1,6),(vec17,6),(vec7,1),(vec26,1),(vec24,5),(vec25,1),(vec14,3)])

private def p122 : Policy := ([3,11,7,2], [(vec7,6),(vec19,6),(vec6,1),(vec25,1),(vec21,5),(vec23,1),(vec5,3)])

private def p123 : Policy := ([3,12,5,3], [(vec1,6),(vec26,6),(vec6,1),(vec11,1),(vec17,1),(vec12,5),(vec9,3)])

private def p124 : Policy := ([3,3,12,5], [(vec7,6),(vec25,6),(vec1,1),(vec8,1),(vec19,1),(vec17,5),(vec0,3)])

private def p125 : Policy := ([3,5,3,12], [(vec6,6),(vec23,6),(vec7,1),(vec15,1),(vec12,1),(vec19,5),(vec2,3)])

private def plans : List Policy := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59,p60,p61,p62,p63,p64,p65,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78,p79,p80,p81,p82,p83,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97,p98,p99,p100,p101,p102,p103,p104,p105,p106,p107,p108,p109,p110,p111,p112,p113,p114,p115,p116,p117,p118,p119,p120,p121,p122,p123,p124,p125]

private def validP (p : Policy) : Bool := decide (freq (inventory p.2)=p.1) && run 7 (List.replicate 7 0) p.2

private theorem everyValid : ∀p∈plans, freq (inventory p.2)=p.1 ∧ run 7 (List.replicate 7 0) p.2=true := by
  have checked : plans.all validP=true := by decide +kernel
  intro p hp
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)
  exact ⟨of_decide_eq_true eq,ok⟩

private def tags0 : ℕ := 0x525252151515761515683f3f1568423f3f26262642060606262662427006067b0000006234340637370000181834347a37376500481818191929291313136573183319197429291313282828333363194966296a136a282879336f4301010114141412121236080808436301016614146a121236360808414324240138381427271264367d084141696924247c383827276402020225254175161616240707077827724a020225251717175316164040070735351a1a1a02612567171751535316774040076e35351a1a6144444467175151

private def tags1 : ℕ := 0x5215151515153f1515423f26152626060606262642060606000000003406063700000018343406373700001818191929131313004818181919292913131328281833191949292913132828283333010101011414121212120808084301010114141412121236080808242401013814142712123636080841432424013838142727020202020825411616160707070727274a0202022517171716161624070707351a1a1a020225251717175316164040070735351a1a1a02442544171751

private def tags2 : ℕ := 0x15151515151526151526060606262606060000000006060600000000340606370000001819190613130000181819190f13131300281818191929291313132811183301010101141212121208080801010101141412121212080808240101011414141212123608080824240101381414270202020202082516160701070707102702020202081717161616070707071a1a1a0202022517171716161624070707351a1a1a02022525171717

private def tags3 : ℕ := 0x1515151515150606062d0600000000060600000000060606000000001906061300000018190f0613130000181819190f131313001111180101010112121212080808010101011412121212080808010101011414121212120808082e0101011414140202020202020816070101070707100202020202081716160701070707101a02020202081717161616070707071a1a1a0202022f171717

private def tags4 : ℕ := 0x3c3c3c6b3c2d1e1e4c2d1e1e0a0a2d4c1e4c0a48485d4c4c222222220f0f0f3222222248490f0f55320411111123230f2355322211115c4923230530545454114b4b2e49232330543131314b20202e0b0b233056210321214b20202e4d0b4d4d10101021210909206d3d3d1f1f1f4d101021214a094b3e3e3d3d6c1f1f4d5b104a214a2f2f2f3e3e

private def tags5 : ℕ := 0x3c3c2d1e1e2d1e0a0a0a1e1e0a0a2d5d1e220a22220f0f0f222222220f0f0f3204041111230f0f2332041111112323050530322211115c2e232305303131311120200b0b0b2330210303212120202e0b0b231010100321090909202e1f0b1f1f10101021210909203e3d3d1f1f1f5b101021212f092f2f3e

private def tags6 : ℕ := 0x2d1e1e0a0a0a1e0a0a0a1e1d0a0a2d0f0f0f0a32320f0f0f040404110f0f0f32040411113005050530041111112e3005053031311111200b0b0b0530030303111c200b0b0b1010100303090909091f0b0b1b1010100331090909202e1f0b1f1f101010312f0909202f

private def tags7 : ℕ := 0x1e0a0a0a0a0a1d0a0a0a0f0f0a0a2d0f0f040404040f0f0f0404041105050505040411112e05050557041111110b0b050503030303111c0b0b0b05100303030909090b0b0b1010100303090909091f0b0b1b101010032f09090920

private def tags8 : ℕ := 0xa0a0a0a0a0a1d0a0a0a39040404043939040404040505050404043b0505050504043b3b0b050503030303031c0b0b05050303030309090b0b0b053a0303030909090b0b0b1b3a3a030309090909

private def tags9 : ℕ := 0x581d1d1d1d580404040439040404040505040404040505050404043b050503030303030359050503030303031c1b1b0505030303031c1c591b1b053a0303035a1c5a

private def tags10 : ℕ := 0x1d1d1d1d1d501d0d0d0d391d0d0d3b3939570d3b3b0e0e0e57571c1c4e0e0e570c0c0c1c1b1b0e1b3a0c0c1c1c1b1b1b1b3a3a0c4f1c1c

private def tags11 : ℕ := 0x1d1d1d0d0d0d1d0d0d0d5e1d0d0d600e0e0e0d1c1c0e0e0e0c0c0c0c1b0e0e1b0c0c0c1c1b1b0e1b5f0c0c1c1c

private def tags12 : ℕ := 0x500d0d0d0d0d5e0d0d0d0e0e0d0d600e0e0c0c0c0c0e0e0e0c0c0c0c4e0e0e5f0c0c0c4f

private def tags13 : ℕ := 0xd0d0d0d0d0d0e0d0d0d0e0c0c0c0c0e0e0c0c0c0c0e0e0e0c0c0c0c

private def tags14 : ℕ := 0x2c2c2c472c504e4e50462a2a4f2b2b2a2a454f2b2b

private def tags15 : ℕ := 0x2c2c2c472c462a2a2b2b2a2a452b2b

private def tags16 : ℕ := 0x2c2c2c2a2a2b2a2a2b2b

private def tags17 : ℕ := 0x464746454545

private def tags18 : ℕ := 0x464545

private def tags19 : ℕ := 0x71

private def testTags (a : ℕ) : ℕ→List (List ℕ)→Bool
  | _,[] => true
  | blob,t::rest =>
    decide (List.Forall₂ (·≤·) (a::t) (plans.getD (blob%256) ([],[])).1) &&
    (decide (blob%256 < plans.length) && testTags a (blob/256) rest)

private theorem test_sound (a blob : ℕ) (tails : List (List ℕ)) (ok : testTags a blob tails=true) :
    ∀v∈tails,∃p∈plans,List.Forall₂ (·≤·) (a::v) p.1 := by
  induction tails generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨room,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp good
    intro v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · exact ⟨_,by rw [List.getD_eq_getElem _ _ (of_decide_eq_true hk)]; exact List.getElem_mem _,of_decide_eq_true room⟩
    · exact ih _ rest v inside

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass0 : testTags 0 tags0 (parts 3 19)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass1 : testTags 1 tags1 (parts 3 18)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass2 : testTags 2 tags2 (parts 3 17)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass3 : testTags 3 tags3 (parts 3 16)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass4 : testTags 4 tags4 (parts 3 15)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass5 : testTags 5 tags5 (parts 3 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass6 : testTags 6 tags6 (parts 3 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass7 : testTags 7 tags7 (parts 3 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass8 : testTags 8 tags8 (parts 3 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass9 : testTags 9 tags9 (parts 3 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass10 : testTags 10 tags10 (parts 3 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass11 : testTags 11 tags11 (parts 3 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass12 : testTags 12 tags12 (parts 3 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass13 : testTags 13 tags13 (parts 3 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass14 : testTags 14 tags14 (parts 3 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass15 : testTags 15 tags15 (parts 3 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass16 : testTags 16 tags16 (parts 3 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass17 : testTags 17 tags17 (parts 3 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass18 : testTags 18 tags18 (parts 3 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pass19 : testTags 19 tags19 (parts 3 0)=true := by decide +kernel

private theorem everyCovered (v : List ℕ) (mem : v∈parts 4 19) :
    ∃p∈plans,List.Forall₂ (·≤·) v p.1 := by
  change v ∈ (List.range 20).flatMap (fun a=>(parts 3 (19-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp ha
  interval_cases a
  · exact test_sound _ _ _ pass0 r hr
  · exact test_sound _ _ _ pass1 r hr
  · exact test_sound _ _ _ pass2 r hr
  · exact test_sound _ _ _ pass3 r hr
  · exact test_sound _ _ _ pass4 r hr
  · exact test_sound _ _ _ pass5 r hr
  · exact test_sound _ _ _ pass6 r hr
  · exact test_sound _ _ _ pass7 r hr
  · exact test_sound _ _ _ pass8 r hr
  · exact test_sound _ _ _ pass9 r hr
  · exact test_sound _ _ _ pass10 r hr
  · exact test_sound _ _ _ pass11 r hr
  · exact test_sound _ _ _ pass12 r hr
  · exact test_sound _ _ _ pass13 r hr
  · exact test_sound _ _ _ pass14 r hr
  · exact test_sound _ _ _ pass15 r hr
  · exact test_sound _ _ _ pass16 r hr
  · exact test_sound _ _ _ pass17 r hr
  · exact test_sound _ _ _ pass18 r hr
  · exact test_sound _ _ _ pass19 r hr

/-- Every list of at most nineteen arbitrary two-point rows on the 49-cycle has disjoint translates. -/
theorem nineteen (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (limit : ids.length ≤ 19) (pair : ∀i∈ids,(R i).card=2) : ToroidalLinkedPairs.joint R ids.toFinset :=
  of_cover 19 plans everyValid everyCovered R ids nd limit pair
end ToroidalSide49Pairs

private theorem pack1 :
  ∀ (R : Fin 49 → Finset (Fin 49)) (xs ys : List (Fin 49)),
    (xs++ys).Nodup → (xs.length=1 ∨ xs.length=2) → ys.length+2*xs.length ≤ 17 →
    (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) → ∃h : Fin 49 → Fin 49, ∀i∈(xs++ys).toFinset, ∀j∈(xs++ys).toFinset, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
               ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  intro R xs ys nd len limit tri pair
  rcases xs with _|⟨x,xs⟩
  · simp at len
  rcases xs with _|⟨y,xs⟩
  · exact ToroidalSide49Mixed.triple_fifteen R x ys nd (tri x (by simp)) (by simp at limit; omega) pair
  have tail : xs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
  subst xs
  exact ToroidalSide49Mixed.Two.two_thirteen R x y ys nd (tri x (by simp)) (tri y (by simp))
    (by simp at limit; omega) pair

private theorem pack2 :
  ∀ (R : Fin 49 → Finset (Fin 49)) (xs ys : List (Fin 49)),
    (xs++ys).Nodup → xs.length=3 → ys.length+2*xs.length ≤ 17 →
    (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) → ∃h : Fin 49 → Fin 49, ∀i∈(xs++ys).toFinset, ∀j∈(xs++ys).toFinset, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
               ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  intro R xs ys nd count limit tri pairs
  exact ToroidalSide49Mixed.Three.pack_rows R xs ys nd count (by omega) tri pairs

private theorem pack3 :
  ∀ (R : Fin 49 → Finset (Fin 49)) (xs ys : List (Fin 49)),
    (xs++ys).Nodup → xs.length=4 → ys.length+2*xs.length ≤ 17 →
    (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) → ∃h : Fin 49 → Fin 49, ∀i∈(xs++ys).toFinset, ∀j∈(xs++ys).toFinset, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
               ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  intro R xs ys nd count limit tri pairs
  exact ToroidalSide49Mixed.Four.pack_rows R xs ys nd count (by omega) tri pairs

private theorem pack4 :
  ∀ (R : Fin 49 → Finset (Fin 49)) (xs ys : List (Fin 49)),
    (xs++ys).Nodup → (5 ≤ xs.length ∧ xs.length ≤ 7) → ys.length+2*xs.length ≤ 17 →
    (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) → ∃h : Fin 49 → Fin 49, ∀i∈(xs++ys).toFinset, ∀j∈(xs++ys).toFinset, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
               ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  intro R xs ys nd size limit tri pair
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have cx:=List.toFinset_card_of_nodup nx
  have cy:=List.toFinset_card_of_nodup ny
  have sep : Disjoint ys.toFinset xs.toFinset := Finset.disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  have t (i) (hi:i∈xs.toFinset) := tri i (List.mem_toFinset.mp hi)
  have p (i) (hi:i∈ys.toFinset) := pair i (List.mem_toFinset.mp hi)
  rw [List.toFinset_append]
  by_cases seven : xs.toFinset.card=7
  · exact ToroidalSide49Packing.seven_three R _ _ sep seven (by omega) t p
  · exact ToroidalSide49Packing.five_six R _ _ sep (by omega) (by omega) t p

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro R s r perm
  dsimp only
  rintro ⟨entries,bound,ceiling⟩
  classical
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=>f i==3)
  let ys := s.toList.filter (fun i=>!(f i==3))
  have split : (xs++ys).Perm s.toList := List.filter_append_perm _ _
  have nd := split.nodup_iff.mpr s.nodup_toList
  have tx (i) (hi:i∈xs) : f i=3 := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have py (i) (hi:i∈ys) : f i=2 := by
    have h:=List.mem_filter.mp hi
    have occ : f i∈r := perm.mem_iff.mpr (List.mem_map_of_mem (f:=f) h.1)
    rcases entries _ occ with e|e
    · exact e
    · simp [e] at h
  have mx : xs.map f=List.replicate xs.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=>by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=>by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
  have both : r.Perm ((xs++ys).map f) := perm.trans (split.map f).symm
  rw [List.map_append,mx,my] at both
  have cx : r.count 3=xs.length := by simpa [List.count_replicate] using both.count_eq 3
  have cy : r.count 2=ys.length := by simpa [List.count_replicate] using both.count_eq 2
  have budget : ys.length+2*xs.length ≤ 17 := by omega
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  by_cases no : xs.length=0
  · have none := List.length_eq_zero_iff.mp no
    rw [none,List.nil_append]
    apply ToroidalSide49Pairs.nineteen R ys (List.nodup_append.mp nd).2.1 (by omega) py
  rcases (show (xs.length=1 ∨ xs.length=2) ∨ xs.length=3 ∨ xs.length=4 ∨ (5 ≤ xs.length ∧ xs.length ≤ 7) by omega) with a|b|c|d
  · exact pack1 R xs ys nd a budget tx py
  · exact pack2 R xs ys nd b budget tx py
  · exact pack3 R xs ys nd c budget tx py
  · exact pack4 R xs ys nd d budget tx py
