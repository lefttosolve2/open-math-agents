import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Horizontal shifts for 55 columns. First pack the triples. For each possible
inventory of triples the certificate obtains an occupancy vector from a
short list. At every listed vector the second certificate works for all
inventories of pairs. Only the five counts enter the prime-fiber bound.

Credit: @Katsurado
-/
namespace Toroidal55Recombined

namespace ToroidalThreeHorizontal
def shift {K : Type*} [AddCommGroup K] (A : Finset K) (z : K) :=
  A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal

namespace ToroidalLinkedPairs
open ToroidalThreeHorizontal
def joint {K I : Type*} [AddCommGroup K] (R : I → Finset K) (s : Finset I) :=
  ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))
end ToroidalLinkedPairs
section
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
end

section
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
end

section
namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i≤d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i≤d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i≤d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i≤d i) → (∀ i ∉ ids, t i=origin i) →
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
      have within : ∀ j ∈ i::rest, t j≤d j := by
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
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i≤d i) (bound : ∀ i, d i<p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i≤d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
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
end

section
namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width≤b.start ∨ b.start+b.width<a.start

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
end

section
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
    simp only [List.forall_mem_cons, before,if_pos rfl,Nat.add_zero]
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
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo≤a.start := by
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
    (pos : ∀ i ∈ ids, 0<w i) (fit : ∀ i ∈ ids, t i+w i≤total w ids) :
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
end

section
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

private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [factors,total]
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

private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k<w i+w j, (form (p:=p) i j x +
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

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj≤S) (ha : ti+wi≤S)
    (hk : k<wi+wj) (hs : S<p) :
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
    x i+w i≤x j ∨ x j+w j<x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k<w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing
end

section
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
  have hu (i : I) : u i≤d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i<p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i≤d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i≤total w ids := by
      have h := small i; have := hfit i; change t i≤total w ids-w i at h
      change u i+w i≤total w ids at this; omega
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

noncomputable def differences (R : I → Finset (ZMod p)) (i j : I) :=
  (R i).toList.flatMap fun a => (R j).toList.map (fun b => a-b)

private theorem length_diffs (R : I → Finset (ZMod p)) (i j : I) :
    (differences R i j).length = (R i).card * (R j).card := by
  simp [differences,List.length_flatMap]

private theorem has_diff (R : I → Finset (ZMod p)) {i j : I} {a b : ZMod p}
    (ha : a∈R i) (hb : b∈R j) : a-b∈differences R i j := by
  exact List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr ha,List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩⟩

theorem pack (ids : List I) (nd : ids.Nodup) (full : ∀ i, i∈ids)
    (R : I → Finset (ZMod p)) (w : I→Nat) (pos : ∀ i, 0<w i)
    (hs : total w ids < p) (enough : ∀ i j, i≠j → (R i).card * (R j).card ≤ w i + w j) :
    ∃ t : I → ZMod p, ∀ i j, i≠j → ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j := by
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos hs (differences R)
  let t : I → ZMod p := fun i => x i
  let clean := fun i j => ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j
  have pairs : ids.Pairwise clean := by
    have h := (blocks_iff false x w (differences R) ids).mp hx
    apply List.Pairwise.imp₂ _ h nd
    intro i j all ne a ha b hb clash
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (has_diff R ha hb)
    have le : k<w i+w j := hk.trans_le ((length_diffs R i j) ▸ enough i j ne)
    have hit := all k le
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at hit
    apply hit
    change (t j-t i) + -(differences R i j)[k] = 0
    rw [e]
    have eq : t j-t i = a-b := by
      apply (sub_eq_sub_iff_add_eq_add).2
      calc
        t j + b = b+t j := add_comm _ _
        _ = a+t i := clash.symm
    rw [eq,add_neg_cancel]
  refine ⟨t,?_⟩
  intro i j ne
  letI : Std.Symm clean := ⟨fun _ _ h b hb a ha => (h a ha b hb).symm⟩
  exact pairs.forall (full i) (full j) ne

end ShufflePrime.Packing
end

section
namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0<w i) (room : (∑i,w i)<p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card≤w i+w j)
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
    have cap : (bad i j).length≤w i+w j := by simpa [bad] using cost i j ne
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
private theorem free (w : I→ℕ) (room : (∑i,w i)<p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card≤w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0<w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0<w i) w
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
  let u (i : I) : ZMod p := if hp:0<w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0<w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0<w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0<w i) (hj : ¬0<w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0<w i <;> by_cases hj : 0<w j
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
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i)<p)
    (one : ∀i,(B i).card+((∑j,w j)-w i)<p)
    (two : ∀i j,i≠j→(D i j).card≤w i+w j)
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
  have budget : (∑i,W i)<p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i)<p
    dsimp [m]; omega
  have unary (i : I) : (B i).card≤m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card≤W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card≤w i+m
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
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i)<p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card≤w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card≤w i+w j := by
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
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i)<p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=>by simpa using allowed i,fun i j lt=>by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing
end

section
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
    (room : (∑i∈ids,w i)<p)
    (available : ∀i∈ids,dot L (counts L p occupied) (counts L p (R i)) +
      ((∑j∈ids,w j)-w i)<p)
    (pair : ∀i∈ids,∀j∈ids,i<j → dot L (counts L p (R i)) (counts L p (R j))≤w i+w j) :
    ∃h:I→Board L p, (∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=counts L p (R i) := by
  classical
  let S (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).image (field L p)
  have charge (A B : Finset (Board L p)) :
      (bad L p (S A) (S B)).card≤dot L (counts L p A) (counts L p B) :=
    (cost L p _ _).trans (sum_le_sum (fun r _=>Nat.mul_le_mul card_image_le card_image_le))
  let allowed (i : ids) := (bad L p (S occupied) (S (R i.val)))ᶜ
  have total : (∑i:ids,w i.val)=∑i∈ids,w i := Finset.sum_coe_sort ids w
  have enough (i : ids) : (∑j:ids,w j.val)-w i.val<(allowed i).card := by
    rw [total,show (allowed i).card=p-(bad L p (S occupied) (S (R i.val))).card by
      simp [allowed,card_compl,ZMod.card]]
    have := charge occupied (R i.val)
    have := available i.val i.property
    omega
  have rel (i j : ids) (lt : i<j) : (bad L p (S (R i.val)) (S (R j.val))).card≤w i.val+w j.val :=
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
  have sep (i j : ids) (lt:i<j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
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
    (factor : ids.card≤1 ∨ dot L t t≤2*w)
    (room : ids.card*w<p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w<p) :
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
      ((∑_j∈ids,w)-w)<p := by
    rw [shape i hi,fee,total]
    simpa only [Nat.sub_mul,Nat.one_mul] using available
  have pair (i) (hi:i∈ids) (j) (hj:j∈ids) (lt:i<j) :
      dot L (counts L p (R i)) (counts L p (R j))≤w+w := by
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
    (factor : ids.card≤1 ∨ dot L t t≤2*w) (room : ids.card*w<p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w<p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=>shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=>o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers
end

section
namespace ToroidalSide55Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 55
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=>x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=>min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=>x+k*y) e t

/-- At three residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0<k ∧ L=5 ∧ dot t e+(k-1)*w < 11 ∧ (k=1 ∨ k*w < 11))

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

end ToroidalSide55Layers
end

section
namespace ToroidalSide55Layers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0<L) (A : Finset K) : (counts L A).sum=A.card := by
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
    have lo : r<L := by simpa only [counts_length] using hr
    have tr : r<t.length := by omega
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

end ToroidalSide55Layers
end

section
namespace ToroidalSide55Layers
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

private theorem negative_coords (L : ℕ) (good : L=5) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 55 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=5) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 55 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 55 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1<v.length) : v.IsRotated (canon v) := by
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
theorem orient_to (L : ℕ) (good : L=5) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1<L := by omega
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

end ToroidalSide55Layers
end

section
namespace ToroidalSide55Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 5 11 A)=counts 5 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < 5 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 5→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 5 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=5) :
    List.ofFn (fun r:Fin 5=>t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 5 (R i))=canon t)
    (ok : permitted 5 (counts 5 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 5 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 5) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 5 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 5 a (ToroidalPrimeFibers.counts 5 11 old)=dot t (counts 5 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 5 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 5 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=>hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 5 11 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card≤1 ∨ ToroidalPrimeFibers.dot 5 a a≤2*u) ∧ s.card*u < 11 ∧
      ToroidalPrimeFibers.dot 5 a (ToroidalPrimeFibers.counts 5 11 old)+(s.card-1)*u < 11 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 5 11 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 5 R := fun s old t same ok=>batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=>canon (counts 5 (R i)))))
    (ok : run 5 (List.replicate 5 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 5 R (batches R) ids nd moves shapes ok

end ToroidalSide55Layers
end

section
namespace ToroidalSide55Packing
open Finset ToroidalSide55Layers
abbrev Shape := List ℕ

def pairTypes : List Shape := [[0, 0, 0, 0, 2], [0, 0, 0, 1, 1], [0, 0, 1, 0, 1]]
def tripleTypes : List Shape := [[0, 0, 0, 0, 3], [0, 0, 0, 2, 1], [0, 0, 2, 0, 1], [0, 0, 1, 0, 2], [0, 0, 0, 1, 2], [0, 0, 1, 1, 1], [0, 1, 0, 1, 1]]
def tag (R : K→Finset K) (i : K) := canon (counts 5 (R i))

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem shape_of (A : Finset K) (r : ℕ) (keys : List Shape) (size : A.card=r)
    (ok : (parts 5 r).all (fun v=>decide (canon v∈keys))=true) : canon (counts 5 A)∈keys := by
  have mem:=parts_mem (counts 5 A)
  rw [counts_length,counts_sum 5 (by decide),size] at mem
  exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)

def freq (keys l : List Shape) := keys.map (fun k=>l.count k)
def copies : List Shape → List ℕ → List Shape
  | k::ks,v::vs => List.replicate v k ++ copies ks vs
  | _,_ => []

theorem grouped (l keys : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    l.Perm (copies keys (freq keys l)) := by
  apply List.perm_iff_count.mpr
  intro x
  have aux (ks : List Shape) (hn : ks.Nodup) :
      (copies ks (freq ks l)).count x = if x∈ks then l.count x else 0 := by
    induction ks with
    | nil => simp [copies]
    | cons y ys ih =>
      obtain ⟨out,nodup⟩:=List.nodup_cons.mp hn
      change (List.replicate (l.count y) y ++ copies ys (freq ys l)).count x=_
      rw [List.count_append,List.count_replicate,ih nodup]
      by_cases e : y=x
      · subst y
        simp [out]
      · simp [e,Ne.symm e]
  rw [aux keys nd]
  by_cases h : x∈keys
  · simp [h]
  · have hx : x∉l := fun e=>h (known x e)
    simp [h,List.count_eq_zero.mpr hx]

theorem freq_total (keys l : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    (freq keys l).sum=l.length := by
  have lengths (ks : List Shape) : (copies ks (freq ks l)).length=(freq ks l).sum := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change (List.replicate (l.count k) k ++ copies ks (freq ks l)).length=_
      simp [freq] at ih ⊢
      omega
  exact (lengths keys).symm.trans (grouped l keys nd known).length_eq.symm

def expected (v : List ℕ) : List Shape :=
  copies pairTypes (v.take 3) ++ copies tripleTypes (v.drop 3)

def Evidence (v : List ℕ) : Prop := ∃ms, (inventory ms).Perm (expected v) ∧ run 5 [0,0,0,0,0] ms=true

def Coverage (p t : ℕ) : Prop :=
  ∀a≤p,∀b≤p-a,∀v∈parts 7 t,Evidence ([a,b,p-a-b]++v)

def maxPairs (t:ℕ) : ℕ := [18,18,16,14,11,9,7,4].getD t 0

end ToroidalSide55Packing
end

section
namespace ToroidalSide55Packing
open Finset ToroidalSide55Layers

def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- A placement theorem for the largest requested number of pairs at a fixed triple count. -/
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)

/-- Unused row labels can carry artificial pairs. Restriction afterwards preserves all original rows. -/
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p≤55)
    (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card≤p) (tc : T.card=t)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
  classical
  have subset : P⊆Tᶜ := fun _ hi=>mem_compl.mpr (disjoint_left.mp dis hi)
  have room : p≤Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
  let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
  have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
  have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=>mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
    intro i hi
    by_cases inside:i∈P
    · rw [same i (mem_union_left _ inside)]
      exact two i inside
    · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
      rw [show RR i=({0,1}:Finset K) from if_neg outside]
      decide) (fun i hi=>by rw [same i (mem_union_right _ hi)]; exact three i hi)
  have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
    (fun hp=>mem_union_left _ (sub hp)) (mem_union_right _)
  refine ⟨h,fun i hi j hj ne=>?_⟩
  simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne

theorem place_of_coverage {p t : ℕ} (cover : Coverage p t) : ExactRows t p := by
  classical
  intro R P T dis pc tc pairs triples
  let pl:=P.toList.map (tag R)
  let tl:=T.toList.map (tag R)
  have ps (u) (hu : u∈pl) : u∈pairTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 2 pairTypes (pairs _ (mem_toList.mp hi)) (by decide +kernel)
  have ts (u) (hu : u∈tl) : u∈tripleTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 3 tripleTypes (triples _ (mem_toList.mp hi)) (by decide +kernel)
  let a:=pl.count [0, 0, 0, 0, 2]
  let b:=pl.count [0, 0, 0, 1, 1]
  let c:=pl.count [0, 0, 1, 0, 1]
  let d:=tl.count [0, 0, 0, 0, 3]
  let e:=tl.count [0, 0, 0, 2, 1]
  let f:=tl.count [0, 0, 2, 0, 1]
  let g:=tl.count [0, 0, 1, 0, 2]
  let h:=tl.count [0, 0, 0, 1, 2]
  let l:=tl.count [0, 0, 1, 1, 1]
  let m:=tl.count [0, 1, 0, 1, 1]
  have pcount : a+(b+c)=p := by
    have h0:=freq_total pairTypes pl (by decide) ps
    simpa [a,b,c,pairTypes,freq,pl,pc] using h0
  have tcount : d+(e+(f+(g+(h+(l+m)))))=t := by
    have h0:=freq_total tripleTypes tl (by decide) ts
    simpa [d,e,f,g,h,l,m,tripleTypes,freq,tl,tc] using h0
  have porder : pl.Perm (copies pairTypes [a,b,c]) := grouped pl pairTypes (by decide) ps
  have torder : tl.Perm (copies tripleTypes [d,e,f,g,h,l,m]) := grouped tl tripleTypes (by decide) ts
  have inside := parts_mem [d,e,f,g,h,l,m]
  have sz : [d,e,f,g,h,l,m].sum=t := by simpa using tcount
  rw [sz] at inside
  have ev:=cover a (by omega) b (by omega) [d,e,f,g,h,l,m] inside
  rw [show p-a-b=c by omega] at ev
  obtain ⟨ms,perm,run⟩:=ev
  let ids:=P.toList++T.toList
  have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
    intro i hi j hj eq
    subst j
    exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)⟩
  have ordered : (inventory ms).Perm (ids.map (fun i=>canon (counts 5 (R i)))) := by
    rw [List.map_append]
    exact perm.trans (porder.append torder).symm
  change ToroidalLinkedPairs.joint R (P∪T)
  simpa [ids] using execute R ids nd ms ordered run


end ToroidalSide55Packing
end

section
namespace ToroidalSide55Packing
open Finset ToroidalSide55Layers
theorem all_rows (coverage : ∀t≤7,Coverage (maxPairs t) t) (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (perm : r.Perm (s.toList.map (fun i=>(R i).card))) (entries : ∀k∈r,k=2 ∨ k=3)
    (allow : r.count 3≤7 ∧ r.count 2≤ maxPairs (r.count 3)) : ToroidalLinkedPairs.joint R s := by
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
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]

  have py' (i) (hi:i∈ys.toFinset) := py i (List.mem_toFinset.mp hi)
  have tx' (i) (hi:i∈xs.toFinset) := tx i (List.mem_toFinset.mp hi)
  rw [cy,cx] at allow
  obtain ⟨bound,room⟩:=allow
  have lim (t:ℕ) (le:t≤7) : t+maxPairs t≤55 := by interval_cases t <;> decide
  exact fewer_pairs (place_of_coverage (coverage xs.length bound)) (lim xs.length bound)
      R _ _ dis (by omega) tc py' tx'

end ToroidalSide55Packing
end

section
namespace ToroidalSide55Packing.Fast
open ToroidalSide55Layers

structure Lane where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  last : ℕ
  deriving DecidableEq
def Lane.repr (e : Lane) := [e.a,e.b,e.c,e.d,e.last]
def Lane.dot (e f : Lane) := e.a*f.a+(e.b*f.b+(e.c*f.c+(e.d*f.d+e.last*f.last)))
def Lane.add (e f : Lane) (k : ℕ) : Lane := ⟨e.a+k*f.a,e.b+k*f.b,e.c+k*f.c,e.d+k*f.d,e.last+k*f.last⟩
private theorem dot_repr (x y : Lane) : dot x.repr y.repr=x.dot y := by
  simp [dot,Lane.repr,Lane.dot,List.zipWith]
private theorem advance_repr (e x : Lane) (k : ℕ) :
    advance e.repr x.repr k=(e.add x k).repr := rfl

structure Form where
  row : Lane
  kind : Fin 10
  weight : ℕ

def form (j : Fin 64) : Form :=
  match j.val with
  | 0 => ⟨⟨2,0,0,0,0⟩,0,2⟩
  | 1 => ⟨⟨0,0,0,0,2⟩,0,2⟩
  | 2 => ⟨⟨0,0,0,2,0⟩,0,2⟩
  | 3 => ⟨⟨0,0,2,0,0⟩,0,2⟩
  | 4 => ⟨⟨0,2,0,0,0⟩,0,2⟩
  | 5 => ⟨⟨1,1,0,0,0⟩,1,1⟩
  | 6 => ⟨⟨1,0,0,0,1⟩,1,1⟩
  | 7 => ⟨⟨0,0,0,1,1⟩,1,1⟩
  | 8 => ⟨⟨0,0,1,1,0⟩,1,1⟩
  | 9 => ⟨⟨0,1,1,0,0⟩,1,1⟩
  | 10 => ⟨⟨1,0,1,0,0⟩,2,1⟩
  | 11 => ⟨⟨0,1,0,0,1⟩,2,1⟩
  | 12 => ⟨⟨1,0,0,1,0⟩,2,1⟩
  | 13 => ⟨⟨0,0,1,0,1⟩,2,1⟩
  | 14 => ⟨⟨0,1,0,1,0⟩,2,1⟩
  | 15 => ⟨⟨3,0,0,0,0⟩,3,5⟩
  | 16 => ⟨⟨0,0,0,0,3⟩,3,5⟩
  | 17 => ⟨⟨0,0,0,3,0⟩,3,5⟩
  | 18 => ⟨⟨0,0,3,0,0⟩,3,5⟩
  | 19 => ⟨⟨0,3,0,0,0⟩,3,5⟩
  | 20 => ⟨⟨2,1,0,0,0⟩,4,3⟩
  | 21 => ⟨⟨1,0,0,0,2⟩,4,3⟩
  | 22 => ⟨⟨0,0,0,2,1⟩,4,3⟩
  | 23 => ⟨⟨0,0,2,1,0⟩,4,3⟩
  | 24 => ⟨⟨0,2,1,0,0⟩,4,3⟩
  | 25 => ⟨⟨2,0,1,0,0⟩,5,3⟩
  | 26 => ⟨⟨0,1,0,0,2⟩,5,3⟩
  | 27 => ⟨⟨1,0,0,2,0⟩,5,3⟩
  | 28 => ⟨⟨0,0,2,0,1⟩,5,3⟩
  | 29 => ⟨⟨0,2,0,1,0⟩,5,3⟩
  | 30 => ⟨⟨2,0,0,1,0⟩,6,3⟩
  | 31 => ⟨⟨0,0,1,0,2⟩,6,3⟩
  | 32 => ⟨⟨0,1,0,2,0⟩,6,3⟩
  | 33 => ⟨⟨1,0,2,0,0⟩,6,3⟩
  | 34 => ⟨⟨0,2,0,0,1⟩,6,3⟩
  | 35 => ⟨⟨2,0,0,0,1⟩,7,3⟩
  | 36 => ⟨⟨0,0,0,1,2⟩,7,3⟩
  | 37 => ⟨⟨0,0,1,2,0⟩,7,3⟩
  | 38 => ⟨⟨0,1,2,0,0⟩,7,3⟩
  | 39 => ⟨⟨1,2,0,0,0⟩,7,3⟩
  | 40 => ⟨⟨1,1,1,0,0⟩,8,2⟩
  | 41 => ⟨⟨1,1,0,0,1⟩,8,2⟩
  | 42 => ⟨⟨1,0,0,1,1⟩,8,2⟩
  | 43 => ⟨⟨0,0,1,1,1⟩,8,2⟩
  | 44 => ⟨⟨0,1,1,1,0⟩,8,2⟩
  | 45 => ⟨⟨1,1,0,1,0⟩,9,2⟩
  | 46 => ⟨⟨1,0,1,0,1⟩,9,2⟩
  | 47 => ⟨⟨0,1,0,1,1⟩,9,2⟩
  | 48 => ⟨⟨1,0,1,1,0⟩,9,2⟩
  | 49 => ⟨⟨0,1,1,0,1⟩,9,2⟩
  | _ => ⟨⟨2,0,0,0,0⟩,0,2⟩
def keys := pairTypes++tripleTypes
def key (j : Fin 10) := keys.getD j.val []
private theorem form_tag : ∀j:Fin 64, canon (form j).row.repr=key (form j).kind := by decide +kernel
private theorem form_weight : ∀j:Fin 64, ((form j).row.dot (form j).row+1)/2=(form j).weight := by decide +kernel
private theorem key_known : ∀j:Fin 10,key j∈keys := by decide +kernel
private theorem key_unique : ∀i j:Fin 10,key i=key j ↔ i=j := by decide +kernel

def idx (w : ℕ) : Fin 64 := ⟨(w/16)%64,Nat.mod_lt _ (by decide)⟩
def num (w : ℕ) := w%16+1

def expand : ℕ→ℕ→List Move
  | 0,_=>[]
  | n+1,w=>((form (idx w)).row.repr,num w)::expand n (w/1024)

def safe : ℕ→ℕ→Lane→Bool
  | 0,_,_=>true
  | n+1,w,e=>
    let f:=form (idx w)
    let k:=num w
    decide (f.row.dot e+(k-1)*f.weight < 11 ∧ (k=1 ∨ k*f.weight < 11)) &&
      safe n (w/1024) (e.add f.row k)

def tally : ℕ→ℕ→Fin 10→ℕ
  | 0,_,_=>0
  | n+1,w,i=>(if (form (idx w)).kind=i then num w else 0)+tally n (w/1024) i

private theorem safe_sound (n w : ℕ) (e : Lane) (ok:safe n w e=true) :
    run 5 e.repr (expand n w)=true := by
  induction n generalizing w e with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      obtain ⟨space,room⟩:=of_decide_eq_true head
      have pos : 0<num w := Nat.succ_pos _
      refine ⟨rfl,pos,rfl,?_,?_⟩
      · rw [dot_repr,dot_repr,form_weight]
        exact space
      · rw [dot_repr,form_weight]
        exact room
    · simpa only [advance_repr] using ih _ _ tail

private theorem tag_count (n w : ℕ) (i : Fin 10) :
    (inventory (expand n w)).count (key i)=tally n w i := by
  induction n generalizing w with
  | zero=>rfl
  | succ n ih=>
    change (List.replicate (num w) (canon (form (idx w)).row.repr) ++ inventory (expand n (w/1024))).count (key i)=_
    rw [List.count_append,form_tag,ih]
    by_cases eq : (form (idx w)).kind=i
    · simp [tally,eq]
    · have ne : key (form (idx w)).kind≠key i := fun z=>eq ((key_unique _ _).mp z)
      simp [List.count_replicate,tally,eq,ne]

private theorem tags_known (n w : ℕ) : ∀x∈inventory (expand n w),x∈keys := by
  induction n generalizing w with
  | zero=>simp [expand,inventory]
  | succ n ih=>
    intro x hx
    change x∈List.replicate (num w) (canon (form (idx w)).row.repr) ++ inventory (expand n (w/1024)) at hx
    rcases List.mem_append.mp hx with head|tail
    · rw [(List.mem_replicate.mp head).2,form_tag]
      exact key_known _
    · exact ih _ _ tail

private theorem total_tags (n w : ℕ) :
    freq keys (inventory (expand n w))=List.ofFn (tally n w) := by
  have list : keys=List.ofFn key := by decide
  rw [freq,list,List.map_ofFn]
  congr 1
  funext i
  exact tag_count n w i

/-- A triple placement may be reused for every pair inventory if its five
occupancies belong to a family of states from which all pairs fit. -/
def arrival : ℕ → ℕ → Lane → Lane
  | 0, _, e => e
  | n+1, w, e => arrival n (w/1024) (e.add (form (idx w)).row (num w))

theorem run_append (n w : ℕ) (e : Lane) (tail : List Move)
    (ok : safe n w e=true) (rest : run 5 (arrival n w e).repr tail=true) :
    run 5 e.repr (expand n w ++ tail)=true := by
  induction n generalizing w e with
  | zero => exact rest
  | succ n ih =>
    have first := safe_sound (n+1) w e ok
    simp only [expand,run,Bool.and_eq_true_iff] at first
    simp only [expand,List.cons_append,run,Bool.and_eq_true_iff]
    refine ⟨first.1,?_⟩
    rw [advance_repr]
    exact ih _ _ (Bool.and_eq_true_iff.mp ok).2 rest

def moves (w : ℕ) := expand (w%32) (w/32)
def tagsOK (v : List ℕ) (w : ℕ) := List.ofFn (tally (w%32) (w/32)) == v

theorem tags_sound (v : List ℕ) (w : ℕ) (ok : tagsOK v w=true) :
    (inventory (moves w)).Perm (expected v) := by
  have same : freq keys (inventory (moves w))=v := (total_tags _ _).trans (beq_iff_eq.mp ok)
  rw [←same]
  have g := grouped (inventory (moves w)) keys (by decide) (tags_known _ _)
  simpa only [expected,keys,pairTypes,tripleTypes,freq,copies,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.append_nil,List.append_assoc] using g

def emptyLane : Lane := ⟨0,0,0,0,0⟩

def startOK (states : List Lane) (v : List ℕ) (w : ℕ) : Bool :=
  tagsOK ([0,0,0]++v) w && safe (w%32) (w/32) emptyLane &&
    decide (arrival (w%32) (w/32) emptyLane ∈ states)

def finishOK (e : Lane) (u : List ℕ) (w : ℕ) : Bool :=
  tagsOK (u++[0,0,0,0,0,0,0]) w && safe (w%32) (w/32) e

def checks {α : Type} (f : α → ℕ → Bool) : List α → List ℕ → Bool
  | [], [] => true
  | v::vs, w::ws => f v w && checks f vs ws
  | _, _ => false

theorem checks_sound {α : Type} {f : α → ℕ → Bool} {vs : List α} {ws : List ℕ}
    (ok : checks f vs ws=true) : ∀ v∈vs, ∃ w, f v w=true := by
  induction vs generalizing ws with
  | nil => simp
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl|later
      · exact ⟨w,first⟩
      · exact ih more v later

def ready (p : ℕ) (e : Lane) := ∀ u∈parts 3 p, ∃ w, finishOK e u w=true

theorem joined (p t : ℕ) (states : List Lane)
    (start : ∀ v∈parts 7 t, ∃ w, startOK states v w=true)
    (finish : ∀ e∈states, ready p e) : Coverage p t := by
  intro a ha b hb v hv
  let c := p-a-b
  have mem : [a,b,c]∈parts 3 p := by
    have h := parts_mem [a,b,c]
    have eq : [a,b,c].sum=p := by simp [c]; omega
    rw [eq] at h
    exact h
  obtain ⟨w,hw⟩ := start v hv
  obtain ⟨hbase,hstate⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨htriple,hvalid⟩ := Bool.and_eq_true_iff.mp hbase
  obtain ⟨z,hz⟩ := finish _ (of_decide_eq_true hstate) _ mem
  obtain ⟨hpair,hend⟩ := Bool.and_eq_true_iff.mp hz
  refine ⟨moves w ++ moves z,?_,run_append _ _ _ _ hvalid (safe_sound _ _ _ hend)⟩
  have ht : (inventory (moves w)).Perm (copies tripleTypes v) := by
    simpa [expected,pairTypes,copies] using tags_sound _ _ htriple
  have hp : (inventory (moves z)).Perm (copies pairTypes [a,b,c]) := by
    simpa [expected,tripleTypes,copies] using tags_sound _ _ hpair
  rw [show inventory (moves w ++ moves z) = inventory (moves w) ++ inventory (moves z)
        by simp [inventory]]
  exact (ht.append hp).trans List.perm_append_comm

/-- Check short consecutive blocks, then apply the result to the block
containing a requested inventory. -/
theorem by_blocks (f : List ℕ → ℕ → Bool) (vs : List (List ℕ))
    (ws : List ℕ) (n : ℕ) (enough : vs.length ≤ n*32)
    (valid : ∀ i<n, checks f ((vs.drop (i*32)).take 32) ((ws.drop (i*32)).take 32)=true) :
    ∀ v∈vs, ∃ w, f v w=true := by
  intro v hv
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
  have lt : j/32<n := by omega
  apply checks_sound (valid (j/32) lt)
  apply List.mem_iff_getElem.mpr
  refine ⟨j%32,by simp only [List.length_take,List.length_drop]; omega,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  simpa only [show j/32*32+j%32=j by omega] using eq

end ToroidalSide55Packing.Fast
end

namespace ToroidalSide55Packing.Fast
namespace Case0

def states : List Lane := [⟨0,0,0,0,0⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x6c0b02,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1403b0b23,0x3b8b22,0x405b1523,
    0x380405a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x101623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x380406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x101a23a0b24,0x680603a8b24,0x603b0b23,0x425a9523,0x380425a1524,0x38822599524,
    0x10964391524,0x58822399524,0x580823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x380426a0b24,0x38822698b24,
    0x109a4390b24,0x68822398b24,0x680623a0b24,0x623a8b23,0x445a1523,0x38044599524,0x38964091524,0x588e4091524,0x58084399524,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x38044698b24,0x389a4090b24,0x688e4090b24,0x68064398b24,0x643a0b23,
    0x1c6099523,0x40164099524,0x708e2099524,0x700e4099524,0x280e4099524,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x601a4098b24,0x401a4098b24,0x409a2098b24,0x500e4098b24,0x106098b23,0x1c40a1523,0x708a00a1524,0x1c0380a00a1525,0xe4221523,0x408a20a1504,
    0x408a40a14e4,0x883a94c3,0x486a8ac3,0x709440a0ae4,0x709420a0b04,0x1a4120b23,0x100701400a0b25,0x100500e00a0b25,0x1040a0b23,0x101c20a1524,
    0x1c0280400a1525,0xe0200a00a1525,0xe0200a20a1505,0x100100a40a14e5,0x100100a60a14c5,0x1c0101480a0aa5,0x1c0101460a0ac5,0x1c0101440a0ae5,0x1c0181420a0b05,0x1c0181400a0b25,
    0x100500400a0b25,0x101020a0b24,0x580420a1524,0x280420a1524,0x288420a1504,0x108a40a14e4,0x108a60a14c4,0x108a80a14a4,0x109480a0aa4,0x109460a0ac4,
    0x109440a0ae4,0x508420a0b04,0x500420a0b24,0x400420a0b24,0x440a1523,0x280440a1504,0x288440a14e4,0x290440a14c4,0x110a60a14a4,0x191683a0084,
    0x111460a0aa4,0x510440a0ac4,0x508440a0ae4,0x500440a0b04,0x440a0b23,0x460a1503,0x280460a14e4,0x288460a14c4,0x290460a14a4,0x498465a0084,
    0x598663a0084,0x510460a0aa4,0x508460a0ac4,0x500460a0ae4,0x460a0b03,0x480a14e3,0x280480a14c4,0x288480a14a4,0x411c80a0084,0x719060a0084,
    0x711080a0084,0x508480a0aa4,0x500480a0ac4,0x480a0ae3,0x200480a14c4,0xa0200480a14a5,0x60409c80a0085,0x60411c60a0085,0x60711060a0085,0x60709080a0085,
    0x140180480a0aa5,0x180480a0ac4,0x208480a14a4,0x100189c80a0085,0x102109c60a0085,0x62711040a0085,0x1c2109060a0085,0x1c0209080a0085,0x188480a0aa4,0x191c80a0084,
    0x100191c60a0085,0x102710440a0085,0x1c2410440a0085,0x1c0211060a0085,0x211080a0084,0x140710460a0085,0x120710460a0085,0x122708460a0085,0x160410460a0085,0x498460a0084,
    0x710680a0084,0x48160500480a0086,0x481a0280480a0086,0x490480a0084,0x58060500480a0086,0x48160180480a0086,0x60488480a0085,0x160188480a0085,0xa0188480a0085,0x190480a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 18 ⟨0,0,0,0,0⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,0,0⟩) (parts 3 18) words0 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 0, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 0) firstWords 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 18 0 := by
  apply joined 18 0 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | h
  · exact finish0
  · exact False.elim h
end Case0

namespace Case1

def states : List Lane := [⟨0,1,0,1,1⟩,⟨0,0,1,1,1⟩,⟨0,0,0,1,2⟩,⟨0,0,1,0,2⟩,⟨0,0,2,0,1⟩,⟨0,0,0,2,1⟩,⟨0,0,0,0,3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x6c0b02,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1403b0b23,0x3b8b22,0x405b1523,
    0x380405a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x201623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x380406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x181a23a0b24,0x680603a8b24,0x603b0b23,0x425a9523,0x40380405a1525,0x108e2599524,
    0x10964391524,0x20962399524,0x80580803a1525,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x400426a0b24,0x40842698b24,
    0x109a4390b24,0x68862398b24,0x680623a0b24,0x623a8b23,0x445a1523,0xe020042599525,0x710e2091524,0x708e4091524,0x1c008082399525,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x10008042698b25,0x409a4090b24,0x100688e2090b25,0x1a010062398b25,0x643a0b23,
    0x1c6099523,0x710e0099524,0x40708e2091525,0x39160219524,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x690e0118b24,0x409a2098b24,0x102500e0098b25,0x106098b23,0x1c40a1523,0x1c238080099525,0xe270020219525,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x100101a2098b25,0x409400a0b24,0x1040a0b23,0x101c20a1524,
    0x1c038082099525,0x80e2221524,0x80e4221504,0x40408a20a14e5,0x40408a40a14c5,0x1c0101480a0aa5,0x1c0181460a0ac5,0x1c0181440a0ae5,0x81a4120b04,0x81a2120b24,
    0x100500400a0b25,0x101020a0b24,0x700420a1524,0x38022221524,0x100208a00a1505,0x100208a20a14e5,0x100208a40a14c5,0x40080100a60a14a6,0x109480a0aa4,0x109460a0ac4,
    0x109440a0ae4,0x508420a0b04,0x500420a0b24,0x400420a0b24,0x440a1523,0x280440a1504,0x288440a14e4,0x290440a14c4,0x110a60a14a4,0x211a83a0084,
    0x111460a0aa4,0x510440a0ac4,0x508440a0ae4,0x500440a0b04,0x440a0b23,0x460a1503,0x280460a14e4,0x288460a14c4,0x290460a14a4,0x498465a0084,
    0x598663a0084,0x510460a0aa4,0x508460a0ac4,0x500460a0ae4,0x460a0b03,0x480a14e3,0x280480a14c4,0x288480a14a4,0x411c80a0084,0x719060a0084,
    0x711080a0084,0x508480a0aa4,0x500480a0ac4,0x480a0ae3,0x200480a14c4,0xa0200480a14a5,0x60409c80a0085,0x60411c60a0085,0x60711060a0085,0x60709080a0085,
    0x140180480a0aa5,0x180480a0ac4,0x208480a14a4,0x100189c80a0085,0x102189c60a0085,0x62711040a0085,0x1c2189060a0085,0x70080181080a0086,0x188480a0aa4,0x191c80a0084,
    0x48040189c60a0086,0x122710440a0085,0x124708440a0085,0x70040189060a0086,0x211080a0084,0x718660a0084,0x1c4400660a0085,0x489c0500460a0086,0x124500460a0085,0x498460a0084,
    0x710680a0084,0x12070060500460a0087,0x122500480a0085,0x490480a0084,0x40708680a0085,0x48140200480a0086,0x60488480a0085,0x140208480a0085,0x120188480a0085,0x190480a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 18 ⟨0,1,0,1,1⟩ := by
  apply by_blocks (finishOK ⟨0,1,0,1,1⟩) (parts 3 18) words0 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x6c0b02,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1a03b0b23,0x3b8b22,0x405b1523,
    0x380405a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x201623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x380406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x181a23a0b24,0x680603a8b24,0x603b0b23,0x425a9523,0xe0200405a1525,0x38882599524,
    0x10964391524,0x58882399524,0x580823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x40380406a0b25,0x108e2698b24,
    0x109a4390b24,0x189a2398b24,0x60680603a0b25,0x623a8b23,0x445a1523,0xe020042599525,0x710e2091524,0x708e4091524,0x1c008082399525,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x10008042698b25,0x409a4090b24,0x411a2090b24,0x1a010062398b25,0x643a0b23,
    0x1c6099523,0x710a0099524,0x1c2380a0099525,0xe2580e0219525,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x690e0118b24,0x40409a2090b25,0x411a0098b24,0x106098b23,0x1c40a1523,0x708a00a1524,0x700e0200a0099526,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x1a240020118b25,0x10268040098b25,0x1040a0b23,0x101c20a1524,
    0x1c0280400a1525,0x80e2221524,0x80e4221504,0x100200a40a14e5,0x100200a60a14c5,0x40709460a0aa5,0x40709440a0ac5,0x40709420a0ae5,0x81a4120b04,0x81a2120b24,
    0x10068042098b25,0x101020a0b24,0x700420a1524,0x280420a1524,0x288420a1504,0x108a40a14e4,0x108a60a14c4,0x108a80a14a4,0x70060101460a0aa6,0x1c0189440a0ac5,
    0x1c0189420a0ae5,0x1c0189400a0b05,0x68022120b24,0x400420a0b24,0x440a1523,0x280440a1504,0x288440a14e4,0x290440a14c4,0x110a60a14a4,0x191683a0084,
    0x111460a0aa4,0x510440a0ac4,0x508440a0ae4,0x500440a0b04,0x440a0b23,0x460a1503,0x280460a14e4,0x288460a14c4,0x290460a14a4,0x498465a0084,
    0x598663a0084,0x510460a0aa4,0x508460a0ac4,0x500460a0ae4,0x460a0b03,0x480a14e3,0x280480a14c4,0x288480a14a4,0x411c80a0084,0x719060a0084,
    0x711080a0084,0x508480a0aa4,0x500480a0ac4,0x480a0ae3,0x200480a14c4,0xa0200480a14a5,0x60409c80a0085,0x60411c60a0085,0x60711060a0085,0x80709080a0085,
    0x140180480a0aa5,0x180480a0ac4,0x208480a14a4,0x120189c80a0085,0x122189c60a0085,0x62711040a0085,0x1c2209060a0085,0x1c0209080a0085,0x188480a0aa4,0x191c80a0084,
    0x48040189c60a0086,0x122710440a0085,0x481c2408440a0086,0x70060209060a0086,0x211080a0084,0x718660a0084,0x1c4280660a0085,0x122708460a0085,0x489c0280460a0086,0x498460a0084,
    0x710680a0084,0x1c2280680a0085,0x120700a0180460a0087,0x490480a0084,0x40708680a0085,0x700a0100680a0086,0x60488480a0085,0x1c0108680a0085,0xa0188480a0085,0x190480a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 18 ⟨0,0,1,1,1⟩ := by
  apply by_blocks (finishOK ⟨0,0,1,1,1⟩) (parts 3 18) words1 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x6c0b02,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1403b0b23,0x3b8b22,0x405b1523,
    0x100e05a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x201623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x400406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x181a23a0b24,0x680603a8b24,0x603b0b23,0x425a9523,0xe0200405a1525,0x38882599524,
    0x10964391524,0x70882399524,0x700823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x400426a0b24,0x40842698b24,
    0x109a4390b24,0x189a2398b24,0x60680603a0b25,0x623a8b23,0x445a1523,0xe010082599525,0x710e2091524,0x1c2280e2091525,0x16010082399525,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x6040042698b25,0x409a4090b24,0x411a2090b24,0x1a010062398b25,0x643a0b23,
    0x1c6099523,0x710a0099524,0x389c2219524,0xe2700e0219525,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x69100118b24,0x68902118b24,0x41140098b24,0x106098b23,0x164121523,0x588a0121524,0x381c038020219526,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x68920120b24,0x10250040098b25,0xe41a0b23,0x8162121524,
    0x16028020121525,0x80e2221524,0x80e4221504,0xc0201241214e5,0xc0201261214c5,0x16008148120aa5,0x181a8120ac4,0x181a6120ae4,0x81a4120b04,0x81a2120b24,
    0x1a048020120b25,0x80e21a0b24,0x58022121524,0x28022121524,0x28822121504,0x88a41214e4,0x88a61214c4,0x88a81214a4,0x8948120aa4,0x8946120ac4,
    0x8944120ae4,0x50822120b04,0x50022120b24,0x48022120b24,0x24121523,0x28024121504,0x288241214e4,0x290241214c4,0x90a61214a4,0x191c83a0084,
    0x9146120aa4,0x51024120ac4,0x50824120ae4,0x50024120b04,0x24120b23,0x26121503,0x280261214e4,0x288261214c4,0x290261214a4,0x498465a0084,
    0x598663a0084,0x51026120aa4,0x50826120ac4,0x50026120ae4,0x26120b03,0x881214e3,0x300881214c4,0x308881214a4,0x49168120084,0x59926120084,
    0x59128120084,0x58868120aa4,0x58068120ac4,0x68120ae3,0x80881214c4,0xc0080881214a5,0x6048968120085,0x6049166120085,0x2059126120085,0x2058928120085,
    0x16008068120aa5,0x8068120ac4,0x88881214a4,0x12018968120085,0x12218966120085,0x6259124120085,0x16218926120085,0x5806008128120086,0x8868120aa4,0x19168120084,
    0x12019166120085,0x12259024120085,0x12458824120085,0x5806008926120086,0x9128120084,0x59866120084,0x5812058866120086,0x4896050026120086,0x489a028026120086,0x49826120084,
    0x59068120084,0x16228068120085,0x4896018026120086,0x6049026120085,0x2058868120085,0x580a008068120086,0x12218826120085,0x16008868120085,0xa008868120085,0x9068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 18 ⟨0,0,0,1,2⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,1,2⟩) (parts 3 18) words2 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x1806b8b03,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1a03b0b23,0x3b8b22,0x405b1523,
    0x380405a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x101623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x380406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x101a23a0b24,0x181a03a8b24,0x603b0b23,0x425a9523,0xe0200405a1525,0x38882599524,
    0x10964391524,0x58842399524,0x700823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x400426a0b24,0x40842698b24,
    0x109a4390b24,0x68842398b24,0x1a0180403a0b25,0x623a8b23,0x445a1523,0xe020042599525,0x710e2091524,0x708e4091524,0x70084399524,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0xe018042698b25,0x102601a2090b25,0x411a2090b24,0x1a018042398b25,0x643a0b23,
    0x1c6099523,0x710a0099524,0x1c2380a0099525,0xe0700e2219525,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x690e0118b24,0x68902118b24,0x41180098b24,0x106098b23,0x164121523,0x588a0121524,0x38980221524,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x1a240020118b25,0x389801a0b24,0xe41a0b23,0x8162121524,
    0x16028020121525,0x80e2221524,0x80e4221504,0x100e62214e4,0x20309241214c5,0x2058946120aa5,0x2058944120ac5,0x181a6120ae4,0x81a4120b04,0x81a2120b24,
    0xe0600201a0b25,0x80e21a0b24,0x58022121524,0x28022121524,0x28822121504,0x88a41214e4,0x88a61214c4,0x88a81214a4,0x5806008146120aa6,0x1a008944120ac5,
    0x189a4120ae4,0x68822120b04,0x68022120b24,0x380221a0b24,0x24121523,0x28024121504,0x288241214e4,0x290241214c4,0x90a61214a4,0x191c83a0084,
    0x9146120aa4,0x51024120ac4,0x50824120ae4,0x50024120b04,0x24120b23,0x26121503,0x280261214e4,0x288261214c4,0x290261214a4,0x498465a0084,
    0x598663a0084,0x51026120aa4,0x50826120ac4,0x50026120ae4,0x26120b03,0x881214e3,0x300881214c4,0x308881214a4,0x49168120084,0x59926120084,
    0x59128120084,0x58868120aa4,0x58068120ac4,0x68120ae3,0x80881214c4,0xc0080881214a5,0x6048968120085,0x6049166120085,0x2059126120085,0x2058928120085,
    0x16008068120aa5,0x8068120ac4,0x88881214a4,0x12018968120085,0x12218966120085,0x6259124120085,0x1a220926120085,0x6808008128120086,0x8868120aa4,0x19168120084,
    0x2012018966120086,0x12259024120085,0x12458824120085,0x5806008926120086,0x9128120084,0x59866120084,0x16428066120085,0x16248866120085,0x12458026120085,0x49826120084,
    0x59068120084,0x16228068120085,0x4896018026120086,0x6049026120085,0x2058868120085,0x580a008068120086,0x12218826120085,0x16008868120085,0xa008868120085,0x9068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 18 ⟨0,0,1,0,2⟩ := by
  apply by_blocks (finishOK ⟨0,0,1,0,2⟩) (parts 3 18) words3 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x539722,0x100531723,0x102529723,0x104521723,0x146419723,0x144421723,0x142429723,0x140431723,0x439722,0x1806b8b03,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1a03b0b23,0x3b8b22,0x40531723,
    0x40040529724,0x102521724,0x104519724,0x144419724,0x142421724,0x50000429724,0x431723,0x803b9503,0x406b8b03,0x406b0b23,
    0x380406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x101a23a0b24,0x181a03a8b24,0x603b0b23,0x42529723,0x10010000521725,0x40802519724,
    0x944411724,0x60802419724,0x60002421724,0x2429723,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x380426a0b24,0x38842698b24,
    0x109a4390b24,0x68842398b24,0x1a0180403a0b25,0x623a8b23,0x44521723,0x10010002519725,0x40944011724,0x60904011724,0x60004419724,0x4421723,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x10008042698b25,0x102601a2090b25,0x411a2090b24,0x1a008042398b25,0x643a0b23,
    0x146119723,0x40184019724,0x40982019724,0x10060102019725,0x106019723,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x690e0118b24,0x688e2118b24,0x41180098b24,0x106098b23,0x144121723,0x508a0121724,0x40980021724,0x104021723,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x1a240020118b25,0x409800a0b24,0x1040a0b23,0x142121724,
    0x10060060021725,0x10102021724,0x80e4221504,0x100200a40a14e5,0x100200a60a14c5,0x140101c80a0aa5,0x140101c60a0ac5,0x140101c40a0ae5,0x81a4120b04,0x81a2120b24,
    0x100600600a0b25,0x101020a0b24,0x60062021724,0x40042021724,0x288420a1504,0x108a40a14e4,0x108a60a14c4,0x108a80a14a4,0x189880a0aa4,0x109860a0ac4,
    0x109840a0ae4,0x608620a0b04,0x600620a0b24,0x400420a0b24,0x44021723,0x280440a1504,0x288440a14e4,0x290440a14c4,0x110a60a14a4,0x191683a0084,
    0x191860a0aa4,0x610640a0ac4,0x608640a0ae4,0x600640a0b04,0x440a0b23,0x460a1503,0x280460a14e4,0x288460a14c4,0x290460a14a4,0x498465a0084,
    0x598663a0084,0x510460a0aa4,0x508460a0ac4,0x500460a0ae4,0x460a0b03,0x480a14e3,0x280480a14c4,0x288480a14a4,0x411c80a0084,0x719060a0084,
    0x711080a0084,0x508480a0aa4,0x500480a0ac4,0x480a0ae3,0x200480a14c4,0xa0200480a14a5,0x60409c80a0085,0x60411c60a0085,0x80711060a0085,0x80709080a0085,
    0x140180480a0aa5,0x180480a0ac4,0x208480a14a4,0x48060101c80a0086,0x122109c60a0085,0x82711040a0085,0x1c2109060a0085,0x1c0209080a0085,0x188480a0aa4,0x191c80a0084,
    0x48060109c60a0086,0x122710440a0085,0x1c2410440a0085,0x1c0211060a0085,0x211080a0084,0x718660a0084,0x120710460a0085,0x122708460a0085,0x481c0488460a0086,0x498460a0084,
    0x60710460a0085,0x48060708460a0086,0x122700480a0085,0x490480a0084,0x1c2188460a0085,0x481c0180480a0086,0x60488480a0085,0x1c0188480a0085,0xa0188480a0085,0x190480a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 18 ⟨0,0,2,0,1⟩ := by
  apply by_blocks (finishOK ⟨0,0,2,0,1⟩) (parts 3 18) words4 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x6c0b02,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1403b0b23,0x3b8b22,0x405b1523,
    0x100e05a9524,0x100e25a1524,0x100e4599524,0x20164399524,0x201623a1524,0x580803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x400406a8b24,0x100e26a0b24,0x100e4698b24,0x181a4398b24,0x181a23a0b24,0x680603a8b24,0x603b0b23,0x425a9523,0xe0200405a1525,0x38882599524,
    0x20964391524,0x58882399524,0x580823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0xe0180406a0b25,0x38862698b24,
    0x189a4390b24,0x68862398b24,0x680623a0b24,0x623a8b23,0x445a1523,0xe008082599525,0x710e2091524,0x1c2280e2091525,0x1c008082399525,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x10008042698b25,0x409a4090b24,0x100688e2090b25,0x6068062398b25,0x643a0b23,
    0x1c6099523,0x710a0099524,0x38962219524,0xe2580e0219525,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x69100118b24,0x409a2098b24,0x10268100098b25,0x106098b23,0x1c40a1523,0x708a00a1524,0xe270020219525,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x709460a0ac4,0x180466a0ae4,0x81a6118b04,0x81a4118b24,0x100101a2098b25,0x409400a0b24,0x1040a0b23,0x101c20a1524,
    0x1c0280400a1525,0x80e2221524,0x80e4221504,0x100200a40a14e5,0x100200a60a14c5,0x1c0101480a0aa5,0x1c0181460a0ac5,0x1c0181440a0ae5,0x89a4118b04,0x68842098b24,
    0x100500400a0b25,0x101020a0b24,0x700420a1524,0x280420a1524,0x288420a1504,0x108a40a14e4,0x108a60a14c4,0x108a80a14a4,0x109480a0aa4,0x109460a0ac4,
    0x109440a0ae4,0x508420a0b04,0x500420a0b24,0x400420a0b24,0x440a1523,0x280440a1504,0x288440a14e4,0x290440a14c4,0x110a60a14a4,0x191683a0084,
    0x111460a0aa4,0x510440a0ac4,0x508440a0ae4,0x500440a0b04,0x440a0b23,0x460a1503,0x280460a14e4,0x288460a14c4,0x290460a14a4,0x498465a0084,
    0x598663a0084,0x510460a0aa4,0x508460a0ac4,0x500460a0ae4,0x460a0b03,0x880a14e3,0x400880a14c4,0x408880a14a4,0x411c80a0084,0x719060a0084,
    0x711080a0084,0x608680a0aa4,0x600680a0ac4,0x680a0ae3,0x100880a14c4,0x100100880a14a5,0x60409c80a0085,0x60411c60a0085,0x60711060a0085,0x60709080a0085,
    0x180100680a0aa5,0x100680a0ac4,0x108880a14a4,0x120189c80a0085,0x122189c60a0085,0x62711040a0085,0x1c2189060a0085,0x70080181080a0086,0x108680a0aa4,0x191c80a0084,
    0x120191c60a0085,0x122710440a0085,0x124708440a0085,0x70080189060a0086,0x211080a0084,0x718660a0084,0x70120708660a0086,0x489c0500460a0086,0x124500460a0085,0x498460a0084,
    0x710680a0084,0x1c2280680a0085,0x102500880a0085,0x410880a0084,0x40708680a0085,0x700a0100680a0086,0x40408880a0085,0x1c0108680a0085,0xa0108680a0085,0x110680a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 18 ⟨0,0,0,2,1⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,2,1⟩) (parts 3 18) words5 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x5b9522,0xe05b1523,0xe25a9523,0xe45a1523,0x166399523,0x1643a1523,0x1623a9523,0x1603b1523,0x3b9522,0x1806b8b03,
    0x6b8b22,0xe06b0b23,0xe26a8b23,0xe46a0b23,0x1a6398b23,0x1a43a0b23,0x1a23a8b23,0x1403b0b23,0x3b8b22,0x405b1523,
    0x100e05a9524,0x100e25a1524,0x100e4599524,0x10164399524,0x101623a1524,0x700803a9524,0x803b1523,0x803b9503,0x406b8b03,0x406b0b23,
    0x400406a8b24,0x100e26a0b24,0x100e4698b24,0x101a4398b24,0x101a23a0b24,0x181403a8b24,0x603b0b23,0x425a9523,0xe0200405a1525,0x38882599524,
    0x10964391524,0x58842399524,0x700823a1524,0x823a9523,0x823b1503,0x426b8ae3,0x426b0b03,0x426a8b23,0x400426a0b24,0x40842698b24,
    0x109a4390b24,0x68842398b24,0x1a0180403a0b25,0x623a8b23,0x445a1523,0xe010082599525,0x710e2091524,0x1c2280e2091525,0x70084399524,0x843a1523,
    0x843a9503,0x843b14e3,0x446b0ae3,0x446a8b03,0x446a0b23,0x40044698b24,0x102601a2090b25,0x411a2090b24,0x1a018042398b25,0x643a0b23,
    0x166119523,0x590a0119524,0x389c2219524,0xe0700e2219525,0xe6219523,0x863a1503,0x863a94e3,0x466b0ac3,0x466a8ae3,0x466a0b03,
    0x1a6118b23,0x1a0401a2118b25,0x68902118b24,0x68104118b24,0xe6198b23,0x164121523,0x588a0121524,0x38980221524,0xe4221523,0xe6221503,
    0xe82214e3,0x883a94c3,0x486a8ac3,0x1a8120ae3,0x1a6120b03,0x1a4120b23,0x68900120b24,0x389801a0b24,0xe41a0b23,0x8162121524,
    0x16028020121525,0x80e2221524,0x100e4221504,0x100e62214e4,0xc0201261214c5,0x1a008148120aa5,0x181a8120ac4,0x181a6120ae4,0x181a4120b04,0x81a2120b24,
    0x1a040020120b25,0x80e21a0b24,0x58022121524,0x28022121524,0x28822121504,0x88a41214e4,0x88a61214c4,0x88a81214a4,0x8948120aa4,0x8946120ac4,
    0x8944120ae4,0x50822120b04,0x50022120b24,0x40022120b24,0x24121523,0x28024121504,0x288241214e4,0x290241214c4,0x90a61214a4,0x191c83a0084,
    0x9146120aa4,0x51024120ac4,0x50824120ae4,0x50024120b04,0x24120b23,0x86121503,0xa0200241214e5,0x80288241214c5,0x80290241214a5,0x498465a0084,
    0x718663a0084,0x6051024120aa5,0x6050824120ac5,0x14018024120ae5,0x66120b03,0x881214e3,0x300881214c4,0x308881214a4,0x49168120084,0x59926120084,
    0x59128120084,0x58868120aa4,0x58068120ac4,0x68120ae3,0x80881214c4,0x20300881214a5,0x6048968120085,0x6049166120085,0x6059126120085,0x2058928120085,
    0x2058068120aa5,0x8068120ac4,0x88881214a4,0x12018968120085,0x12218966120085,0x6259124120085,0x16218926120085,0x5806008128120086,0x8868120aa4,0x19168120084,
    0x12019166120085,0x4894058824120086,0x12458824120085,0x5802018926120086,0x9128120084,0x59866120084,0x5812058866120086,0x16248866120085,0x16049066120085,0x6009126120085,
    0x59068120084,0x16228068120085,0x5802048866120086,0x2049066120085,0x2058868120085,0x580a008068120086,0x12208866120085,0x16008868120085,0xa008868120085,0x9068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 18 ⟨0,0,0,0,3⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,0,3⟩) (parts 3 18) words6 6 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x5e01,0x5601,0x4801,0x3e01,0x3801,0x2c01,0x2001]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 1, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 1) firstWords 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 18 1 := by
  apply joined 18 1 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact False.elim h
end Case1

namespace Case2

def states : List Lane := [⟨1,1,1,1,2⟩,⟨0,1,2,1,2⟩,⟨0,2,1,0,3⟩,⟨0,0,4,0,2⟩,⟨0,0,0,4,2⟩,⟨0,0,0,3,3⟩,⟨0,1,1,1,3⟩,⟨0,1,0,3,2⟩,⟨0,2,0,2,2⟩,⟨0,1,0,1,4⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x5b1502,0xe05a9503,0xe25a1503,0xe4599503,0x164399503,0x1623a1503,0x1603a9503,0x3b1502,0x6b8ae2,0x6b0b02,
    0xe06a8b03,0xe26a0b03,0xe4698b03,0x1a4398b03,0x1a23a0b03,0x1a03a8b03,0x3b0b02,0x405a9503,0x380405a1504,0x100e2599504,
    0x10164391504,0x10162399504,0x580803a1504,0x803a9503,0x803b14e3,0x406b0ae3,0x406a8b03,0x380406a0b04,0x100e2698b04,0x101a4390b04,
    0x101a2398b04,0x680603a0b04,0x603a8b03,0x425a1503,0xe020040599505,0x38882591504,0x58842391504,0x70082399504,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x40042698b04,0x40842690b04,0x68842390b04,0x1a018040398b05,0x623a0b03,0x44599503,0x710e0091504,
    0x708e2091504,0xe0700e2211505,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a0401a2110b05,0x409a2090b04,
    0x102680e0090b05,0x64398b03,0x1c4099503,0x1c238080091505,0x389c0219504,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x68900118b04,0x401a040040090b06,0x104098b03,0x162121503,0xe070020219505,0xe2221503,0xe42214e3,0xe62214c3,
    0x309241214a4,0x1a8120aa3,0x1a6120ac3,0x1a4120ae3,0x1a2120b03,0x1a040020118b05,0xe21a0b03,0x58020121504,0x38020221504,0x80e22214e4,
    0xc0201221214c5,0xc0201241214a5,0x1a0181c63a0085,0x181a6120aa4,0x81a4120ac4,0x81a2120ae4,0x68020120b04,0x380201a0b04,0x22121503,0x280221214e4,
    0x288221214c4,0x88a41214a4,0x60101065a0085,0x189c63a0084,0x8944120aa4,0x50822120ac4,0x50022120ae4,0x22120b03,0x241214e3,0x280241214c4,
    0x288241214a4,0x410445a0084,0x19166398084,0x590643a0084,0x50824120aa4,0x50024120ac4,0x24120ae3,0x261214c3,0x280261214a4,0x488465a0084,
    0x411c6098084,0x71106098084,0x588663a0084,0x50026120aa4,0x26120ac3,0x881214a3,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x68120aa3,0x18168120084,0x12018166120085,0x2048964120085,0x2058924120085,0x16008126120085,0x8128120084,0x18966120084,0x12018964120085,
    0x16248822120085,0x16008924120085,0x8926120084,0x59064120084,0x12058824120085,0x4816048024120086,0x49024120084,0x58866120084,0x16048066120085,0x48826120084,
    0x58068120084,0x12018026120085,0x8068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 16 ⟨1,1,1,1,2⟩ := by
  apply by_blocks (finishOK ⟨1,1,1,1,2⟩) (parts 3 16) words0 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x5a9922,0x1205a1923,0x122599923,0x164491923,0x162499923,0x1604a1923,0x4a9922,0x3b1502,0x1806b0ae3,0x6b0b02,
    0x6a8b22,0xe06a0b23,0xe2698b23,0x1a4390b23,0x1a2398b23,0x1a03a0b23,0x3a8b22,0x605a1923,0x48060599924,0x8122591924,
    0x8162491924,0x58020499924,0x204a1923,0x803a9503,0x803b14e3,0x406b0ae3,0x406a8b03,0x406a0b23,0x38040698b24,0x100e2690b24,
    0x101a2390b24,0x68040398b24,0x603a0b23,0x62599923,0x48062591924,0x58922089924,0x58022491924,0x22499923,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x38042690b24,0x389a2088b24,0x68042390b24,0x62398b23,0x164191923,0x48162091924,
    0x12058120091925,0x124091923,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a4110b23,0x688e0110b24,
    0x409a0090b24,0x104090b23,0x162199923,0x16048060091925,0x122099923,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x1a2118b23,0x10068040090b25,0x102098b23,0x1a0221923,0x48060099924,0xe2221503,0xe42214e3,0xe62214c3,
    0x488c41214a4,0x1a8120aa3,0x1a6120ac3,0x1a4120ae3,0x1a2120b03,0x1a0120b23,0x40040098b24,0x20221923,0x28020121504,0x80a21214e4,
    0x80a41214c4,0x80a61214a4,0x1a0201c63a0085,0x1a008144120aa5,0x81a4120ac4,0x81a2120ae4,0x68020120b04,0x20120b23,0x22121503,0x280221214e4,
    0x288221214c4,0x88a41214a4,0x100108e45a0085,0x189c63a0084,0x8944120aa4,0x50822120ac4,0x50022120ae4,0x22120b03,0x241214e3,0x280241214c4,
    0x288241214a4,0x490445a0084,0x19166398084,0x590643a0084,0x50824120aa4,0x50024120ac4,0x24120ae3,0x261214c3,0x280261214a4,0x488465a0084,
    0x411c6098084,0x71106098084,0x588663a0084,0x50026120aa4,0x26120ac3,0x881214a3,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x18026120aa4,0x18168120084,0x12018166120085,0x2048964120085,0x2058924120085,0x16008126120085,0x8128120084,0x18966120084,0x12018964120085,
    0x16248822120085,0x16008924120085,0x8926120084,0x59064120084,0x12058824120085,0x4816048024120086,0x49024120084,0x58866120084,0x5812018024120086,0x48826120084,
    0x68088120084,0x12018026120085,0x8088120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 16 ⟨0,1,2,1,2⟩ := by
  apply by_blocks (finishOK ⟨0,1,2,1,2⟩) (parts 3 16) words1 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x5a9522,0xe05a1523,0xe2599523,0x164391523,0x162399523,0x1603a1523,0x3a9522,0x3b1502,0x1806b0ae3,0x6b0b02,
    0x5a9122,0xa05a1123,0xa2599123,0x164291123,0x162299123,0x1602a1123,0x2a9122,0x405a1523,0x38040599524,0x100e2591524,
    0x10162391524,0x58040399524,0x403a1523,0x803a9503,0x803b14e3,0x406b0ae3,0x406a8b03,0x5a1123,0x28000599124,0xa2591124,
    0x162291124,0x58000299124,0x2a1123,0x42599523,0x38042591524,0x708e2089524,0x58042391524,0x42399523,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x2599123,0x28002591124,0x588a2009124,0x58002291124,0x2299123,0x1c4091523,0x708e0091524,
    0x700e2091524,0xe4211523,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x164011123,0x28162011124,
    0x580a2011124,0xa4011123,0x162119523,0x38180219524,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x162019123,0x580a0019124,0xc2219123,0x160121523,0x38020219524,0x80e2219504,0x100e42194e4,0x100e62194c4,
    0x100863a14a4,0x1a8120aa3,0x1a6120ac3,0x1a4120ae3,0x1a2120b03,0x160021123,0x28020019124,0x20121523,0x38022219504,0x388222194e4,
    0x108e42194c4,0x20488c21214a5,0x60681c63a0085,0x8146120aa4,0x8144120ac4,0x8142120ae4,0x50020120b04,0x20021123,0x22121503,0x280221214e4,
    0x288221214c4,0x88a41214a4,0x109065a0084,0x189c63a0084,0x8944120aa4,0x50822120ac4,0x50022120ae4,0x22120b03,0x241214e3,0x280241214c4,
    0x288241214a4,0x410445a0084,0x191c6398084,0x710643a0084,0x50824120aa4,0x50024120ac4,0x24120ae3,0x861214c3,0x300861214a4,0x408465a0084,
    0x49166118084,0x69126118084,0x708663a0084,0x14018024120aa5,0x66120ac3,0x80861214a4,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x68120aa3,0x18168120084,0x12018166120085,0x6048964120085,0x2058924120085,0x1a008126120085,0x8128120084,0x18966120084,0x12018964120085,
    0x12258822120085,0x16018924120085,0x8926120084,0x59064120084,0x16248064120085,0x12268024120085,0x49024120084,0x58866120084,0x481a020024120086,0x6048824120085,
    0x58068120084,0x12018824120085,0x8068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 16 ⟨0,2,1,0,3⟩ := by
  apply by_blocks (finishOK ⟨0,2,1,0,3⟩) (parts 3 16) words2 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x5a9922,0x1205a1923,0x122599923,0x164491923,0x162499923,0x1604a1923,0x4a9922,0x431702,0x1846a0ae3,0x1826a0b03,
    0x1806a0b23,0xe06a0b23,0xe2698b23,0xe4690b23,0x381a2390b24,0x401a0398b24,0x3a8b22,0x605a1923,0x48060599924,0x8122591924,
    0x8162491924,0x58020499924,0x204a1923,0x429703,0x4316e3,0x101826a0ae4,0x101806a0b04,0x406a0b23,0x38040698b24,0x100e2690b24,
    0x101a2390b24,0x68040398b24,0x403a0b23,0x62599923,0x12018020591925,0x58922089924,0x58022491924,0x22499923,0x2421703,0x24296e3,
    0x109826a0ac4,0x40600406a0ae5,0x426a0b03,0x42698b23,0x38042690b24,0xe268180088b25,0x68042390b24,0x42398b23,0x164091923,0x48162091924,
    0x58122091924,0x124091923,0x4419703,0x44216e3,0x843a94c3,0x42600406a0ac5,0x446a0ae3,0x44698b03,0x1a4110b23,0x381a2110b24,
    0x38980090b24,0xe4090b23,0x1a2219923,0x48160099924,0x122099923,0x104019703,0x1060196e3,0x863a14c3,0x181a010022620aa6,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x1a2118b23,0x40180098b24,0x102098b23,0x1a0221923,0x28060099924,0x102021703,0x1040216e3,0xa61214c3,
    0xa81214a3,0x1a8120aa3,0x1a6120ac3,0x1a4120ae3,0x1a2120b03,0x1a0120b23,0x40040098b24,0x20221923,0x40040021704,0x101020216e4,
    0x80a41214c4,0x80a61214a4,0x181c83a0084,0x14008164120aa5,0x81a4120ac4,0x81a2120ae4,0x68020120b04,0x20120b23,0x42021703,0x400420216e4,
    0x288221214c4,0x88a41214a4,0x108e65a0084,0x189663a0084,0x18964120aa4,0x58862120ac4,0x68022120ae4,0x22120b03,0x440216e3,0x280241214c4,
    0x288241214a4,0x110e45a0084,0x6010966398085,0x211643a0084,0x2058862120aa5,0x6068022120ac5,0x24120ae3,0x261214c3,0x280261214a4,0x488465a0084,
    0x411c6098084,0x71106098084,0x1c2208623a0085,0x50026120aa4,0x26120ac3,0x881214a3,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x18026120aa4,0x18168120084,0x12018166120085,0x2048964120085,0x2058924120085,0x16008126120085,0x8128120084,0x18966120084,0x4806008164120086,
    0x16248822120085,0x16008924120085,0x8926120084,0x59024120084,0x12058824120085,0x16048824120085,0x49024120084,0x68886120084,0x12058026120085,0x48826120084,
    0x68088120084,0xa018026120085,0x8088120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 16 ⟨0,0,4,0,2⟩ := by
  apply by_blocks (finishOK ⟨0,0,4,0,2⟩) (parts 3 16) words3 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x5a9522,0x700e0599524,0x580e2591524,0x164391523,0x162399523,0x1603a1523,0xa03a1523,0xa23a1503,0x6b8ae2,0x6b0b02,
    0x6a8b22,0x1006a0b23,0x102698b23,0x1a4390b23,0x1a2398b23,0x1403a0b23,0x428b22,0x405a1523,0x38080599524,0x200e2591524,
    0x20162391524,0x58080399524,0x803a1523,0x200a03a1504,0x200a23a14e4,0x406b0ae3,0x406a8b03,0x406a0b23,0x40040698b24,0x180e2690b24,
    0x181a2390b24,0x68060398b24,0x603a0b23,0x42599523,0x38082591524,0x162380a0089525,0x58082391524,0x82399523,0x823a1503,0x80280803a14e5,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x38062690b24,0x68902088b24,0x68062390b24,0x62398b23,0x164091523,0x588a0091524,
    0x580e2211524,0xe4211523,0x84399503,0x843a14e3,0x82280803a14c5,0x2058842518ac5,0x180426a0ae4,0x18042698b04,0x1a4090b23,0x401a2090b24,
    0x68102090b24,0x104090b23,0x1c2099523,0x700a0099524,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x70026520aa4,0x1a010822518ac5,
    0x18842698ae4,0x101a4090b04,0x101a2090b24,0x40140098b24,0x102098b23,0x58040099524,0xe0221523,0xe2221503,0xe42214e3,0xe62214c3,
    0xe82214a3,0x10026520aa4,0x10146098ac4,0x10144098ae4,0x10142098b04,0x50040098b24,0xe01a0b23,0x20221523,0x38020221504,0x80e22214e4,
    0x80e42214c4,0x100080c42214a5,0x140201663a0085,0x180081641a0aa5,0x10944098ac4,0x50842098ae4,0x50042098b04,0x201a0b23,0x22221503,0x380222214e4,
    0x308422214c4,0x108c42214a4,0x189065a0084,0x189663a0084,0x109641a0aa4,0x588421a0ac4,0x580421a0ae4,0x221a0b03,0x242214e3,0x40380222214c5,
    0x20308422214a5,0x191045a0084,0x19166398084,0x590643a0084,0x20588421a0aa5,0x20580421a0ac5,0x241a0ae3,0x262214c3,0x400262214a4,0x122188425a0085,
    0x411c6098084,0x71106098084,0x588663a0084,0x600261a0aa4,0x261a0ac3,0x100262214a4,0x1c0381661a0085,0x160389641a0085,0x590e41a0084,0x588e61a0084,
    0x580e81a0084,0x100261a0aa4,0x101681a0084,0xe0201661a0085,0x80389641a0085,0x80588e41a0085,0x160200e61a0085,0x200e81a0084,0x109661a0084,0xe0209641a0085,
    0x588e0280221a0086,0x160208e41a0085,0x208e61a0084,0x590241a0084,0x162280241a0085,0x160388841a0085,0x390841a0084,0x708261a0084,0x1c0280261a0085,0x388861a0084,
    0x160100261a0085,0x380881a0084,0x80881a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 16 ⟨0,0,0,4,2⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,4,2⟩) (parts 3 16) words4 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x5a9522,0x700e0599524,0x700e2591524,0x164391523,0x162399523,0x1603a1523,0xa03a1523,0xa23a1503,0x6b8ae2,0x6b0b02,
    0x6a8b22,0x1006a0b23,0x102698b23,0x1a4390b23,0x1a2398b23,0x1403a0b23,0x428b22,0x405a1523,0x38080599524,0x100e2591524,
    0x20162391524,0x58080399524,0x803a1523,0x200a03a1504,0x200a23a14e4,0x406b0ae3,0x406a8b03,0x406a0b23,0x40040698b24,0x100e2690b24,
    0x181a2390b24,0x68060398b24,0x603a0b23,0x42599523,0x38082591524,0x162380a0089525,0x58082391524,0x82399523,0x823a1503,0x80280803a14e5,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x40042690b24,0x68902088b24,0x68062390b24,0x62398b23,0x1c4091523,0x708a0091524,
    0xe0580e0211525,0xe4211523,0x84399503,0x843a14e3,0x82280803a14c5,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a4110b23,0x401a2090b24,
    0x10068100090b25,0x104090b23,0x10162091524,0x16028040091525,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x1c018024520aa5,0x180446a0ac4,
    0x18044698ae4,0x181a4110b04,0x101a2090b24,0x1a040040090b25,0xe2198b23,0x58042091524,0xe0221523,0xe2221503,0xe42214e3,0xe62214c3,
    0xe82214a3,0x10824520aa4,0x10824518ac4,0x10944090ae4,0x50842090b04,0x50042090b24,0xe01a0b23,0x20221523,0x38020221504,0x80e22214e4,
    0x390202214c4,0x40388c22214a5,0x60709a43a0085,0x20609621a0aa5,0x51044090ac4,0x50844090ae4,0x50044090b04,0x201a0b23,0x22221503,0x380222214e4,
    0x40080e22214c5,0x100e0080c22214a6,0x189065a0084,0x140209643a0085,0x10180081621a0aa6,0x180089601a0ac5,0x14018044090ae5,0x221a0b03,0x242214e3,0x400242214c4,
    0x408242214a4,0x490445a0084,0x19166398084,0x590643a0084,0x608241a0aa4,0x600241a0ac4,0x241a0ae3,0x100242214c4,0x40400242214a5,0x60408445a0085,
    0x598e4198084,0x590e6198084,0x588663a0084,0x40600241a0aa5,0x100241a0ac4,0x108242214a4,0x1c0381661a0085,0x1c0389641a0085,0x590e41a0084,0x588e61a0084,
    0x580e81a0084,0x108241a0aa4,0x101681a0084,0xe0201661a0085,0x40389641a0085,0x80588e41a0085,0x160200e61a0085,0x200e81a0084,0x109661a0084,0xe0209641a0085,
    0x588e0280221a0086,0x160208e41a0085,0x208e61a0084,0x710241a0084,0x1c2280241a0085,0x38160380841a0086,0x390841a0084,0x40588241a0085,0x580a0100241a0086,0x388861a0084,
    0x160108241a0085,0x380881a0084,0x80881a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 16 ⟨0,0,0,3,3⟩ := by
  apply by_blocks (finishOK ⟨0,0,0,3,3⟩) (parts 3 16) words5 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x5a9522,0xe05a1523,0xe2599523,0x164391523,0x162399523,0x1603a1523,0x3a9522,0x3b1502,0x1806b0ae3,0x6b0b02,
    0x6a8b22,0xe06a0b23,0xe2698b23,0x1a4390b23,0x1a2398b23,0x1a03a0b23,0x3a8b22,0x405a1523,0x38040599524,0x100e2591524,
    0x10162391524,0x58040399524,0x803a1523,0x803a9503,0x803b14e3,0x406b0ae3,0x406a8b03,0x406a0b23,0x38040698b24,0x100e2690b24,
    0x101a2390b24,0x68040398b24,0x603a0b23,0x42599523,0x38082591524,0x708e2089524,0x58042391524,0x82399523,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x40042690b24,0x409a2088b24,0x68042390b24,0x62398b23,0x1c4091523,0x708e0091524,
    0x700e2211524,0xe4211523,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a4110b23,0x401a2110b24,
    0x409a0090b24,0x104090b23,0x162119523,0x381c0219524,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x1a2118b23,0x68100118b24,0xe2198b23,0x160121523,0xe0221523,0xe2221503,0xe42214e3,0xe62214c3,
    0x309241214a4,0x1a8120aa3,0x1a6120ac3,0x1a4120ae3,0x1a2120b03,0x1a0120b23,0xe01a0b23,0x20121523,0x28020121504,0x80a21214e4,
    0x80a41214c4,0x80a61214a4,0x1a0201c63a0085,0x8146120aa4,0x8144120ac4,0x8142120ae4,0x50020120b04,0x20120b23,0x22121503,0x280221214e4,
    0x288221214c4,0x88a41214a4,0x60101065a0085,0x189c63a0084,0x8944120aa4,0x50822120ac4,0x50022120ae4,0x22120b03,0x241214e3,0x280241214c4,
    0x288241214a4,0x410445a0084,0x191c6398084,0x710643a0084,0x50824120aa4,0x50024120ac4,0x24120ae3,0x861214c3,0x300861214a4,0x488465a0084,
    0x49166118084,0x59126118084,0x588663a0084,0x58066120aa4,0x66120ac3,0x881214a3,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x68120aa3,0x18168120084,0x12018166120085,0x6048964120085,0x2058924120085,0x16008126120085,0x8128120084,0x18966120084,0x12018964120085,
    0x12258822120085,0x16018924120085,0x8926120084,0x59064120084,0x12058864120085,0x12258024120085,0x49024120084,0x58866120084,0x16048066120085,0x6048824120085,
    0x58068120084,0x12008066120085,0x8068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 16 ⟨0,1,1,1,3⟩ := by
  apply by_blocks (finishOK ⟨0,1,1,1,3⟩) (parts 3 16) words6 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x5a9522,0xe05a1523,0xe2599523,0x164391523,0x162399523,0x1603a1523,0x3a9522,0xa03a9503,0x6b8ae2,0x6b0b02,
    0x6a8b22,0xe06a0b23,0xe2698b23,0x1a4390b23,0x1a2398b23,0x1403a0b23,0x3a8b22,0x405a1523,0x38080599524,0x100e2591524,
    0x20162391524,0x58080399524,0x803a1523,0x803a9503,0x200a03a94e4,0x406b0ae3,0x406a8b03,0x406a0b23,0x40040698b24,0x100e2690b24,
    0x181a2390b24,0x68060398b24,0x603a0b23,0x42599523,0x38082591524,0x588e2089524,0x58082391524,0x82399523,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x40042690b24,0x688e2088b24,0x68062390b24,0x62398b23,0x1c4091523,0x38162211524,
    0xe0580e0211525,0xe4211523,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a4090b23,0x401a2090b24,
    0x68102090b24,0x104090b23,0x1c2099523,0xe070020211525,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x70026520aa4,0x180446a0ac4,
    0x18044698ae4,0x101a4090b04,0x101a2090b24,0x40140098b24,0x102098b23,0x70040099524,0xe0221523,0xe2221503,0xe42214e3,0xe62214c3,
    0xe82214a3,0x10026520aa4,0x10146098ac4,0x10144098ae4,0x10142098b04,0x50040098b24,0xe01a0b23,0x20221523,0x38020221504,0x80e22214e4,
    0x80e42214c4,0xe0080c42214a5,0x1c0181a63a0085,0x20609621a0aa5,0x10944098ac4,0x50842098ae4,0x50042098b04,0x201a0b23,0x22221503,0x380222214e4,
    0x388222214c4,0x108c42214a4,0x189065a0084,0x189a63a0084,0x180089621a0aa5,0x180089601a0ac5,0x50044098ae4,0x221a0b03,0x242214e3,0x400242214c4,
    0x408242214a4,0x490445a0084,0x19166398084,0x590643a0084,0x608241a0aa4,0x600241a0ac4,0x241a0ae3,0x262214c3,0x400262214a4,0x60408445a0085,
    0x411c6098084,0x71106098084,0x588663a0084,0x600261a0aa4,0x261a0ac3,0x100262214a4,0x381681a0084,0x389661a0084,0x590e41a0084,0x588e61a0084,
    0x580e81a0084,0x100261a0aa4,0x101681a0084,0xe0201661a0085,0x40389641a0085,0x80588e41a0085,0x160200e61a0085,0x200e81a0084,0x109661a0084,0xe0209641a0085,
    0x162388221a0085,0x160208e41a0085,0x208e61a0084,0x710241a0084,0xe0588841a0085,0x38160380841a0086,0x390841a0084,0x708261a0084,0x381c0080841a0086,0x388861a0084,
    0x1c0100261a0085,0x380881a0084,0x80881a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 16 ⟨0,1,0,3,2⟩ := by
  apply by_blocks (finishOK ⟨0,1,0,3,2⟩) (parts 3 16) words7 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words8 : List ℕ := [
    0x5a9522,0xe05a1523,0xe2599523,0x164391523,0x162399523,0x1603a1523,0x3a9522,0x3b1502,0x6b8ae2,0x6b0b02,
    0xe06a8b03,0xe26a0b03,0xe4698b03,0x1a4398b03,0x1423a0b03,0x1403a8b03,0x3b0b02,0x405a1523,0x38040599524,0x100e2591524,
    0x10162391524,0x58080399524,0x803a1523,0x803a9503,0x803b14e3,0x406b0ae3,0x406a8b03,0x400406a0b04,0x100e2698b04,0x101a4390b04,
    0x18142398b04,0x680603a0b04,0x603a8b03,0x42599523,0xe020020591525,0x708e2089524,0x16010020391525,0x82399523,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x40042698b04,0x40842690b04,0x68862390b04,0x68062398b04,0x623a0b03,0x1c4091523,0x708e0091524,
    0x38960211524,0xe4211523,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x401a4090b04,0x40942090b04,
    0x10068102090b05,0x64398b03,0x1c2099523,0x1c038080091525,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x40142098b04,0x10050100098b05,0x104098b03,0x70040099524,0x38020219524,0x80e2219504,0x80e42194e4,0x40408a20994c5,
    0x40408a40994a5,0x10026520aa4,0x10146098ac4,0x10144098ae4,0x10142098b04,0x14040040098b05,0xe21a0b03,0x42099523,0x38022219504,0x100208a00994e5,
    0x100208a20994c5,0x40080100a40994a6,0x1c0181a63a0085,0x160101841a0aa5,0x10944098ac4,0x50842098ae4,0x50042098b04,0x380201a0b04,0x44099503,0x280440994e4,
    0x288440994c4,0x290440994a4,0x189065a0084,0x189a63a0084,0x89841a0aa4,0x608221a0ac4,0x600221a0ae4,0x221a0b03,0x460994e3,0x280460994c4,
    0x288460994a4,0x410445a0084,0x211a6398084,0x690843a0084,0x608241a0aa4,0x600241a0ac4,0x241a0ae3,0x200460994c4,0xa0200460994a5,0x488465a0084,
    0x411c6098084,0x71106098084,0x588663a0084,0x600261a0aa4,0x261a0ac3,0x208460994a4,0x381681a0084,0x389661a0084,0x590e41a0084,0x588e61a0084,
    0x580e81a0084,0x100261a0aa4,0x101681a0084,0xe0101661a0085,0x40389641a0085,0x40588e41a0085,0x160200e61a0085,0x200e81a0084,0x109661a0084,0x38080081641a0086,
    0x1c2388221a0085,0x58040080e41a0086,0x208e61a0084,0x710241a0084,0x1c2380241a0085,0xe2580841a0085,0x390841a0084,0x708261a0084,0x700e0200241a0086,0x388861a0084,
    0x1c0100261a0085,0xe0080861a0085,0x108261a0084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish8 : ready 16 ⟨0,2,0,2,2⟩ := by
  apply by_blocks (finishOK ⟨0,2,0,2,2⟩) (parts 3 16) words8 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words9 : List ℕ := [
    0x5a9522,0xe05a1523,0xe2599523,0x164391523,0x162399523,0x1603a1523,0x3a9522,0xa03a9503,0x1806b0ae3,0x6b0b02,
    0x6a8b22,0xe06a0b23,0xe2698b23,0x1a4390b23,0x1a2398b23,0x1403a0b23,0x3a8b22,0x405a1523,0x38080599524,0x100e2591524,
    0x10162391524,0x58040399524,0x803a1523,0x803a9503,0x200a03a94e4,0x406b0ae3,0x406a8b03,0x406a0b23,0x40040698b24,0x100e2690b24,
    0x101a2390b24,0x50040398b24,0x603a0b23,0x42599523,0x38082591524,0x708e2089524,0x58042391524,0x82399523,0x823a1503,0x823a94e3,
    0x426b0ac3,0x426a8ae3,0x426a0b03,0x42698b23,0x40042690b24,0x409a2088b24,0x50042390b24,0x62398b23,0x164111523,0x381c2211524,
    0x700e2211524,0xe4211523,0x84399503,0x843a14e3,0x843a94c3,0x446a8ac3,0x446a0ae3,0x44698b03,0x1a4110b23,0x401a2110b24,
    0x68102110b24,0x104110b23,0x162119523,0x381c0219524,0xe2219523,0xe4219503,0xe62194e3,0x863a14c3,0x466a8aa3,0x466a0ac3,
    0x1a6118ae3,0x1a4118b03,0x1a2118b23,0x68100118b24,0x102118b23,0x160121523,0xe0221523,0xe2221503,0xe42214e3,0xe62214c3,
    0x301261214a4,0x148120aa3,0x146120ac3,0x144120ae3,0x142120b03,0x140120b23,0xe01a0b23,0x20121523,0x28020121504,0x80a21214e4,
    0x80a41214c4,0x80a61214a4,0x140201c63a0085,0x8146120aa4,0x8144120ac4,0x8142120ae4,0x50020120b04,0x20120b23,0x22121503,0x280221214e4,
    0x288221214c4,0x88a41214a4,0x189065a0084,0x189c63a0084,0x8944120aa4,0x50822120ac4,0x50022120ae4,0x22120b03,0x841214e3,0xa0200221214c5,
    0x80288221214a5,0x410445a0084,0x191c6398084,0x710643a0084,0x6050822120aa5,0x68064120ac4,0x64120ae3,0x861214c3,0x300861214a4,0x408465a0084,
    0x49166118084,0x69126118084,0x708663a0084,0x2068064120aa5,0x66120ac3,0x881214a3,0x48168120084,0x48966120084,0x59124120084,0x58926120084,
    0x58128120084,0x68120aa3,0x18168120084,0x12018166120085,0x6048964120085,0x6058924120085,0x1a008126120085,0x8128120084,0x18966120084,0x12018964120085,
    0x12258822120085,0x16018924120085,0x8926120084,0x59064120084,0x12058864120085,0x16048864120085,0x49064120084,0x58866120084,0x16048066120085,0x48866120084,
    0x58068120084,0x12008066120085,0x8068120084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish9 : ready 16 ⟨0,1,0,1,4⟩ := by
  apply by_blocks (finishOK ⟨0,1,0,1,4⟩) (parts 3 16) words9 5 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x5e21,0x1506202,0x1485602,0x1206202,0x1205002,0x1204c02,0xf85a02,0xf85802,0x1004802,0xf84402,
    0xd06002,0xd05602,0xe84802,0xd04002,0x3821,0xb05e02,0xa85802,0xb04802,0xb04402,0xb83402,
    0x2c21,0x805e02,0x805802,0x884802,0x903e02,0x883402,0x803002,0x802202]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 2, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 2) firstWords 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 16 2 := by
  apply joined 16 2 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact finish8
  · exact finish9
  · exact False.elim h
end Case2

namespace Case3

def states : List Lane := [⟨0,0,3,3,3⟩,⟨1,2,2,2,2⟩,⟨1,1,3,2,2⟩,⟨0,2,3,3,1⟩,⟨0,1,3,3,2⟩,⟨0,1,4,0,4⟩,⟨0,0,4,2,3⟩,⟨0,2,4,0,3⟩,⟨1,1,2,1,4⟩,⟨1,1,1,3,3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x5a94e2,0x700e05994e4,0x700e25914e4,0x1642914e3,0x1623994e3,0x1603a14e3,0xa03a14e3,0x730cc2,0x728ce2,0x6a0b02,
    0x698b22,0xe0690b23,0x1a2388b23,0x1a0390b23,0x398b22,0x405a14e3,0x380805994e4,0x100e25914e4,0x81622914e4,0x580803994e4,
    0x803a14e3,0x280803a14c4,0x101806a0ac4,0x406a0ae3,0x40698b03,0x40690b23,0x38020688b24,0x68020388b24,0x60390b23,0x425994e3,
    0x380825914e4,0x588a20894e4,0x580222914e4,0x823994e3,0x823a14c3,0x109806a0aa4,0x426a0ac3,0x42698ae3,0x42690b03,0x1a2108b23,
    0x401a0088b24,0x102088b23,0x1c40914e3,0x281620914e4,0x700a20914e4,0xa40914e3,0x242994c3,0x242a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x1a0110b23,0x100090b23,0x101620914e4,0x160280400914e5,0xe22194e3,0xe42194c3,0xe62194a3,0x446a0a84,
    0x4070942090aa5,0x69020110ac4,0x81a2110ae4,0x68020110b04,0x40090b23,0x580420914e4,0xe02214e3,0xe22214c3,0xe42214a3,0x1065a0083,
    0x166420083,0x101c018142090aa6,0x1c018940090ac5,0x68022110ae4,0x42090b03,0x202214e3,0x380202214c4,0x80c22214a4,0x201045a0084,0x18166398084,
    0x181643a0084,0x50844090aa4,0x50044090ac4,0x44090ae3,0x222214c3,0x380222214a4,0x488425a0084,0x20904598084,0x18964398084,0x588623a0084,
    0x6050044090aa5,0x18044090ac4,0x242214a3,0x480445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x18844090aa4,0x180445a0084,
    0x381a6218084,0x389a4218084,0x688e4218084,0x680e6218084,0x863a0083,0x1a6220083,0x381a4220084,0x688e2220084,0x680e4220084,0xe6220083,
    0x101a4220084,0xe0081a2220085,0x1a0080e2220085,0x180e4220084,0x68842220084,0x10068022220085,0x40822220084,0x68044220084,0x40024220084,0x10024220084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 14 ⟨0,0,3,3,3⟩ := by
  apply by_blocks (finishOK ⟨0,0,3,3,3⟩) (parts 3 14) words0 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x5a94e2,0xe05a14e3,0xe25994e3,0x1643914e3,0x1623994e3,0x1603a14e3,0x3a94e2,0x6b0ac2,0x6a8ae2,0xe06a0ae3,
    0xe2698ae3,0x1a4390ae3,0x1a2398ae3,0x1a03a0ae3,0x3a8ae2,0x405a14e3,0x380405994e4,0x100e25914e4,0x101623914e4,0x580803994e4,
    0x803a14e3,0x803a94c3,0x406a8ac3,0x406a0ae3,0x38040698ae4,0x100e2690ae4,0x101a2390ae4,0x68060398ae4,0x603a0ae3,0x425994e3,
    0xe0200205914e5,0x708e20894e4,0x160100203914e5,0x823994e3,0x823a14c3,0x426a8aa3,0x426a0ac3,0x42698ae3,0x10010020690ae5,0x409a2088ae4,
    0x1a010020390ae5,0x62398ae3,0x1c40914e3,0x708e00914e4,0x389602114e4,0xe42114e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x688e0110ae4,0x409a0090ae4,0x104090ae3,0x1c20994e3,0x1c0380800914e5,0xe22194e3,0xe42194c3,0xe62194a3,0x466a0a83,
    0x1a6118aa3,0x1a4118ac3,0x1a2118ae3,0x10068040090ae5,0x102098ae3,0x700400994e4,0x380202194e4,0x80e22194c4,0x100200a20994a5,0x1065a0083,
    0x709a23a0084,0x1c018142098aa5,0x81a2118ac4,0x68020118ae4,0x40040098ae4,0x420994e3,0x280420994c4,0x288420994a4,0x101045a0084,0x1c0181a4398085,
    0x1c0181a23a0085,0x50842098aa4,0x50042098ac4,0x42098ae3,0x440994c3,0x280440994a4,0x408425a0084,0x188e4598084,0x18964398084,0x588623a0084,
    0x50044098aa4,0x44098ac3,0x460994a3,0x400445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x46098aa3,0x465a0083,
    0x401c6098084,0x409c4098084,0x70904098084,0x70106098084,0x663a0083,0x181c6098084,0x100101c4098085,0x6070902098085,0x1c010104098085,0x20106098084,
    0x189c4098084,0x10070842098085,0x1c040842098085,0x20904098084,0x70864098084,0x12070044098085,0x48844098084,0x70066098084,0x48046098084,0x18046098084]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 14 ⟨1,2,2,2,2⟩ := by
  apply by_blocks (finishOK ⟨1,2,2,2,2⟩) (parts 3 14) words1 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x5296e2,0x1005216e3,0x1025196e3,0x1444116e3,0x1424196e3,0x1404216e3,0x4296e2,0x1806a8ac3,0x6a8ae2,0x6a0b02,
    0xe0698b03,0xe2690b03,0x1a2390b03,0x1a0398b03,0x3a0b02,0x405216e3,0x400005196e4,0x1025116e4,0x1424116e4,0x500004196e4,
    0x4216e3,0x803a94c3,0x406a8ac3,0x406a0ae3,0x40698b03,0x38020690b04,0x101a2388b04,0x68020390b04,0x60398b03,0x425196e3,
    0x400025116e4,0x609020096e4,0x600024116e4,0x24196e3,0x823a14c3,0x426a8aa3,0x426a0ac3,0x42698ae3,0x42690b03,0x381a2088b04,
    0x100680e0088b05,0x62390b03,0x1441116e3,0x401820116e4,0x100601000116e5,0x1040116e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x680e0110b04,0x102090b03,0x1421196e3,0x500a01196e4,0x1020196e3,0xe42194c3,0xe62194a3,0x466a0a83,
    0x1a6118aa3,0x1a4118ac3,0x1a2118ae3,0x1a0118b03,0x100098b03,0x500001196e4,0x1000216e3,0xe22214c3,0xe42214a3,0x1065a0083,
    0x681c43a0084,0x140101c2098aa5,0x81a2118ac4,0x68020118ae4,0x40098b03,0x400216e3,0x380202214c4,0x80c22214a4,0x101045a0084,0x18166398084,
    0x181643a0084,0x60862098aa4,0x60062098ac4,0x42098ae3,0x222214c3,0x380222214a4,0x408425a0084,0x188e4598084,0x18964398084,0x588623a0084,
    0x50044098aa4,0x44098ac3,0x242214a3,0x480445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x46098aa3,0x465a0083,
    0x401c6098084,0x409c4098084,0x70904098084,0x70106098084,0x863a0083,0x1a6220083,0x381a4220084,0x688e2220084,0x680e4220084,0xe6220083,
    0x81a4220084,0xe0081a2220085,0x1a0080e2220085,0x80e4220084,0x68822220084,0x1a038022220085,0x38822220084,0x68044220084,0x38024220084,0x26220083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 14 ⟨1,1,3,2,2⟩ := by
  apply by_blocks (finishOK ⟨1,1,3,2,2⟩) (parts 3 14) words2 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x5a94e2,0xe05a14e3,0xe25994e3,0x1643914e3,0x1623994e3,0x1603a14e3,0x3a94e2,0x6b0ac2,0x6a8ae2,0x6a0b02,
    0x718d22,0x100710d23,0x1c2408d23,0x1c0410d23,0x418d22,0x405a14e3,0x380205994e4,0x100e25914e4,0x201623914e4,0x580203994e4,
    0x803a14e3,0x803a94c3,0x406a8ac3,0x406a0ae3,0x20698b03,0x60710d23,0x40040708d24,0x70040408d24,0x80410d23,0x425994e3,
    0xe0200205914e5,0x588e20894e4,0x580223914e4,0x823994e3,0x823a14c3,0x426a8aa3,0x426a0ac3,0x42698ae3,0x22690b03,0x1c2108d23,
    0x70100108d24,0x122108d23,0x1c40914e3,0x708a00914e4,0x1c0380a00914e5,0xe42114e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x1c0190d23,0x120110d23,0x1c20994e3,0x700a00994e4,0xc22194e3,0xc42194c3,0xc62194a3,0x446a0a84,
    0x8044698aa4,0x81a4110ac4,0x81a2110ae4,0x68040090b04,0x218d22,0x1c00a14e3,0xa00a14e3,0xa20a14c3,0xa40a14a3,0x1065a0083,
    0x166420083,0x181a010182090aa6,0x1a010980090ac5,0x68042090ae4,0xa0b02,0x400a14e3,0x280400a14c4,0x100a20a14a4,0x100100e25a0085,0x18166398084,
    0x181643a0084,0x101420a0aa4,0x500400a0ac4,0x400a0ae3,0x420a14c3,0x280420a14a4,0x388625a0084,0x188e4598084,0x18964398084,0x588623a0084,
    0x500420a0aa4,0x420a0ac3,0x440a14a3,0x480445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x440a0aa3,0x180445a0084,
    0x401c6098084,0x409c4098084,0x70904098084,0x70106098084,0x863a0083,0x1c60a0083,0x401c40a0084,0x709020a0084,0x701040a0084,0x1060a0083,
    0x181c40a0084,0x100101c20a0085,0x1c0101020a0085,0x201040a0084,0x708420a0084,0x1c0400420a0085,0x488420a0084,0x700640a0084,0x480440a0084,0x860a0083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 14 ⟨0,2,3,3,1⟩ := by
  apply by_blocks (finishOK ⟨0,2,3,3,1⟩) (parts 3 14) words3 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x5a94e2,0xe05a14e3,0xe25994e3,0x1643914e3,0x1623994e3,0x1603a14e3,0x3a94e2,0x1806a8ac3,0x6a8ae2,0x6a0b02,
    0x698b22,0xe0690b23,0x1a2388b23,0x1a0390b23,0x398b22,0x405a14e3,0x380805994e4,0x100e25914e4,0x201623914e4,0x580803994e4,
    0x803a14e3,0x803a94c3,0x406a8ac3,0x406a0ae3,0x40698b03,0x20690b23,0x38020688b24,0x68020388b24,0x20390b23,0x425994e3,
    0x380825914e4,0x588a20894e4,0x580823914e4,0x823994e3,0x823a14c3,0x426a8aa3,0x426a0ac3,0x42698ae3,0x42690b03,0x1a2088b23,
    0x680e0088b24,0xe2088b23,0x1c40914e3,0x708a00914e4,0x700a20914e4,0xe42114e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x1a0110b23,0x100090b23,0x1c20994e3,0x700a00994e4,0xa20994e3,0xa40994c3,0xa60994a3,0x446a0a84,
    0x2058942110aa5,0x81a4110ac4,0x81a2110ae4,0x68020110b04,0x98b22,0x700400994e4,0xc02214e3,0xc22214c3,0xc42214a3,0x1065a0083,
    0x166420083,0x1c018142098aa5,0x68822110ac4,0x68022110ae4,0x40098b03,0x202214e3,0x380202214c4,0x80c22214a4,0x100101225a0085,0x18166398084,
    0x181643a0084,0x50842098aa4,0x50042098ac4,0x42098ae3,0x222214c3,0x380222214a4,0x488425a0084,0x10924598084,0x18964398084,0x588623a0084,
    0x50044098aa4,0x44098ac3,0x242214a3,0x480445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x18044098aa4,0x180445a0084,
    0x401c6098084,0x409c4098084,0x70904098084,0x70106098084,0x863a0083,0x1a6220083,0x381a4220084,0x688e2220084,0x680e4220084,0xe6220083,
    0x81a4220084,0xe0081a2220085,0x1a0080e2220085,0x80e4220084,0x68822220084,0x1a038022220085,0x38822220084,0x68044220084,0x40024220084,0x26220083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 14 ⟨0,1,3,3,2⟩ := by
  apply by_blocks (finishOK ⟨0,1,3,3,2⟩) (parts 3 14) words4 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x599922,0x120591923,0x162489923,0x160491923,0x499922,0x4a1902,0x4a98e2,0x1a4618ac3,0x1a4610ae3,0x182690b03,
    0x180690b23,0xe0690b23,0xe2688b23,0x381a0388b24,0x398b22,0x60591923,0x48060589924,0x58020489924,0x20491923,0x20499903,
    0x204a18e3,0x803a94c3,0x101a2618ac4,0x101a2610ae4,0x10180690b04,0x40690b23,0x38040688b24,0x68040388b24,0x40390b23,0x162089923,
    0x58120089924,0x122089923,0x22491903,0x224998e3,0x823a14c3,0x1a010020620aa5,0x68042618ac4,0x68042610ae4,0x42690b03,0x1a2108b23,
    0x38180088b24,0xe2088b23,0x1a0211923,0x48060089924,0x20122089904,0x200224918e4,0x843994c3,0x843a14a3,0x10022620aa4,0x10022618ac4,
    0x1a4110ae3,0x1a2110b03,0x1a0110b23,0xe0110b23,0x219922,0x28062089904,0x288620898e4,0xa41194c3,0xa61194a3,0x18822620a84,
    0x10822618aa4,0x1a4118ac3,0x1a2118ae3,0x1a0118b03,0x118b22,0x221902,0x80280620898e5,0xa21214c3,0xa41214a3,0x1065a0083,
    0x1c63a0083,0x1a4120aa3,0x1a2120ac3,0x1a0120ae3,0x120b02,0x202218e3,0x280201214c4,0x80a21214a4,0x101045a0084,0x181c6398084,
    0x181c43a0084,0x2068140120aa5,0x68020120ac4,0x20120ae3,0x221214c3,0x280221214a4,0x408425a0084,0x108e4598084,0x189c4398084,0x708623a0084,
    0x50022120aa4,0x22120ac3,0x841214a3,0x400445a0084,0x48844598084,0x59124110084,0x6058842398085,0x160100623a0085,0x18022120aa4,0x465a0083,
    0x48166118084,0x48964118084,0x58924118084,0x58126118084,0x863a0083,0x166120083,0x48164120084,0x58922120084,0x58124120084,0x126120083,
    0x18164120084,0x12018162120085,0x16008122120085,0x8124120084,0x58822120084,0x16048022120085,0x48822120084,0x68084120084,0x12018022120085,0x86120083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 14 ⟨0,1,4,0,4⟩ := by
  apply by_blocks (finishOK ⟨0,1,4,0,4⟩) (parts 3 14) words5 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x5a1902,0x120599903,0x122591903,0x162491903,0x160499903,0x4a1902,0xa04216e3,0x730cc2,0x728ce2,0x38180698ae4,
    0x698b22,0xe0690b23,0x1a2388b23,0x1a0390b23,0x398b22,0x60599903,0x48060591904,0x8162289904,0x58020491904,0x20499903,
    0x4216e3,0x803a94c3,0x10182698ac4,0x10180698ae4,0x40698b03,0x40690b23,0x38020688b24,0x68040388b24,0x40390b23,0x62591903,
    0x48162089904,0x580a2089904,0x22491903,0x24196e3,0x823a14c3,0x10982698aa4,0x10980698ac4,0x42698ae3,0x42690b03,0x1a2108b23,
    0x680e0108b24,0xe2088b23,0x162091903,0x580a0091904,0xa2091903,0x1040116e3,0x242994c3,0x242a14a3,0x11180698aa4,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x1a0110b23,0x100090b23,0x1a0219903,0x28060091904,0x1020196e3,0xa41194c3,0xa61194a3,0x50964118a84,
    0x1a6118aa3,0x1a4118ac3,0x1a2118ae3,0x1a0118b03,0x118b22,0x221902,0x1000216e3,0xe22214c3,0xe42214a3,0x1065a0083,
    0x1c63a0083,0x14008162118aa5,0x81a2118ac4,0x68020118ae4,0x20118b03,0x400216e3,0x380202214c4,0x80c22214a4,0x101045a0084,0x18166398084,
    0x181643a0084,0x58862118aa4,0x58062118ac4,0x22118ae3,0x222214c3,0x380222214a4,0x488425a0084,0x20904598084,0x18964398084,0x588623a0084,
    0x50024118aa4,0x24118ac3,0x242214a3,0x480445a0084,0x48844598084,0x71104090084,0x8058862398085,0x160200623a0085,0x18024118aa4,0x465a0083,
    0x48166118084,0x48964118084,0x58924118084,0x58126118084,0x863a0083,0x1a6220083,0x381a4220084,0x688e2220084,0x680e4220084,0xe6220083,
    0x101a4220084,0xe0081a2220085,0x1a0100e2220085,0x100e4220084,0x68842220084,0x1a038042220085,0x38822220084,0x68044220084,0x40024220084,0x46220083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 14 ⟨0,0,4,2,3⟩ := by
  apply by_blocks (finishOK ⟨0,0,4,2,3⟩) (parts 3 14) words6 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x599922,0x120591923,0x162489923,0x160491923,0x499922,0x4a1902,0x329ce2,0x1a4618ac3,0x182698ae3,0x180698b03,
    0xe0698b03,0xe2690b03,0x381a2388b04,0x381a0390b04,0x3a0b02,0x60591923,0x48020589924,0x58020489924,0x20491923,0x20499903,
    0x204a18e3,0x803a94c3,0x81a2618ac4,0x60040698ae4,0x40698b03,0x38040690b04,0x101a2388b04,0x68040390b04,0x40398b03,0x162089923,
    0x58120089924,0x122089923,0x22491903,0x224998e3,0x823a14c3,0x1a010020620aa5,0x68042618ac4,0x42698ae3,0x42690b03,0x38182088b04,
    0xe0600e0088b05,0x42390b03,0x1a0211923,0x120091923,0x122091903,0x1240918e3,0x843994c3,0x843a14a3,0x24620aa3,0x24618ac3,
    0x184090ae3,0x182090b03,0x600e0090b04,0xe2090b03,0x219922,0x48060091904,0x201220918e4,0xe42194c3,0xe62194a3,0x10024620a84,
    0x1a6118aa3,0x1a4118ac3,0x1a2118ae3,0x1a0118b03,0x40040090b04,0x20219903,0x280620918e4,0xa21214c3,0xa41214a3,0x1065a0083,
    0x1c63a0083,0x1a4120aa3,0x1a2120ac3,0x1a0120ae3,0x120b02,0x222198e3,0x280201214c4,0x80a21214a4,0x100e45a0084,0x181c6398084,
    0x181c43a0084,0x81a2120aa4,0x68020120ac4,0x20120ae3,0x221214c3,0x280221214a4,0x408425a0084,0x108e4598084,0x189c4398084,0x708623a0084,
    0x50022120aa4,0x22120ac3,0x241214a3,0x400445a0084,0x1010048042598086,0x71104090084,0x6058842398085,0x160100623a0085,0x24120aa3,0x465a0083,
    0x48166118084,0x48964118084,0x58924118084,0x58126118084,0x863a0083,0x166120083,0x48164120084,0x58922120084,0x58124120084,0x126120083,
    0x18164120084,0x12008162120085,0x16008122120085,0x8124120084,0x58822120084,0x16048022120085,0x48822120084,0x68084120084,0x48024120084,0x86120083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 14 ⟨0,2,4,0,3⟩ := by
  apply by_blocks (finishOK ⟨0,2,4,0,3⟩) (parts 3 14) words7 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words8 : List ℕ := [
    0x5a1902,0x120599903,0x122591903,0x162491903,0x160499903,0x4a1902,0x3a94e2,0x1826a0ac3,0x1806a0ae3,0x6a0b02,
    0xe0698b03,0xe2690b03,0x1a2390b03,0x1a0398b03,0x3a0b02,0x60599903,0x48060591904,0x18162489904,0x58020491904,0x20499903,
    0x803a14e3,0x803a94c3,0x101806a0ac4,0x406a0ae3,0x40698b03,0x38040690b04,0x101a2388b04,0x68040390b04,0x40398b03,0x62591903,
    0x48162089904,0x12058120089905,0x22491903,0x823994e3,0x823a14c3,0x40600406a0aa5,0x426a0ac3,0x42698ae3,0x42690b03,0x401a2108b04,
    0x409a0088b04,0x42390b03,0x162191903,0x58120191904,0x122191903,0xe42114e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x68100110b04,0x102110b03,0x160199903,0x48020191904,0xe22194e3,0xe42194c3,0xe62194a3,0x466a0a83,
    0x1a6118aa3,0x1a4118ac3,0x1a2118ae3,0x1a0118b03,0xe0198b03,0x221902,0xa01214e3,0xa21214c3,0xa41214a3,0x1065a0083,
    0x1c63a0083,0x1a4120aa3,0x1a2120ac3,0x1a0120ae3,0x120b02,0x201214e3,0x280201214c4,0x80a21214a4,0x101045a0084,0x181c6398084,
    0x181c43a0084,0x8142120aa4,0x50020120ac4,0x20120ae3,0x221214c3,0x280221214a4,0x408425a0084,0x10904598084,0x189c4398084,0x708623a0084,
    0x50022120aa4,0x22120ac3,0x841214a3,0x400445a0084,0x40844598084,0x59124110084,0x58864398084,0x580643a0084,0x64120aa3,0x465a0083,
    0x48166118084,0x48964118084,0x58924118084,0x58126118084,0x663a0083,0x166120083,0x48164120084,0x58922120084,0x58124120084,0x126120083,
    0x18164120084,0x12018162120085,0x16008122120085,0x8124120084,0x58822120084,0x16048022120085,0x48822120084,0x58064120084,0x48064120084,0x66120083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish8 : ready 14 ⟨1,1,2,1,4⟩ := by
  apply by_blocks (finishOK ⟨1,1,2,1,4⟩) (parts 3 14) words8 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words9 : List ℕ := [
    0x5a1502,0xe0599503,0xe2591503,0x162391503,0x160399503,0x3a1502,0xa03a14e3,0x6b0ac2,0x6a8ae2,0x6a0b02,
    0xe0698b03,0xe2690b03,0x1a2390b03,0x1a0398b03,0x3a0b02,0x40599503,0x38080591504,0x10162389504,0x58080391504,0x80399503,
    0x803a14e3,0x200a03a14c4,0x406a8ac3,0x406a0ae3,0x40698b03,0x40040690b04,0x101a2388b04,0x68060390b04,0x60398b03,0x42591503,
    0x588e0089504,0x580e2209504,0x82391503,0x823994e3,0x823a14c3,0x426a8aa3,0x426a0ac3,0x42698ae3,0x42690b03,0x401a2088b04,
    0x68102088b04,0x62390b03,0x1c2091503,0x38160211504,0xe2211503,0xe42114e3,0x843994c3,0x843a14a3,0x446a0aa3,0x44698ac3,
    0x1a4110ae3,0x1a2110b03,0x401a0090b04,0x102090b03,0x58040091504,0xe0219503,0xe22194e3,0xe42194c3,0xe62194a3,0x1c018024518a85,
    0x18044698aa4,0x181a4110ac4,0x81a2110ae4,0x68040090b04,0xe0198b03,0x221502,0xe02214e3,0xe22214c3,0xe42214a3,0x1065a0083,
    0x709a23a0084,0x10944090aa4,0x50842090ac4,0x50042090ae4,0x1a0b02,0x202214e3,0x380202214c4,0x80e22214a4,0x181045a0084,0x1c0181a4398085,
    0x1c0181a23a0085,0x180081601a0aa5,0x50044090ac4,0x201a0ae3,0x222214c3,0x380222214a4,0x408425a0084,0x18904598084,0x18964398084,0x588623a0084,
    0x600221a0aa4,0x221a0ac3,0x242214a3,0x400445a0084,0x48844598084,0x71104090084,0x58864398084,0x580643a0084,0x241a0aa3,0x665a0083,
    0x38166198084,0x38964198084,0x588e4198084,0x580e6198084,0x663a0083,0x1661a0083,0x381641a0084,0x588e21a0084,0x580e41a0084,0xe61a0083,
    0x101641a0084,0xe0081621a0085,0x160080e21a0085,0x200e41a0084,0x588221a0084,0x160380221a0085,0x388821a0084,0x580241a0084,0x380841a0084,0x861a0083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish9 : ready 14 ⟨1,1,1,3,3⟩ := by
  apply by_blocks (finishOK ⟨1,1,1,3,3⟩) (parts 3 14) words9 4 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x5e1806203,0x561686203,0x501585e03,0x5641,0x4a1706203,0x4a1486203,0x158ce02,0x481305a03,0x481285203,0x481284c03,
    0x178c202,0x3e1605a03,0x3e1485603,0x441285c03,0x3e1285603,0x3e1284e03,0xf8da02,0x3e1005003,0xf8cc02,0x3e1004203,
    0x188b602,0x341606003,0x158b802,0x381285e03,0x341285003,0x381204a03,0x3a0f86003,0x381005203,0x3a1084803,0x341004203,
    0x360e06203,0x380e85403,0x340d84c03,0xe0c402,0xe0b402,0x2e1705e03,0x2c1406203,0x160aa02,0x301206003,0x2e1205603,
    0x2e1204e03,0x2c1086203,0x2e1105403,0x2a1004c03,0x2c1084403,0x2e0d05a03,0x2c0e05603,0x2c0e04e03,0x300d83e03,0xe0ac02,
    0x2c0c05c03,0x2a0b85803,0x2a0c04a03,0x2c0b83e03,0x2a0b83a03,0x2c0b83003,0x201806203,0x241505e03,0x201405603,0x241205a03,
    0x241205603,0x130a002,0x241005e03,0x220f85203,0x220f84c03,0x240f84403,0x220e06203,0x200d85803,0x200e04c03,0x220e03e03,
    0x240d03603,0x240b05e03,0x240b05203,0x200b84a03,0x240a84003,0x220c03803,0xb8a002,0x200906203,0x200885003,0x200904a03,
    0x220904403,0x220903403,0x200903003,0x200882403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 3, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 3) firstWords 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 14 3 := by
  apply joined 14 3 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact finish8
  · exact finish9
  · exact False.elim h
end Case3

namespace Case4

def states : List Lane := [⟨0,3,3,3,3⟩,⟨1,3,3,3,2⟩,⟨1,2,3,3,3⟩,⟨1,3,2,3,3⟩,⟨1,3,3,2,3⟩,⟨0,0,1,4,7⟩,⟨0,1,0,4,7⟩,⟨1,1,1,1,8⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x5914e2,0xe05894e3,0x1603894e3,0x3914e2,0x3994c2,0x3a14a2,0x6a0aa2,0x698ac2,0x690ae2,0xe0688ae3,
    0x1a0388ae3,0x390ae2,0x205894e3,0x580e00814e4,0x203894e3,0x803914c3,0x803994a3,0x6a0a83,0x40698aa3,0x40690ac3,
    0x20688ae3,0x680e0080ae4,0x20388ae3,0x1600894e3,0xe00894e3,0x380a00894c4,0x823914a3,0x82399483,0x42698a83,0x42690aa3,
    0x68180088ac4,0x1a0088ae3,0xe0088ae3,0x914e2,0xa00914c3,0xa20914a3,0xa4091483,0x24518a63,0x144090a83,0x142090aa3,
    0x140090ac3,0x90ae2,0x400914c3,0x280400914a4,0x100a2091484,0x104598063,0x164418063,0x10142090a84,0x50040090aa4,0x40090ac3,
    0x420914a3,0x1005a0083,0x102598083,0x701a2390084,0x701a0398084,0x160420083,0x42090aa3,0x405a0083,0x40040598084,0x100e2590084,
    0x18162390084,0x58060398084,0x603a0083,0x42598083,0x40042590084,0x70902088084,0x58062390084,0x62398083,0x1c4090083,0x401c2090084,
    0x70102090084,0x104090083,0x101c2090084,0x1c040040090085,0x10102090084,0x70042090084,0x40042090084,0x44090083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 11 ⟨0,3,3,3,3⟩ := by
  apply by_blocks (finishOK ⟨0,3,3,3,3⟩) (parts 3 11) words0 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x5994c2,0xe05914c3,0x1623894c3,0x1603914c3,0x3994c2,0x3a14a2,0x6a0aa2,0x698ac2,0x710ce2,0x100708ce3,
    0x1c0408ce3,0x410ce2,0x205914c3,0x380205894c4,0x580203894c4,0x203914c3,0x803994a3,0x406a0a83,0x40698aa3,0x20690ac3,
    0x40708ce3,0x70100100ce4,0x40408ce3,0x1620894c3,0x580e00894c4,0xe20894c3,0x823914a3,0x82399483,0x42698a83,0x42690aa3,
    0x1a2088ac3,0x1c0108ce3,0x100108ce3,0x1c00914c3,0xc01114c3,0xc21114a3,0xc4111483,0x44698a63,0x1a4110a83,0x1a2110aa3,
    0x1a0110ac3,0x110ce2,0x994c2,0xa00994a3,0xa2099483,0x104598063,0x701a2398064,0x142098a83,0x140098aa3,0x98ac2,
    0x400994a3,0xe05a0083,0xe2598083,0x164390083,0x162398083,0x1603a0083,0x40098aa3,0x405a0083,0x40040598084,0x100e2590084,
    0x18162390084,0x58060398084,0x603a0083,0x42598083,0x40042590084,0x708e2088084,0x58062390084,0x62398083,0x1c4090083,0x401c2090084,
    0x70102090084,0x104090083,0x1c2098083,0x70100098084,0x102098083,0x70040098084,0x40040098084,0x42098083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 11 ⟨1,3,3,3,2⟩ := by
  apply by_blocks (finishOK ⟨1,3,3,3,2⟩) (parts 3 11) words1 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x5994c2,0xe05914c3,0x1623894c3,0x1603914c3,0x3994c2,0x3a14a2,0x6a0aa2,0x698ac2,0x690ae2,0xe0688ae3,
    0x1a0388ae3,0x390ae2,0x405914c3,0x380205894c4,0x580203894c4,0x803914c3,0x803994a3,0x406a0a83,0x40698aa3,0x40690ac3,
    0x20688ae3,0x680e0080ae4,0x20388ae3,0x1620894c3,0x580a00894c4,0x380a00894c4,0x823914a3,0x82399483,0x42698a83,0x42690aa3,
    0x1a2108ac3,0x1a0088ae3,0xe0088ae3,0x1c00914c3,0xa00914c3,0xa20914a3,0xa4091483,0x44698a63,0x70142090a84,0x1a2110aa3,
    0x1a0110ac3,0x90ae2,0x2194c2,0xc02194a3,0xc2219483,0x104598063,0x681c2398064,0x10142090a84,0x50040090aa4,0x40090ac3,
    0x202194a3,0x1005a0083,0x102598083,0x164390083,0x162398083,0x1603a0083,0x42090aa3,0x405a0083,0x40040598084,0x100e2590084,
    0x18162390084,0x58060398084,0x603a0083,0x42598083,0x40042590084,0x58902088084,0x58062390084,0x62398083,0x1c4090083,0x401c2090084,
    0x70102090084,0x104090083,0x1a2218083,0x680e0218084,0xe2218083,0x68020218084,0x38020218084,0x22218083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 11 ⟨1,2,3,3,3⟩ := by
  apply by_blocks (finishOK ⟨1,2,3,3,3⟩) (parts 3 11) words2 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x5914e2,0xe05894e3,0x1603894e3,0x3914e2,0x3994c2,0x3a14a2,0x6a0aa2,0x698ac2,0xe0690ac3,0x1a2388ac3,
    0x140390ac3,0x398ac2,0x205894e3,0x580e00814e4,0x203894e3,0x803914c3,0x803994a3,0x406a0a83,0x40698aa3,0x40690ac3,
    0x38020688ac4,0x50020388ac4,0x60390ac3,0x1600894e3,0xe00894e3,0xe22094c3,0x823914a3,0x82399483,0x42698a83,0x42690aa3,
    0x1a2088ac3,0x500e0088ac4,0x102088ac3,0x914e2,0xe02114c3,0xe22114a3,0x400a2091484,0x24518a63,0x144090a83,0x142090aa3,
    0x140090ac3,0x100090ac3,0x400914c3,0x280400914a4,0x100a2091484,0x104598063,0x701a2398064,0x182198a83,0x180198aa3,0x198ac2,
    0x420914a3,0x1005a0083,0x102598083,0x1a4390083,0x1a2398083,0x1a03a0083,0x20198aa3,0x405a0083,0x40040598084,0x100e2590084,
    0x18162390084,0x58060398084,0x603a0083,0x42598083,0x40042590084,0x70902088084,0x58062390084,0x62398083,0x1c4090083,0x401c2090084,
    0x70102090084,0x104090083,0x162198083,0x580e0198084,0xe2198083,0x58020198084,0x38020198084,0x22198083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 11 ⟨1,3,2,3,3⟩ := by
  apply by_blocks (finishOK ⟨1,3,2,3,3⟩) (parts 3 11) words3 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x5918e2,0x1205898e3,0x1604898e3,0x4918e2,0x3994c2,0x3a14a2,0x6a0aa2,0x698ac2,0xe0690ac3,0x1a2388ac3,
    0x1a0390ac3,0x398ac2,0x205898e3,0x581200818e4,0x204898e3,0x403914c3,0x803994a3,0x406a0a83,0x40698aa3,0x40690ac3,
    0x38020688ac4,0x68020388ac4,0x40390ac3,0x1600898e3,0x1200898e3,0xe20894c3,0x823914a3,0x82399483,0x42698a83,0x42690aa3,
    0x68180088ac4,0x38180088ac4,0xe2088ac3,0x918e2,0xe02114c3,0xe22114a3,0x400a2091484,0x24618a63,0x184090a83,0x182090aa3,
    0x180090ac3,0x100090ac3,0x1194c2,0xa01194a3,0xa2119483,0x104598063,0x681c2398064,0x142118a83,0x140118aa3,0x118ac2,
    0x201194a3,0xe05a0083,0xe2598083,0x1c4390083,0x1c2398083,0x1c03a0083,0x20118aa3,0x405a0083,0x40040598084,0x100e2590084,
    0x10162390084,0x58060398084,0x603a0083,0x42598083,0x40042590084,0x708e2088084,0x58062390084,0x62398083,0x1c4090083,0x401c2090084,
    0x70102090084,0x104090083,0x162118083,0x58120118084,0x122118083,0x58020118084,0x48020118084,0x22118083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 11 ⟨1,3,3,2,3⟩ := by
  apply by_blocks (finishOK ⟨1,3,3,2,3⟩) (parts 3 11) words4 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x581522,0x281522,0x289502,0x2914e2,0x2994c2,0x2a14a2,0x1c0518aa3,0x6192c2,0x690ae2,0x688b02,
    0x680b22,0x400b22,0x101522,0xa0101503,0x402894e3,0x402914c3,0x402994a3,0x40520a83,0x40518aa3,0x40510ac3,
    0x40508ae3,0x140100b03,0x100b22,0x109502,0xa01094e3,0xa21094c3,0x422914a3,0x42299483,0x42518a83,0x42510aa3,
    0x142108ac3,0x140108ae3,0x108b02,0x2114e2,0x280801094c4,0x200a21094a4,0x84291483,0x18042518a64,0x18042510a84,0x18142108aa4,
    0x50060108ac4,0x190ae2,0x2194c2,0x280821094a4,0x28882109484,0x104598063,0x164418063,0x182198a83,0x180198aa3,0x198ac2,
    0x2214a2,0x100720083,0x102598083,0x164410083,0x162418083,0x160420083,0x1a0aa2,0x60720083,0x40040598084,0x18102590084,
    0x18162410084,0x58060418084,0x80420083,0x42598083,0x40042590084,0x58902108084,0x58062410084,0x82418083,0x164190083,0x48162190084,
    0x58122190084,0x124190083,0x162198083,0x580a0198084,0x122198083,0x1601a0083,0xa01a0083,0x401a0083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 11 ⟨0,0,1,4,7⟩ := by
  apply by_blocks (finishOK ⟨0,0,1,4,7⟩) (parts 3 11) words5 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x581522,0x160281503,0x1602894e3,0x1c02914c3,0x4998c2,0x1002994a3,0x520aa2,0x518ac2,0x510ae2,0x508b02,
    0x500b22,0x400b22,0x101522,0xa0101503,0x402894e3,0x402914c3,0x402994a3,0x40520a83,0x40518aa3,0x40510ac3,
    0x40508ae3,0x140100b03,0x100b22,0x109502,0xa01094e3,0xa21094c3,0x422914a3,0x42299483,0x42518a83,0x42510aa3,
    0x142108ac3,0x140108ae3,0x108b02,0x2114e2,0x280801094c4,0x200a21094a4,0x18042291484,0x18042518a64,0x64510a83,0x18142108aa4,
    0x50060108ac4,0x190ae2,0x2194c2,0x1002194a3,0x102219483,0x104698063,0x164418063,0x182198a83,0x180198aa3,0x198ac2,
    0x2214a2,0x100720083,0x102698083,0x164410083,0x162418083,0x160420083,0x1a0aa2,0x60720083,0x40040698084,0x18102590084,
    0x18162410084,0x58060418084,0x60420083,0x42698083,0x40042590084,0x58902108084,0x58062410084,0x62418083,0x164190083,0x40162190084,
    0x58122190084,0x124190083,0x162198083,0x58120198084,0x122198083,0x1601a0083,0x100220083,0x401a0083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 11 ⟨0,1,0,4,7⟩ := by
  apply by_blocks (finishOK ⟨0,1,0,4,7⟩) (parts 3 11) words6 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x589502,0x160381503,0x389502,0xa03894e3,0xe22894c3,0xe22914a3,0x1c2510aa3,0x1c2508ac3,0x180688ae3,0x688b02,
    0x1a0380b03,0x388b02,0x160101503,0xe0201503,0x403894e3,0x380802894c4,0x400402914a4,0x70040518a84,0x70040510aa4,0x70060508ac4,
    0x40688ae3,0x1a0100b03,0x100100b03,0x109502,0xa01094e3,0xa21094c3,0x422914a3,0x42299483,0x42518a83,0x42510aa3,
    0x142108ac3,0x140108ae3,0x108b02,0x1114e2,0xa01114c3,0xa21114a3,0xa4111483,0x44518a63,0x144110a83,0x142110aa3,
    0x140110ac3,0x110ae2,0x1194c2,0xa01194a3,0xa2119483,0x104718063,0x1c4418063,0x142118a83,0x140118aa3,0x118ac2,
    0x1214a2,0x100720083,0x102718083,0x1c4410083,0x162418083,0x160420083,0x120aa2,0x60720083,0x40040718084,0x18102710084,
    0x10162410084,0x58040418084,0x80420083,0x62718083,0x40042710084,0x58902108084,0x58042410084,0x82418083,0x1c4110083,0x40162110084,
    0x58102110084,0x104110083,0x162118083,0x58100118084,0x122118083,0x160120083,0x120120083,0x60120083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 11 ⟨1,1,1,1,8⟩ := by
  apply by_blocks (finishOK ⟨1,1,1,1,8⟩) (parts 3 11) words7 3 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x5e3806203,0x5e3605c03,0x583705e03,0x583506203,0x583485603,0x623285e03,0x5e3305603,0x583206203,0x1594e02,0x1204c1786004,
    0x1204c1605e04,0x1204c1505804,0x1215e02,0x1215602,0x1204a1304e04,0x1794202,0x623005603,0x582f85e03,0x563105803,0x1004c1705e04,
    0x1104a1586204,0x1004c1485604,0x100481306204,0xf84a1385804,0x110481284c04,0x100421786204,0xf8401606204,0xf8401405804,0xf8401305e04,0xf8441285804,
    0x108441204a04,0xf8401085e04,0x100421105604,0x100421104804,0xf8401084404,0x1893602,0x5e2e05803,0x562e86203,0x582d05603,0xd84c1786204,
    0xd04a1606204,0xd04a1405804,0xd04a1305e04,0xe8481305604,0xe0481284e04,0xe0401786204,0xe0401405e04,0xe83e1585804,0xe0441285e04,0xd0401305604,
    0xd8441204c04,0xe0401106004,0xe0401105604,0xd0421104a04,0xe83e1004204,0xe03a1786004,0xe03a1585e04,0xe03a1505804,0xd0381285a04,0xe03a1205804,
    0xd0381284e04,0xe03a1005c04,0xd0381005804,0xd03a1084a04,0xe03a0f84004,0xd8380e86204,0xd0360e05804,0xd0380e84a04,0xd8380e83e04,0xd0360e03a04,
    0x5e2b86203,0x622b05803,0x562c05e03,0x1612a02,0xb04c1786204,0xb04c1405e04,0xc0481585804,0xc0481286204,0xb04c1385604,0xb0481304e04,
    0xb8441786004,0xb8441585e04,0xb8441505804,0xc03e1285e04,0xb0441305604,0x2c120be03,0xb8401105c04,0xc03e1005604,0xb83e1004e04,0xb83e1004404,
    0xb83a1705e04,0xb8341605e04,0xb83a1485604,0xb83a1206204,0xb0341305804,0x2c120b403,0xb8341006204,0xb0381105804,0xb03a0f84c04,0xb03a0f84204,
    0xb0380e86204,0xb8340e85604,0xa8380e84a04,0xa8380e84004,0xc0340d83804,0xb0301806204,0xb0301586204,0xb0301405604,0xb8301205e04,0xa8301285804,
    0xb0301204c04,0xb02e1106204,0xb0300f85804,0xa82e1104a04,0xa82e1004404,0xb0300e05e04,0xa82e0e85804,0xa82c0e84c04,0xa8300e04004,0xb8300d03604,
    0xa82e0c05e04,0xb02e0c05204,0xa82c0c04c04,0xa82e0c04004,0xb02e0c03404,0xa82c0b83004,0x1792402,0x622885003,0x562986003,0x1592602,
    0x90481685e04,0x884c1486204,0x804a1405804,0x804a1305a04,0x804a1385804,0x4a120a003,0x88441706204,0x90401485e04,0x80401405804,0x88441305c04,
    0x80401305804,0x40120a003,0x88421106204,0x90401105404,0x883e1104c04,0x883e1084404,0x90341685e04,0x903a1505e04,0x98381505604,0x88341306204,
    0x88341305004,0x803a1284c04,0x88381106204,0x88381105004,0x803a1084a04,0x803a1004204,0x90340d85e04,0x98360e05604,0x80360e84c04,0x90340d84404,
    0x90340d83a04,0x88301706204,0x802e1605a04,0x982e1505604,0x902c1385e04,0x80301285804,0x802e1284e04,0x88300f86204,0x88300f85004,0x802e1004e04,
    0x80301004204,0x982c0e06004,0x802e0e85804,0x80300d84c04,0x88300d04204,0x88300d03804,0x982c0b85c04,0x982a0b85604,0x882a0c04c04,0x2c2803e03,
    0x2c2803403,0x982a0b02e04,0x5c080de03,0x54080e203,0x52080d603,0x80261286004,0x80221305004,0x80221304e04,0x80241005a04,0x88241105204,
    0x80241004e04,0x88260f84204,0x88260e05c04,0x88240d05204,0x88240d04e04,0x80240e84004,0x80240d83a04,0x80260b86004,0x90260b05404,0x202b04a03,
    0x202b04003,0x80260b83604,0x90260a82c04,0x202885e03,0x202885603,0x80220904e04,0x80220984204,0x80240983604,0x88240982a04,0x80220902604]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 4, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 4) firstWords 7 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 11 4 := by
  apply joined 11 4 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact False.elim h
end Case4

namespace Case5

def states : List Lane := [⟨3,3,3,3,3⟩,⟨2,4,3,3,3⟩,⟨2,3,4,3,3⟩,⟨2,3,3,4,3⟩,⟨1,2,3,3,6⟩,⟨0,0,1,7,7⟩,⟨0,1,0,7,7⟩,⟨1,1,1,4,8⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x599482,0xe0591483,0x162389483,0x160391483,0x399482,0x698a82,0xe0690a83,0x1a2388a83,0x1a0390a83,0x398a82,
    0x40591483,0x38020589484,0x58020389484,0x80391483,0x40698a63,0x40690a83,0x38020688a84,0x68020388a84,0x60390a83,0x1c2089483,
    0x700e0089484,0xe2209483,0x82391463,0x42690a63,0x1a2108a83,0x401a0088a84,0x102088a83,0x1c0091483,0xe0211483,0x400a0091464,
    0x701a2390044,0x70140090a64,0x1a0110a83,0x100090a83,0x40091483,0x28040091464,0x100e2590044,0x18162390044,0x50040090a64,0x40090a83,
    0x42091463,0x40042590044,0x70902088044,0x58062390044,0x42090a63,0x1c4090043,0x401c2090044,0x70102090044,0x104090043,0x101c2090044,
    0x1c040040090045,0x10102090044,0x70042090044,0x40042090044,0x44090043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 9 ⟨3,3,3,3,3⟩ := by
  apply by_blocks (finishOK ⟨3,3,3,3,3⟩) (parts 3 9) words0 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x5914a2,0xe05894a3,0x1603894a3,0x3914a2,0x399482,0x698a82,0x710ca2,0x100708ca3,0x1c0408ca3,0x410ca2,
    0x205894a3,0x580e00814a4,0x203894a3,0x80391483,0x40698a63,0x40690a83,0x40708ca3,0x70100100ca4,0x40408ca3,0x1c00894a3,
    0xe00894a3,0xe2209483,0x82391463,0x42690a63,0x68180088a84,0x1c0188ca3,0x100108ca3,0x914a2,0xc0111483,0x400a0091464,
    0x701a2390044,0x142090a63,0x140090a83,0x110ca2,0x40091483,0xe0598063,0xe2590063,0x1a2390063,0x1a0398063,0x40090a83,
    0x40598063,0x40040590064,0x10162388064,0x58060390064,0x60398063,0x42590063,0x401c2088064,0x70102088064,0x62390063,0x1c2090063,
    0x70100090064,0x102090063,0x70040090064,0x40040090064,0x42090063]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 9 ⟨2,4,3,3,3⟩ := by
  apply by_blocks (finishOK ⟨2,4,3,3,3⟩) (parts 3 9) words1 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x5918a2,0x1205898a3,0x1604898a3,0x4918a2,0x399482,0x698a82,0x690aa2,0xe0688aa3,0x1a0388aa3,0x390aa2,
    0x205898a3,0x581200818a4,0x204898a3,0x80391483,0x40698a63,0x40690a83,0x20688aa3,0x680e0080aa4,0x20388aa3,0x1600898a3,
    0x1200898a3,0x380a0089484,0x82391463,0x42690a63,0x1a2108a83,0x1a0108aa3,0xe0088aa3,0x918a2,0xa0091483,0xa2091463,
    0x681c2390044,0x182090a63,0x180090a83,0x90aa2,0x40091483,0xe0598063,0xe2590063,0x162390063,0x160398063,0x40090a83,
    0x40598063,0x40040590064,0x10162388064,0x58060390064,0x60398063,0x42590063,0x401c2088064,0x58102088064,0x62390063,0x1c2090063,
    0x70100090064,0x102090063,0x70040090064,0x40040090064,0x42090063]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 9 ⟨2,3,4,3,3⟩ := by
  apply by_blocks (finishOK ⟨2,3,4,3,3⟩) (parts 3 9) words2 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x5914a2,0xe05894a3,0x1603894a3,0x3914a2,0x399482,0x698a82,0x690aa2,0xe0688aa3,0x1a0388aa3,0x390aa2,
    0x205894a3,0x580e00814a4,0x203894a3,0x80391483,0x40698a63,0x40690a83,0x20688aa3,0x680e0080aa4,0x20388aa3,0x1600894a3,
    0xe02094a3,0xe2209483,0x82391463,0x42690a63,0x1a2108a83,0x1a0088aa3,0x100088aa3,0x914a2,0xa0091483,0xa2091463,
    0x701a2390044,0x142090a63,0x140090a83,0x90aa2,0x40091483,0x100598063,0x102590063,0x162390063,0x160398063,0x40090a83,
    0x40598063,0x40040590064,0x18162388064,0x58060390064,0x60398063,0x42590063,0x401c2088064,0x58102088064,0x62390063,0x1c2090063,
    0x70100090064,0x102090063,0x70040090064,0x40040090064,0x42090063]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 9 ⟨2,3,3,4,3⟩ := by
  apply by_blocks (finishOK ⟨2,3,3,4,3⟩) (parts 3 9) words3 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x5894c2,0x1602814c3,0x3894c2,0xe02894a3,0xe0291483,0x1a2608a83,0x180688aa3,0x688ac2,0x680ae2,0x380ae2,
    0x1601014c3,0xa01014c3,0x402894a3,0x40291483,0x101c0510a64,0x70060508a84,0x40688aa3,0x1a0100ac3,0x100ae2,0x1094c2,
    0xa01094a3,0xa2109483,0x42291463,0x42510a63,0x142108a83,0x140108aa3,0x108ac2,0x1114a2,0xa0111483,0xa2111463,
    0x164410043,0x142110a63,0x140110a83,0x110aa2,0x219482,0x100718063,0x102590063,0x162410063,0x160418063,0x60110a83,
    0x718082,0x100590083,0x1c2388083,0x160410083,0x418082,0x40590083,0x40040588084,0x58040388084,0x80410083,0x162108083,
    0x58100108084,0x122108083,0x160110083,0x120110083,0x218082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 9 ⟨1,2,3,3,6⟩ := by
  apply by_blocks (finishOK ⟨1,2,3,3,6⟩) (parts 3 9) words4 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x1501,0x2814e2,0x2894c2,0x2914a2,0x299482,0x518a82,0x510aa2,0x508ac2,0x500ae2,0xb01,
    0x2014e2,0xa02014c3,0x802894a3,0x80291483,0x60518a63,0x60510a83,0x60508aa3,0x140180ac3,0x180ae2,0x2094c2,
    0xa02094a3,0xa2209483,0x82291463,0x62510a63,0x62508a83,0x18140180aa4,0x188ac2,0x2114a2,0x48000209484,0x180a2009464,
    0x1a4290043,0x18142008a64,0x50080188a84,0x190aa2,0x219482,0x100598063,0x102590063,0x1a2290063,0x58100290064,0x198a82,
    0x598082,0x100590083,0x162408083,0x160410083,0x498082,0x60590083,0x40060588084,0x58060408084,0x60410083,0x162188083,
    0x580a0188084,0x122188083,0x160190083,0xa0190083,0x198082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 9 ⟨0,0,1,7,7⟩ := by
  apply by_blocks (finishOK ⟨0,0,1,7,7⟩) (parts 3 9) words5 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x1501,0x2814e2,0x2894c2,0x2914a2,0x299482,0x518a82,0x510aa2,0x508ac2,0x500ae2,0xb01,
    0x2014e2,0xa02014c3,0x802894a3,0x60291483,0x60518a63,0x60510a83,0x60508aa3,0x140180ac3,0x180ae2,0x2094c2,
    0x200a02014a4,0x82289483,0x62291463,0x62510a63,0x142188a83,0x140188aa3,0x188ac2,0x2114a2,0x48000209484,0x180a2009464,
    0x1a4290043,0x18142008a64,0x18140188a84,0x190aa2,0x219482,0xa0698063,0x122510063,0x162410063,0x160418063,0x198a82,
    0x698082,0x100590083,0x162408083,0x160410083,0x418082,0x60590083,0x40060588084,0x58060408084,0x60410083,0x162188083,
    0x58120188084,0x122188083,0x160190083,0x120190083,0x198082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 9 ⟨0,1,0,7,7⟩ := by
  apply by_blocks (finishOK ⟨0,1,0,7,7⟩) (parts 3 9) words6 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x1501,0x2814e2,0x2894c2,0x2914a2,0x299482,0x518a82,0x510aa2,0x508ac2,0x500ae2,0xb01,
    0x1014e2,0xa01014c3,0x402894a3,0x40291483,0x40518a63,0x40510a83,0x40508aa3,0x140100ac3,0x100ae2,0x1094c2,
    0xa01094a3,0xa2109483,0x42291463,0x42510a63,0x142108a83,0x140108aa3,0x108ac2,0x2114a2,0x100211483,0x102211463,
    0x1c4290043,0x182190a63,0x180190a83,0x190aa2,0x219482,0x100718063,0x102710063,0x162410063,0x160418063,0x198a82,
    0x718082,0x100710083,0x162408083,0x160410083,0x418082,0x60710083,0x40040588084,0x58060408084,0x60410083,0x162108083,
    0x58100108084,0x102108083,0x160190083,0x120190083,0x198082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 9 ⟨1,1,1,4,8⟩ := by
  apply by_blocks (finishOK ⟨1,1,1,4,8⟩) (parts 3 9) words7 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x60388de03,0x5a388d603,0x58370de03,0x50378d603,0x50358de03,0x52360d603,0x178cc1685c04,0x178cc1486004,0x140c81786004,0x565385a03,
    0x565385003,0x48388e003,0x178c61305804,0x4c350de03,0x1594e22,0x5c1215e03,0x541216203,0x521215603,0x481284c1385c05,0x485305003,
    0x461204a1304e05,0x5e5086003,0x5e5085003,0x168be1405604,0x158c41405a04,0x160be1405404,0x624f04a03,0x168be1305404,0x140c01205c04,0x584f84603,
    0x180c41204c04,0x128c41485c04,0x140c41204a04,0x5a1213e03,0x138be1285604,0x130c01184804,0x1794222,0x44380d603,0x140be1005e04,0x140be1005404,
    0x110ca1706004,0xf8c81605a04,0x158bc1104c04,0x3c0f84a1386205,0x120c21105604,0xf8c81284e04,0x180be1004404,0x100be1405c04,0x160bc0f84404,0x3e100421385e05,
    0x110c21285404,0x100be1184c04,0x3e5005a03,0x100be1085204,0x108c01104804,0x3c0f8401084405,0x624d85a03,0x168b81506204,0x168b81485604,0x160b41486004,
    0x564d05203,0x5e4c84c03,0x168b81205004,0x140b61206204,0x584d04603,0x188ba1184a04,0x120b81405e04,0x158ba1184c04,0x601213403,0x130b61205204,
    0x138b81204a04,0x5a4e03e03,0x168b41085604,0x140b60f85e04,0x140b41005604,0x170ba1104a04,0x32100481406205,0x160b21104804,0x120b81106004,0x120b41085804,
    0x32110481284c05,0x180ba0f84404,0x100b81485c04,0x158b21004404,0x108ba1205e04,0x110b21285604,0x120ba0f84204,0x108b41005e04,0x110b61085604,0x110b80f04a04,
    0x360f8401084405,0x1893622,0x3a370d603,0x34358e003,0x140b40d85604,0x168b40e04a04,0xd0ca1585c04,0x148b80e84a04,0x120b80e85c04,0x130b40d85404,
    0x340e8461284c05,0xe8be1706004,0xe0c01485a04,0x158b20e84404,0xe8c21205c04,0xe0c01385404,0x128b20d04404,0x110b60e06004,0xe8be1085404,0xd8be1104c04,
    0x3e4d83a03,0x178b20e03a04,0xe8b81505c04,0x320d03a1585805,0xe0b61385e04,0xe8b81185604,0x340d8381284e05,0xe0b61105a04,0xe8b20f85604,0xe0ba1004604,
    0xe8b80f03e04,0x340d8380e86005,0xe0b60e85204,0xe8b20e04804,0x320d0380e84005,0x320d0360e03a05,0x178b01706004,0x188ac1405a04,0x140ac1705e04,0x584a85c03,
    0x584a85203,0x178ae1385c04,0x168aa1305604,0x140aa1285e04,0x504b04803,0x178ae1184c04,0x120ae1486204,0x160b01184804,0x130ac1185e04,0x581212a03,
    0x4a1212c03,0x170b01005e04,0x168ae0f85204,0x140ac0f85a04,0x564a84403,0x180b01104804,0x280f84a1405e05,0x148ae1104a04,0x120ae1105c04,0x130aa1005404,
    0x484c04203,0x168ae0f84404,0x110ae1506004,0x158b00f04404,0x100aa1305c04,0xf8ac1385604,0x110ae1184a04,0x110ac1086004,0x110ae0f05604,0x300f03e1104a05,
    0x2e0f03e1004405,0x5e4b83203,0x168aa0e05804,0x140ac0d06004,0x564a03a03,0x168b00e04804,0x280d04a1605c05,0x158b00e84604,0x130aa0d85e04,0x138ac0e05604,
    0x128b00d04604,0x178ae0c84404,0x280d83e1606205,0x140ac0e83e04,0x280d0421285e05,0x280e0401205005,0x130ac0d03c04,0x110ae0d85c04,0x100aa0e05004,0xf8aa0e84a04,
    0x100a80e03e04,0x188ac0c83a04,0x280e03a1585e05,0x150b00e03a04,0xe0ac1385a04,0x280d0361305605,0x2a0e03a1284e05,0xe0a81005e04,0xe8aa1085604,0xe8ae0f84604,
    0x108ac0d03a04,0xe8aa0e06004,0x280d0360e05805,0x280d0380e84a05,0xd0ae0d83e04,0xd8b00d03804,0x168aa0b86204,0x188a80b05804,0x2e348de03,0x30350d603,
    0x178ae0c04604,0xc0c81506004,0x140ac0c04804,0x130aa0b05a04,0xb8c81385204,0xc0c61204a04,0x188ac0c03c04,0x280b8441585e05,0x150ae0c04404,0xb8c41185e04,
    0xc0bc1205604,0x138ac0b83e04,0x2a0c0401085e05,0xb0c21105004,0x2e0c03c1104805,0x280b83e1004405,0x170ac0c03a04,0xb8b41485a04,0x140ac0b83404,0xc0b61205c04,
    0xb8b41385404,0x2e0c03a1184805,0x280b0381106005,0xc0b60f85404,0xb0b21104c04,0x110ac0b83204,0xe8aa0b85c04,0x280b8340e85605,0xb8b40e84604,0x2c0c0320e83e05,
    0xe0a80b03a04,0x188a80b02e04,0xc0ac1505c04,0x148ac0b83004,0xb8aa1385e04,0xc0aa1285404,0xb0b01184c04,0xb8aa1105a04,0xb0b01085204,0x3e0b14803,
    0xc0ac0f03e04,0xb8a80d05e04,0xc0aa0d85604,0x340b14803,0xb0aa0d03e04,0x2c0b8300c83405,0xc0aa0b06004,0x2a0b02e0c05005,0x2a0b02e0c04e05,0x280b02e0c03e05,
    0xb0a80c03804,0x280a82c0b83005,0x178a41685c04,0x178a41485a04,0x158a61685c04,0x158a61486004,0x158a61405404,0x168a01306004,0x168a41205204,0x140a01285a04,
    0x564804e03,0x188a21184c04,0x120a41485e04,0x158a61184a04,0x201284c1385a05,0x128a01385004,0x484904e03,0x5e4903c03,0x168a01085804,0x140a01006004,
    0x564983c03,0x168a41104804,0x1e1104a1586205,0x160a00f04c04,0x1005c120a004,0x120a41105404,0x128a60f84604,0x178a40f04404,0xf8a21486204,0x140a20f84404,
    0x1e0f8401305e05,0x1e0f8441285805,0x130a00f04004,0x110a21085c04,0x100a01085004,0x3e4884e03,0x240f03e1004405,0x5e4903203,0x168a40d05404,0x140a20d05c04,
    0x564983203,0x178a40e84604,0x1e0d04a1606205,0x140a00e84a04,0x130a00d85a04,0x1e0e8481305605,0x130a20d04604,0x188a20c84404,0x200e8421605a05,0x150a40e84404,
    0x1e0e0441285e05,0x1e0d0401305605,0x138a20e03e04,0x260d83e1085e05,0x110a40d85404,0x100a00c84c04,0x108a00e84004,0x260d8381705e05,0x1e0e03a1585e05,0x160a00c83a04,
    0x240d0361385e05,0xe0a21385204,0xe8a41184804,0xe8a01086004,0x1e0d0381005805,0x200c83a1004c05,0x110a20c83804,0xd0a20e05c04,0xe0a60d85404,0xd0a40d84804,
    0xd8a40d04404,0x220c8340e03a05,0x5e4902803,0x168a00b85004,0x140a20a86204,0x564982803,0x188a20c04604,0x200b84e1605a05,0x158a60b84604,0x128a60a85c04,
    0x130a20a85204,0x138a00b84a04,0x170a20c04404,0x1e0b8441585e05,0x160a00c03c04,0x1e0c03e1285e05,0x1e0b0441305605,0xf8482882c04,0x200c0401085a05,0x100a40a85204,
    0x108a60b04804,0x110a40b03c04,0x180a00c03a04,0x1e0b8341605e05,0x148a20c03804,0x1e0b83a1206205,0x1e0b0341305805,0x120a40a83a04,0x1e0b8341006205,0x1e0b0381105805,
    0x1e0b03a0f84c05,0x220c0320f84405,0x1e0b0380e86205,0xe8a40a85404,0xd8a00c04c04,0xe0a20a04404,0xe8a00b83204,0x168a00b83004,0x1e0b0301586205,0x160a00a02e04,
    0xb8a01385a04,0xb0a41385204,0xb8a61184804,0xb0a61085c04,0xb0a00f85204,0xc0a00f04a04,0xf8a20a83004,0xc0a00d86004,0x200a02e0e85805,0x200b8300d84e05,
    0x200b8300e83c05,0xb0a60c83804,0xc0a20a85c04,0xb8a60a85404,0x200a02e0c04a05,0xb0a40a04404,0xb8a00a03a04,0x200a82c0b83005,0x5a4802403,0x180a00985804,
    0x20360e003,0x504802203,0x180a00984a04,0x12854080de04,0x140a00884c04,0x80ca1305a04,0x200884c1385005,0x12822120a004,0x168a00904004,0x220983e1405c05,
    0x148a20904404,0x80c01306004,0x1e080401305805,0x10022120a004,0x20098401086005,0x80c01085804,0x110a20904604,0x200883e1084405,0x168a00903a04,0xd856080de04,
    0x22090341405205,0x1e088341306205,0x80b61305804,0x128a00983204,0x1e088381106205,0x20098361085805,0x80ba1084a04,0x200903a0f04005,0x20090360e85a05,0x24098340d85405,
    0xe0a20984604,0xe8a00903c04,0x22098320d03805,0x180a00982e04,0x80ae1605a04,0x140a00883004,0x80b01286004,0x1282c080d204,0x130a00882804,0x1e088300f86205,
    0x80ae1005004,0x20088301084e05,0x100a00902804,0x80ae0e86004,0x1e0802e0e85805,0x20088300c84c05,0x20090280e84005,0xd0a20902a04,0x240982a0b05a05,0x2c280d003,
    0xb0a40984604,0xb8a00983c04,0xc0a00883204,0x20088280b83005,0x885c080de04,0x8854080e204,0x8852080d604,0x20088241385a05,0x80a21305004,0x138a00882404,
    0x80a41005a04,0x20088261085005,0x88be0804804,0x108a00882604,0x20090260d85a05,0x20088240d05205,0x88b40804804,0x1e080240e84005,0xd8a00902604,0x22090260a85c05,
    0x22090260a85205,0x80ac0884a04,0x80a20c04204,0x20088240a03a05,0x20088240a03005,0x20288de03,0x20288d603,0x80a20904e04,0x20088240983c05,0x20088240983205,
    0x20088240982805,0x1e080220902605]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 5, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 5) firstWords 15 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 9 5 := by
  apply joined 9 5 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact False.elim h
end Case5

namespace Case6

def states : List Lane := [⟨3,3,3,3,6⟩,⟨3,3,3,4,5⟩,⟨3,3,3,5,4⟩,⟨1,4,4,3,6⟩,⟨1,4,4,4,5⟩,⟨1,3,3,5,6⟩,⟨0,1,6,5,6⟩,⟨0,1,3,7,7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x589482,0x160381483,0x389482,0xa0389463,0x180688a63,0x688a82,0x1a0380a83,0x388a82,0x160101483,0xe0201483,
    0x40389463,0x70060508a44,0x40688a63,0x1a0100a83,0x100100a83,0x109482,0xa0109463,0xa2109443,0x142108a43,0x140108a63,
    0x108a82,0x111462,0x100710043,0x1c2388043,0x160410043,0x110a62,0x60710043,0x40040588044,0x70040388044,0x80410043,
    0x162108043,0x58100108044,0x122108043,0x160110043,0x120110043,0x60110043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 7 ⟨3,3,3,3,6⟩ := by
  apply by_blocks (finishOK ⟨3,3,3,3,6⟩) (parts 3 7) words0 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x589482,0x160381483,0x389482,0xa0389463,0x690a62,0x688a82,0x1a0380a83,0x388a82,0x160081483,0xe0201483,
    0x80389463,0x40690a43,0x40688a63,0x1a0080a83,0x100080a83,0x109482,0xa0109463,0xa2109443,0x142108a43,0x140108a63,
    0x108a82,0x211462,0x100590043,0x1c2388043,0x160410043,0x190a62,0x40590043,0x40040588044,0x58060388044,0x20410043,
    0x162108043,0x58120108044,0x122108043,0x160190043,0xe0190043,0x20190043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 7 ⟨3,3,3,4,5⟩ := by
  apply by_blocks (finishOK ⟨3,3,3,4,5⟩) (parts 3 7) words1 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x589482,0x160381483,0x389482,0xa0389463,0x690a62,0x688a82,0x1a0380a83,0x388a82,0x160081483,0xe0201483,
    0x80389463,0x40690a43,0x40688a63,0x1a0080a83,0x100080a83,0x89482,0xa0089463,0xa2089443,0x142088a43,0x140088a63,
    0x88a82,0x211462,0x100590043,0x162388043,0x160410043,0x190a62,0x40590043,0x40040588044,0x58060388044,0x20410043,
    0x1c2088043,0x70100088044,0x102088043,0x160190043,0xe0190043,0x20190043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 7 ⟨3,3,3,5,4⟩ := by
  apply by_blocks (finishOK ⟨3,3,3,5,4⟩) (parts 3 7) words2 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x18c1,0x3814a2,0x389482,0xe0289463,0x610a62,0x608a82,0x600aa2,0x380aa2,0x1014a2,0xa0101483,
    0x40289463,0x40510a43,0x40508a63,0x140100a83,0x100aa2,0x109482,0xa0109463,0xe2009443,0x701a0008a44,0x140108a63,
    0x108a82,0x111462,0x100710043,0x1c2388043,0x160410043,0x110a62,0x710062,0x100708063,0x1c0388063,0x410062,
    0x708082,0x1c0380083,0x388082,0x160100083,0x100100083,0x108082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 7 ⟨1,4,4,3,6⟩ := by
  apply by_blocks (finishOK ⟨1,4,4,3,6⟩) (parts 3 7) words3 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x5814a2,0x3814a2,0x389482,0xe0289463,0x1a0608a63,0x688a82,0x680aa2,0x380aa2,0x814a2,0xa0081483,
    0x20289463,0x20510a43,0x20508a63,0x140080a83,0x80aa2,0x109482,0xa0109463,0xe2009443,0x1a2008a43,0x140108a63,
    0x108a82,0x109463,0x401c0588044,0x162408043,0x160410043,0x108a63,0x710062,0x100588063,0x1c0388063,0x410062,
    0x588082,0x160380083,0x388082,0x1c0080083,0x100080083,0x108082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 7 ⟨1,4,4,4,5⟩ := by
  apply by_blocks (finishOK ⟨1,4,4,4,5⟩) (parts 3 7) words4 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x14c1,0x2814a2,0x289482,0x291462,0x510a62,0x508a82,0x500aa2,0xac1,0x1014a2,0xa0101483,
    0x40289463,0x40510a43,0x40508a63,0x140100a83,0x100aa2,0x209482,0x28040001464,0x122009443,0x1a2008a43,0x180188a63,
    0x188a82,0x211462,0x120710043,0x162408043,0x160410043,0x190a62,0x710062,0x100588063,0x160408063,0x410062,
    0x588082,0x160400083,0x408082,0x160100083,0x100100083,0x188082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 7 ⟨1,3,3,5,6⟩ := by
  apply by_blocks (finishOK ⟨1,3,3,5,6⟩) (parts 3 7) words5 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x5818a2,0x2818a2,0x289482,0x291462,0x710c62,0x708c82,0x1c0280c83,0xac1,0x2018a2,0xa0001483,
    0x40289463,0x80610a43,0x80608a63,0x1c0000c83,0x100aa2,0x209482,0xa0009463,0xa2009443,0x1c2008a43,0x1c0008a63,
    0x40000a83,0x211462,0xa0590043,0x162288043,0x160290043,0x40008a63,0x590062,0x120588063,0x160288063,0x490062,
    0x588082,0x160480083,0x488082,0x160100083,0x120100083,0x208082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 7 ⟨0,1,6,5,6⟩ := by
  apply by_blocks (finishOK ⟨0,1,6,5,6⟩) (parts 3 7) words6 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x14c1,0x2814a2,0x289482,0x291462,0x510a62,0x508a82,0x500aa2,0xac1,0x2014a2,0xa0001483,
    0x80289463,0x80510a43,0x60508a63,0x140000a83,0x180aa2,0x209482,0xa0009463,0xa2009443,0x142208a43,0x1a0008a63,
    0x188a82,0x211462,0xa0590043,0x701a0288044,0x1a0290043,0x190a62,0x590062,0x100588063,0x160288063,0x490062,
    0x588082,0x160400083,0x488082,0x160180083,0x120180083,0x188082]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 7 ⟨0,1,3,7,7⟩ := by
  apply by_blocks (finishOK ⟨0,1,3,7,7⟩) (parts 3 7) words7 2 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x1715e42,0x170de3506204,0x5e558dc03,0x1516242,0x54588d803,0x15a6202,0x1495642,0x170de3285a04,0x170de3205004,0x150de3305c04,
    0x1514c1786204,0x1514c1605e04,0x52558ca03,0x189481285a04,0x189481285204,0x120d03705e04,0x120d03506204,0x52528d603,0x120da3305c04,0x120dc3385804,
    0x120d23306004,0x1215042,0x120cc3685e04,0x120cc3485e04,0x1604a1215604,0x4a3216203,0x483184c1385605,0x48530ce03,0x5c578c003,0x179421505c04,
    0x5a558be03,0x150de3085804,0x148d62f85a04,0x58159be03,0x181441205e04,0x1893c1205404,0x522f84a1705e05,0x159441185a04,0x567104e03,0x120da3086204,
    0x120e22f05004,0x120d02f85a04,0x52528be03,0x483084e1705e05,0x482f04c1486205,0x483084e1485605,0x128c82f85e04,0x121421385004,0x482f04a1304e05,0x5c500de03,
    0x5a4f8d603,0xf8da3485604,0x56510dc03,0x1593c1105204,0x5a4f8ca03,0xf8da3205004,0xf8d23285a04,0x1513e1104c04,0x3e3204e1686005,0x128be3586204,
    0xf8d83204e04,0x3e3184a1385e05,0x48308441185805,0x128be3204c04,0xf95a42,0xf8de2f05004,0xf8d23006004,0xf8d83105404,0x3e300461686205,0x3e2f04e1585e05,
    0x3e300461485805,0x3e310461285a05,0x3e528d803,0xf8ca3104e04,0xf8c03705e04,0xf8c03406204,0xf8c03485604,0xf8c43286004,0xf8c03185004,0x3e2f0401284e05,
    0x3e500da03,0xf8c02f05004,0xf93c1004e04,0xf8c03084404,0x60578b403,0x179321585c04,0x62550b603,0x150de2e05004,0x5e159b803,0x148d62d85804,
    0x626d84803,0x169381205604,0x158de2e04e04,0x151341306204,0x151341305804,0x189361184804,0x120dc2e85004,0x120d02d06004,0x149381204a04,0x482e04e1685c05,
    0x482c84c1485e05,0x120d82e04e04,0x120cc2d05a04,0x120cc2e85404,0x121321304e04,0x5e6e04203,0x179380f85004,0x158e22d84404,0x151381106204,0x151381105804,
    0x169380f84804,0x5a2e03e1205205,0x522d03e1286005,0x1513a0f84c04,0x120e22e84204,0x482c8441605c05,0x482c8441405605,0x482d0421386005,0x1213a1085804,0x120cc2d84404,
    0x5c500b403,0xf8da2d85804,0xf8d82d05a04,0xf8d22d85804,0x3e2d84e1705e05,0x3e2d84e1506205,0xf8d62e84e04,0x128be2e05e04,0x3e2d8481385005,0x4a2d03c0f84e05,
    0xf8de2e84204,0xf93a1605a04,0xf8d82d84404,0xf9361385a04,0x3e2d8441185805,0xf93a1284e04,0xf93a0f05a04,0xf8c02c85204,0xf8c02e04e04,0x402d03c0f84205,
    0x604d0de03,0x624d8d403,0xd0e03485604,0x151380e86204,0x151380e85804,0xd0dc3285a04,0xd0e03205004,0xd0d43306004,0xd0564e04a04,0xd0ca3705e04,
    0xd0ca3406204,0xd0ca3485604,0x482c8341305a05,0xd0ca3185004,0x4a2c8341204e05,0x604d0c003,0xd8e22f85204,0xd0d82f86004,0xd0d43085804,0x342f04a1706205,
    0x342f04a1605c05,0xd0d83084804,0xd0ca2f85a04,0xd0ca2f05004,0x482c8361104c05,0xf8e22d83a04,0x342f03e1606005,0x542d03a0f84205,0x3e2c83a1205a05,0xd8be3385804,
    0xd0ca3084404,0x3e4e8e003,0x342f0401085605,0xe8be3084804,0xf9360e84004,0xd16042,0xd0dc2d85804,0xd0d62c85a04,0xd0d82e05404,0x342c84a1705e05,
    0x342c8481606005,0x342c84a1485605,0x34528e003,0xd0ca2c85204,0xd0cc2d84804,0xe0de2d84404,0x342c8401585c05,0xd0d62e84204,0x342c83e1285a05,0xd1421285804,
    0xe8c82e04204,0x342c83e1006005,0xd8be2e85004,0xd13c1084a04,0xd0c02e04204,0x342d8381685c05,0x342c8361586205,0xd0d82d83804,0xd1321286004,0xe0ba3205404,
    0x342c8361204c05,0xd1361086004,0xd0b63085804,0x362d0380f84e05,0x3e2c8340d83a05,0x342c8360e05e05,0xd0b62e05004,0xc8340d8380e84806,0x342c8360e04005,0xd0b82d83a04,
    0x1892c1705e04,0x626b05403,0x158da2a86204,0x159281685e04,0x151301586204,0x148d62a85804,0x1792e1185c04,0x1892c1185404,0x160e22a84804,0x1592a1385a04,
    0x1492e1205604,0x120dc2c05a04,0x120e02c05204,0x120d82a05c04,0x50520ac03,0x120e22b84e04,0x121301606004,0x120d62b84c04,0xb84a1215e04,0x121281305004,
    0x120cc2b04e04,0x1712c1105e04,0x1892c0f05404,0x522b03e1806205,0x151300f86204,0x151300f85804,0x1692e0f84804,0x5c2b0441205005,0x522b0421206205,0x1612a0f04804,
    0x128e22a84404,0x482a0421605e05,0x482a03e1405805,0x482a03e1305a05,0xb8401215604,0x4a2a03e1204e05,0xf8de2a06004,0xf8da2a85804,0xf8d42c05a04,0x110d62b85404,
    0xf8de2b84e04,0x3e2a0481605a05,0xf8d82b04e04,0x3e2a84a1385a05,0x3e2b0461385805,0x121301004204,0x3e2a0401705e05,0x3e2a0401506205,0x1002e0f8d624,0x3e2a8401386005,
    0x3e2a0401205005,0x110c82b84204,0xf9281005a04,0xf8c02a85804,0xf92e1004a04,0xb03c0f8401084406,0x626b03603,0x1892a0d85404,0x158e22a83a04,0x151300e05e04,
    0x34159ae03,0x1892c0d84604,0x5c2a83a1205805,0x502b0341205c05,0x1492c0e04a04,0x482a0381686205,0x482a0381405e05,0x482a0381485805,0x482a0341306005,0x121300c85004,
    0x120cc2a83a04,0x1692c0e03e04,0x5c2a8341005805,0x522b0380f85a05,0x151300e04004,0x622a0360f84805,0xa0340f8481606006,0x542a83a0f84c05,0x482a0381106005,0x482a0341085805,
    0x482a03a1084a05,0x3e2a0361786205,0x3e2a0361605e05,0xf8d82a83a04,0x3e2a0341285a05,0x3e2a8361385805,0x110ca2a83804,0x3e2a0341006005,0x3e2a0361105605,0x3e2a0361104a05,
    0xf8c42b83604,0x624d8aa03,0xd0e02a85804,0xd0d62a06004,0x151300d03804,0x342b8461786005,0x342a04a1585c05,0xd0d62b84e04,0xd0ca2a05c04,0xd0cc2b05404,
    0x482a8320e84c05,0xd0de2b84204,0x342b0421486005,0xd0d82b04204,0x342a03e1286005,0x342b0421185805,0x120b82b84004,0x342a8401086005,0x3e2a0340d85805,0x362a83e1104c05,
    0xf9280d83a04,0xd0e22b83604,0xd12e1606004,0xe8d62a83804,0x342a8361306005,0xd12e1285004,0xd0cc2b03604,0xd12e0f06004,0x342a8361085805,0xe12c1004804,
    0xd12e1004204,0x342b0320e05a05,0xd0b62b85004,0xd12e0d84c04,0x342b8320d84005,0xd12e0c83604,0x178e22a82e04,0x624b0d003,0xa8d83705e04,0xa8d83506204,
    0xa8d83485604,0xa8de3306004,0xb0dc3385804,0xa8d83285a04,0x504b0c803,0x622a02a1204a05,0xc0c83585c04,0x542a8301204c05,0xa8ca3386204,0xa8ca3385804,
    0x484b8cc03,0x1892a0b03c04,0xa8de3085804,0xa8d82f85a04,0x1492c0b83e04,0x2a3004c1705e05,0x2a3004c1506205,0x2a3004c1485605,0xc0c82f86004,0xa8ca3105004,
    0x484c0c203,0xb0e23084404,0x3e2a02c1405e05,0x2a2f8401405805,0xa8c03305c04,0xb0be3385804,0x3e2a02c1284e05,0xa8c03086204,0xa8c03085804,0xb8be3004804,
    0x3e2a8300f04005,0x1792a0b83204,0xa8e22d85804,0xa8d82d06004,0x584a8b603,0xb0e22e04e04,0x2a2d84c1605e05,0xb8d62d04804,0xb8c82e05e04,0xa8ca2e85004,
    0x4a2a8300d04605,0x2a2e0401686205,0x2a2e0401405e05,0x2a2e0401485805,0x2a2d0401306005,0x2a2d8441305605,0x2a2d8441284c05,0x2a2e0401106005,0xa8c02e05004,0xc0be2d84804,
    0xb0c42e04204,0xb8b43685e04,0xb8b43485e04,0xd0d82a82e04,0xb0b43306004,0x2a2d0361305805,0xb8b43204e04,0x2a2e03a1005c05,0xb8b43105404,0xb0b83104e04,
    0x2c2c8341084405,0x344b8da03,0xb8b42e85404,0x2c2c8340e04e05,0xb8b42d84404,0xe0ba2a82c04,0xb0e22a05c04,0xa8de2b85004,0xa8d62c05a04,0xa95842,
    0x2a2b04c1686205,0x2a2b04c1405e05,0xc0d62a84804,0xa8ca2c05a04,0xa8ca2c05204,0x2a2b04a1304e05,0xb8de2a84404,0x1883e0b15604,0x2a2b8441505805,0x2a2b0441306005,
    0xa9401305804,0xb0cc2a84404,0xb0be2c05a04,0x3e2b15803,0xb8c42a84804,0x2c2a03e1084405,0x2a2b83a1705e05,0x2a2b8341605a05,0x2a2b83a1485605,0xe0620b14804,
    0x2a2b0381385805,0x2e520b403,0xe03e0b15e04,0x2a2b8341005005,0x2c2a0380f84e05,0x3e2a02c0c03605,0x2a2b8340e86005,0xb0b42b85004,0xb8b42b04e04,0x2a2c0360e04005,
    0xb8b42a83a04,0x2a2b0301806205,0x2a2b0301605c05,0xc0d62a82c04,0x2a2b02e1386205,0xa9301285804,0xc0c82a82e04,0xb0b02f85c04,0x2a2b02e1105005,0x2c2a02e0f84e05,
    0xb8c42a82c04,0x2a2b0300e05a05,0xa92e0e85804,0x2a2b0300d84c05,0xb82c4d03e04,0x2a2b8300d03605,0x2a2b02e0c05a05,0x2a2b02e0c05205,0x302a82c0b84805,0xa92e0c04004,
    0xb0b02a83804,0x2c2a02a0b83005,0x5e6905c03,0x626885403,0x158de2786204,0x160e22805404,0x150d62985c04,0x566985203,0x189201285a04,0x179241185404,
    0x50280481786005,0x90565205e04,0x159261185404,0x5a520a403,0x120e22785804,0x120d22905a04,0x50520a203,0x128e22804e04,0x482784c1605e05,0x482904e1485405,
    0x48290461385e05,0x128c82805804,0x121241284c04,0x171221105e04,0x179240f05404,0x522883e1706205,0x151241105e04,0x159260f05404,0x179201084c04,0x5a2803e1305405,
    0x50280401205c05,0x159201004e04,0x5e2783e1204c05,0x48298421505c05,0x542883e1304e05,0x48290441185a05,0x48278441305605,0x121261084c04,0x171221004404,0xf8de2785804,
    0xf8d42986004,0xf8d22885004,0xf8e22884e04,0x3e2884e1485c05,0x88562f8cc04,0x110c82906004,0xf8ca2985204,0x482903c1004e05,0x100e22804204,0x3e278401605e05,
    0x3e2983c1505605,0xf9261285a04,0x3e288441185005,0x110ca2804204,0xf8c02786204,0xf8c02785804,0xf9221004e04,0xf8c42884204,0x171220e85e04,0x169200e05604,
    0x160e22803604,0x151240e85e04,0x149220e05604,0x169200e04a04,0x5a280381205005,0x50280361206205,0x149220e04a04,0x62278341204a05,0x48298321585c05,0x54290341204e05,
    0x121240e85a04,0xe0484885804,0x129340804804,0x169200e03e04,0x5a280341085605,0x50280360f85e05,0x149220e03e04,0x5c288340f84e05,0x7838110481585e06,0x58278340f84805,
    0x48298320f86005,0x48278381105805,0x121260c84204,0x40280321706205,0x3e2783a1585e05,0x52288340f84205,0x3e2783a1285e05,0x3e2783a1205805,0x3e298361184a05,0xf9220e85a04,
    0xf9260d85804,0x3e2783a1004a05,0xf91e0e84004,0x171220d03a04,0xd0dc2885004,0xd0d42905a04,0xd0d62785804,0x5e278340e04a05,0x342784a1586205,0x52290340d84805,
    0xd0ca2786204,0xd0ca2785804,0x120b82884c04,0xd0e22884204,0x34288421485c05,0x56278340e83e05,0x34288421186205,0x342783e1285805,0x362803e1304e05,0xd8be2986004,
    0xe0c42885404,0xe0c02804e04,0x40278340e03e05,0x34288321706205,0x34288321605c05,0x88562e0b404,0xd1241285a04,0x34288381185005,0x48298320d83805,0xd1241006004,
    0x34278381005605,0xd1221084c04,0x34288321004205,0xd0b62905a04,0xd0b62905204,0xd0b82884e04,0xd1220c84204,0xe0ba2803604,0x626882a03,0x169200b85604,
    0x502802c1705e05,0x159260a86204,0x586802a03,0x171260b04804,0x5a2802a1305605,0x502802a1285e05,0x141200b04804,0x5c2982a1204a05,0x48278301586205,0x48278301585805,
    0x121260b86004,0x121240b85804,0x1211e0c04c04,0x169200b83e04,0x5a2802e0f85205,0x502802c0f85a05,0x149220b83e04,0x602982a0f84805,0x78300f8481585e06,0x522882a0f84c05,
    0x482782e1106205,0x48278300f85805,0x90401212c04,0x3e288281686205,0x3e288281486205,0x562982a0f03e05,0x3e2982c1186005,0x3e2882a1385005,0x100cc2802a04,0x3e288281105c05,
    0xf9220b85804,0xf9220a04e04,0xf92c0884004,0x5a2802e0d05c05,0x5a2802a0e05805,0x502802c0d06005,0x90564b03404,0x5a2902a0d04805,0x80280d04a1605c06,0x56278300d04805,
    0x48278300e05e05,0x48290280e85405,0x4a278300d04805,0x5e2782e0d03e05,0x782c0d03e1606206,0x502882a0d03e05,0x782c0d03e1305e06,0x782e0d0441205606,0x48278300e04005,0x3e2782c0e86205,
    0x3e288280d05005,0x402802a0c84c05,0x402782e0d03e05,0x622882a0c83405,0x342782e1585e05,0x542902a0d03a05,0x342902c1185a05,0x342782c1305605,0xd0cc2882a04,0x342902c0f05a05,
    0x342882a1085005,0x342782e1004a05,0x342782e0f84005,0xd1220b86004,0x342782c0e05805,0xd11e0b84a04,0x36280300d04205,0xe1220b03404,0x5c4b0a603,0xa8e22885004,
    0xa8d62986004,0x504b0a003,0xb8de2804e04,0x2a2884c1486205,0x2a2884c1485805,0xa8ca2985c04,0xb8c82985204,0xb0cc2804e04,0x62288280a83e05,0x2a290401485e05,
    0x542982a0b83e05,0x2a288441305c05,0x2c280421385005,0x2a2883e1304e05,0xa8c02905a04,0xa8c02905204,0x2c2783e1104c05,0x3e2782c0c04005,0x5c2882a0c03405,0x2a2903a1505e05,
    0xc0d62803604,0x2a288381386205,0x2a288341305005,0x482782e0c03405,0x2a290341005a05,0x2a288381105005,0x2c2783a0f84c05,0xb8c42803604,0xb0b42905a04,0xb0b82985204,
    0x2a298360e04a05,0x2a290360e84005,0x2a290340d83a05,0x2a288301706205,0x2a288301605c05,0x2a2982e1505605,0xb9201205e04,0x2a288301305405,0xc0ca2802a04,0x2a2902c1105a05,
    0x2a288300f85005,0x2a2902c1004e05,0xc0be2882a04,0x2a2982c0e06005,0xe0200b15804,0x90340b14804,0xa9240e84004,0xb8ba2802a04,0xb82c4806204,0x2a2882e0c05205,
    0xa9220c04c04,0xb0b02804204,0xb9200b03404,0x302802a0b02e05,0x5e280241686205,0x179200905004,0x20340581686005,0x50280221506205,0x159200985004,0x80da3306004,
    0x80e03385804,0x80d03285a04,0x141200884804,0x5e278201284c05,0x203284e1406005,0x56278261204a05,0x4a480de03,0x121240985004,0x4c280221204e05,0x5e280240f05a05,
    0x80da3085804,0x80d03006004,0x80d82f05004,0x62278201004a05,0x202f04c1605a05,0x56278260f84805,0x80cc3005a04,0x80ca3005604,0x48490c003,0x62278220f84005,
    0x20300421405a05,0x58278200f84005,0x80c03306004,0x202f0401305005,0x3e278261204a05,0x3e488de03,0xf9220985004,0x40278200f84c05,0xf9220904004,0x179200903604,
    0x80e02e85004,0x80d82c85a04,0x80d02d85804,0x5e278240d04805,0x202d84c1405a05,0x58278200d04a05,0x202d84c1386005,0x80ca2e85004,0x121240983604,0x202e8421686005,
    0x78200e0401605e06,0x80d82e84204,0x202c8401305a05,0x202d8421385805,0x48278240e84005,0x3e278220e86205,0x88be2d05604,0x40278240d04805,0xf9220983604,0x5a280240d03605,
    0x202c83a1606005,0x56280260c83605,0x34288241185a05,0x202c83a1285005,0x80cc2d83a04,0x34288240f05a05,0x202d83a1085005,0x34278220f84c05,0x202c83a1004205,0x34278220e06205,
    0xd1220905004,0x202c8360e84c05,0xe1200884004,0xd1220903604,0x80e02c05a04,0x80da2b85004,0x80d82a06004,0x141200882c04,0x202b84e1686005,0x78200b04c1605e06,
    0x80d82b84e04,0x80ca2c05a04,0x80ca2b05804,0x80ca2b84c04,0x5c288260a83e05,0x202c03c1606005,0x56278200c04005,0x202a0401306005,0x202b83c1385805,0x48278260b83e05,
    0x3e278220c05e05,0x80c02b85004,0x3e278260b04a05,0x202c03c1004205,0x5e278240b03405,0x202c0361406005,0x52288240a83405,0x202c0321285a05,0x202a0361305805,0x4a278200c03405,
    0x202c0321006005,0x202b83a0f05005,0x202a03a1084a05,0x3e278220c03405,0x202b8320e85a05,0x202c0320d85805,0x36290260a84805,0x80ba2b84204,0x34288240a03605,0x5e288240a02a05,
    0x202a02e1605a05,0x54290260a82c05,0x80b03286004,0x80ae3285804,0x202a02e1284e05,0x202b8300f05a05,0x202a02e1005005,0x2a288241004e05,0x2a288260f84205,0x202a02e0e86005,
    0x2a288240e85205,0x80ae2e84e04,0x2c278240d04405,0x34288240a02a05,0x2a288260b85c05,0x2a290260b05405,0x2c278200c04c05,0x2e480c003,0x80b02b83604,0x30280220a82e05,
    0x5a480a403,0x62278200885805,0x52280220905a05,0x50480a203,0x78200884c1786206,0x202884c1605a05,0x56278200984a05,0x80ca2986004,0x80ca2905804,0x1211e0902604,
    0x5e278200904005,0x22358200f86205,0x56278220983e05,0x8022090441185a06,0x20278401305805,0x4a278200983e05,0x80c02905a04,0x88be2805804,0x202903c1004e05,0xf91e0882604,
    0x5e278220903405,0x202903a1605a05,0x54280240983605,0x20290361385a05,0x7820088341305806,0x90c82883404,0x202903a0f05a05,0x202903a1005005,0x202e0400884a05,0x40278200903405,
    0x80ba2906004,0x36280240985405,0x7822090340e84806,0x34278220904005,0xd11e0882404,0x8022090281685e06,0x202982e1606005,0x54288240982a05,0x202b8221285e05,0x20278301285805,
    0x48278240982c05,0x20290281005a05,0x202b8221005605,0x202902e1004a05,0x202982e1004205,0x7820088300e05e06,0x202782e0e85805,0x202982e0d84c05,0x222b8340803e05,0x20290280d83a05,
    0x80ae2985a04,0x2a288240985405,0x80ae2884c04,0x80b02884204,0x2a288240983605,0xa9220902604,0x8022090261705e06,0x8022090261506206,0x8022090261485606,0x20290261285a05,
    0x80a23305604,0x48278220902605,0x20290261006005,0x8022090260f05406,0x20288261084c05,0x7820088241004406,0x20288240e85a05,0x80a22e05804,0x22290340804805,0x20278240e84005,
    0x7820088240d03a06,0x80a22b86204,0x20288240b85805,0x20278220c04c05,0x202902c0884005,0x24280220b03405,0x2c278200902605,0x80a22905e04,0x20288240985005,0x7820088240984806,
    0x80a42884004,0x20288240983605,0x7820088240982c06,0x20278220902605]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 6, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 6) firstWords 29 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 7 6 := by
  apply joined 7 6 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact False.elim h
end Case6

namespace Case7

def states : List Lane := [⟨3,3,3,6,6⟩,⟨3,3,5,4,6⟩,⟨2,6,4,3,6⟩,⟨2,6,3,4,6⟩,⟨3,4,5,3,6⟩,⟨1,4,5,4,7⟩,⟨0,0,7,7,7⟩,⟨0,1,6,7,7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words0 : List ℕ := [
    0x1461,0x281442,0x508a22,0x500a42,0xa61,0x201442,0xa0001423,0x140000a23,0x180a42,0x588022,
    0x160280023,0x408022,0x580042,0x400042,0x180042]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish0 : ready 4 ⟨3,3,3,6,6⟩ := by
  apply by_blocks (finishOK ⟨3,3,3,6,6⟩) (parts 3 4) words0 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words1 : List ℕ := [
    0x1861,0x281442,0x608a22,0x600a42,0xa61,0x101442,0xa0001423,0x1c0000a23,0x100a42,0x588022,
    0x160280023,0x408022,0x580042,0x380042,0x100042]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish1 : ready 4 ⟨3,3,5,4,6⟩ := by
  apply by_blocks (finishOK ⟨3,3,5,4,6⟩) (parts 3 4) words1 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words2 : List ℕ := [
    0x1461,0x381442,0x508a22,0x500a42,0x1061,0x1442,0xe0001423,0x140000a23,0xa42,0x608022,
    0x140380023,0x388022,0x680042,0x380042,0x61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish2 : ready 4 ⟨2,6,4,3,6⟩ := by
  apply by_blocks (finishOK ⟨2,6,4,3,6⟩) (parts 3 4) words2 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words3 : List ℕ := [
    0x1461,0x381442,0x508a22,0x500a42,0x1061,0x1442,0xe0001423,0x140000a23,0xa42,0x508022,
    0x140380023,0x408022,0x680042,0x380042,0x61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish3 : ready 4 ⟨2,6,3,4,6⟩ := by
  apply by_blocks (finishOK ⟨2,6,3,4,6⟩) (parts 3 4) words3 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words4 : List ℕ := [
    0x1861,0x281442,0x608a22,0x600a42,0xa61,0x101442,0xe0001423,0x180000a23,0x100a42,0x708022,
    0x1c0380023,0x388022,0x580042,0x380042,0x100042]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish4 : ready 4 ⟨3,4,5,3,6⟩ := by
  apply by_blocks (finishOK ⟨3,4,5,3,6⟩) (parts 3 4) words4 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words5 : List ℕ := [
    0x1461,0x281442,0x508a22,0x500a42,0xa61,0x1442,0xa0001423,0x140000a23,0xa42,0x608022,
    0x180280023,0x288022,0x700042,0x400042,0x61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish5 : ready 4 ⟨1,4,5,4,7⟩ := by
  apply by_blocks (finishOK ⟨1,4,5,4,7⟩) (parts 3 4) words5 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words6 : List ℕ := [
    0x1461,0x281442,0x508a22,0x500a42,0xa61,0x1442,0xa0001423,0x160000a23,0xa42,0x588022,
    0x160280023,0x288022,0x580042,0x280042,0x61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish6 : ready 4 ⟨0,0,7,7,7⟩ := by
  apply by_blocks (finishOK ⟨0,0,7,7,7⟩) (parts 3 4) words6 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def words7 : List ℕ := [
    0x1461,0x281442,0x508a22,0x500a42,0xa61,0x1442,0xa0001423,0x140000a23,0xa42,0x588022,
    0x160280023,0x288022,0x580042,0x280042,0x61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem finish7 : ready 4 ⟨0,1,6,7,7⟩ := by
  apply by_blocks (finishOK ⟨0,1,6,7,7⟩) (parts 3 4) words7 1 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def firstWords : List ℕ := [
    0x16862578dc04,0x189d41685e04,0x62750e003,0x189543586004,0x189543405604,0x159523806204,0x159523605c04,0x56748d003,0x62768c803,0x1795c3285404,
    0x179563186004,0x545894c03,0x1515e3305604,0x151583206204,0x525594c03,0x179623184c04,0x120e0388d004,0x160c8388dc04,0x159623184e04,0x159c61386204,
    0x50520d623,0x5a320ca1706205,0x12862520d004,0x48540581686005,0x1514c3206204,0x1494a3205604,0x1215a3306004,0x121603385804,0x121503285a04,0x485414c03,
    0x120ce388ca04,0x1214c3405e04,0x1214c3485804,0x4a320c61386205,0x1214e3305804,0x48530ce23,0x62778bc03,0x179602f85404,0x5e740be03,0x179543085604,
    0x151623005604,0x151582f85e04,0x151563105804,0x189c01185e04,0x5e508481506005,0x169562f84804,0x1595c3104e04,0x545104a1586205,0x159c41185004,0x5e4f8461286005,
    0x5a320be1606005,0x58320bc1705e05,0x1514c2f85e04,0x141482f85804,0x5e508461204a05,0x1215a3085804,0x121503006004,0x121582f05004,0x48330bc1705e05,0x484f04c1605a05,
    0x120ce360be04,0x1214c3106004,0x1214c2f05004,0x484f04a1304e05,0x179c21105c04,0x5e4f03e1586005,0x171563004404,0x564f0441706205,0x56710dc03,0x159443405204,
    0x171403205e04,0x171443285604,0x40370c81485605,0x159443385c04,0x1613e3185404,0x1693e3204a04,0x100c8370d004,0xf8ce358e004,0xf8ca348d004,0xf8ce378ca04,
    0x48500421405a05,0xf8ce360c804,0x48500421386005,0x121423385804,0x48338be1004c05,0x171402f86204,0xf95a3606004,0x111563706004,0x111563506004,0x564f03e1105005,
    0x3e5694c03,0xf95a3285004,0x3e340c01206005,0x1413e3004804,0x3e5284e1686005,0x40320c21485c05,0x111563184a04,0xf94e3286004,0x3e328c41185005,0x3e338c01204c05,
    0x604f8c423,0x111602f85604,0xf9582f05a04,0x445593c03,0xf9603004e04,0x3e300c61585a05,0xf9582f04e04,0x3e300c61305c05,0xf94e3005804,0x1114a2f84604,
    0xf95a3004204,0xf9403406204,0xf8c4360bc04,0x1013e3185c04,0xf9403305204,0x3e500ce23,0xf9402f05a04,0x3e310bc1005805,0x3e310bc1004c05,0xf9403084404,
    0x5e5893203,0x1795c2d85604,0x62750ba03,0x179562c85404,0x1515e2e05804,0x151562e86204,0x151582d05604,0x1815e2d04804,0x189b61185604,0x179522e04c04,
    0x62350b61205805,0x159b41386204,0x149562e04a04,0x189b61204e04,0x169482e05604,0x120d0388ba04,0x1594e2d06204,0x1514c2d05604,0x1794c2d04604,0x121602e85004,
    0x121582c85a04,0x121502d85804,0x4c378482d06005,0x484d84c1405a05,0x120cc348ba04,0x1214c2c85a04,0x484c84a1385805,0x1214c2c84e04,0x1715e2e04004,0x189b61105404,
    0x171562e84404,0x544e0401786205,0x564c8441506205,0x159b21105204,0x189ba0f04804,0x5e4c83e1285405,0x50378b81104805,0x544e0441285e05,0x544d0401305605,0x1714a2d04404,
    0x60320b41005005,0x4a350b41105c05,0x1494a2e03e04,0x484e8421686005,0x128b40f0481486206,0x484c8401405805,0x484c8401305a05,0x484d8421385805,0x48330ba1104605,0x189b40f04004,
    0x1693e2e05604,0xf8d0378ba04,0x159442c85c04,0xf8d2360ba04,0x189402d04604,0x3e368b61205805,0x3e350ba1285a05,0x159442e84604,0x40320b21706205,0xf8b61284e1505e06,
    0xf8ce358ba04,0x4a2f8b41386205,0x121422e85004,0x42320b41284e05,0xf9602e85a04,0x3e378b60f05805,0x111562d85c04,0x445593203,0xf95a2d84c04,0x3e4d84e1606005,
    0x111542e04a04,0x3e338b81005e05,0x3e4d84a1385005,0xf94e2e84a04,0xf95a2d84004,0x3e300b21505e05,0xf9502d84004,0x3e300b21205a05,0x3e4e83c1285005,0x3e4c8401284e05,
    0x3e300b40f06005,0xf9402c85004,0xf9402e04e04,0xf8c0310b204,0x5e6e0dc03,0x179383506204,0x189542d83804,0x564c8341686205,0x161343485c04,0x161343485404,
    0x179383186004,0x179383385204,0x34380cc1505605,0x161343186204,0x159b20d04e04,0x181482d03a04,0xd0ca370d004,0xd0cc350e004,0xd0ca350d004,0xe0ce378c804,
    0x484c83a1606005,0x34328c61505805,0xe0c8338e004,0x484c83a1285005,0x4a320b20d04e05,0x179382f05c04,0x181342f85804,0xe8d4388be04,0x564c8341106005,0x151383105804,
    0x181343004804,0x34380be1285005,0x34358bc1285a05,0x544e03a0f84c05,0x34328bc1705e05,0x34328bc1506205,0xe8c8340be04,0x34328c01185c05,0x484d83a1085005,0x128ce2d0be04,
    0x171402d03804,0xd8be378d004,0xe8d62f8dc04,0x544e03a0f84005,0xe0c4368c804,0x34308ca1505e05,0xe8be340c804,0x34328bc0f85a05,0x362f8c81385805,0x484c83a1004205,
    0x3e4e8da23,0xf93a3405a04,0xf9502d83a04,0xf93a3386004,0x362f8c41285205,0xf9363304e04,0x362f8c01105c05,0x3a2f8c21105405,0xf9363004e04,0xf93a2f04204,
    0x181342e05e04,0x179382c85404,0xe0d2378ba04,0x151382e86204,0x140b4358ba04,0x345814c03,0x34380b61205805,0x34528501605a05,0xd1503285804,0xd15a3284c04,
    0x34328b21505e05,0x130b4350ba04,0xd14a3305c04,0xd14a3385004,0xe0c8338ba04,0x189362d04404,0xd1603085804,0xd1583085a04,0x345613c03,0xd1603084a04,
    0x345004c1406005,0xd1582f04c04,0xd14a2f06004,0x36320b81105005,0x38320b21004e05,0x3a4f8dc23,0x362f8b41605a05,0x34358b21004205,0xd1423285a04,0x34308b61205805,
    0xd14c2f04004,0xd93e3106204,0x111382d85404,0xf93a2d84e04,0x3a4f93c03,0xd0b8368e004,0xd1602e85804,0x342d8d61605c05,0x345613203,0xd1602d84a04,
    0x344d84c1605a05,0x342d8cc1505605,0xd14c2d85a04,0xd14a2e05004,0x344d84a1304e05,0xd9622d03e04,0x342d8be1606005,0xd1582c84004,0x342e0bc1285a05,0x342d8be1285005,
    0xd14a2c84204,0xe0b4300dc04,0xd1422d85804,0xd1422d84a04,0xd1422e84004,0xe0b4368ba04,0x342d8b81585a05,0xe8b4358b204,0x342d8b81305c05,0x342d8b81285205,
    0xd14a2c83604,0x342d8b81005c05,0x342e0b60f05805,0xd1363084a04,0x364d0380f84405,0xd9342e06204,0xd0b62e0d004,0x382d0b60e84e05,0xe0b42e8bc04,0x342e0b20d83a05,
    0x5c5792e03,0x179602a85604,0x179542b85c04,0x545892e03,0x151622b05804,0x151562c05e04,0x525592e03,0x1715e2b04c04,0x189ac1385404,0x5e4b8461505605,
    0x544b04c1786205,0x564a0481406205,0x149562b04a04,0x5e4b8461206005,0x1794c2a85204,0x120d0378b004,0x544c0481286205,0x120d2360b004,0x121602c05a04,0x1215a2b85004,
    0x121582a06004,0x485412e03,0x120ce388ae04,0x4a320a81486205,0x484a04a1405805,0x1214c2a06004,0x1214c2a05004,0x118482b04a1304e06,0x1715e2b04004,0x5e4b0421505c05,
    0x189522b04004,0x5a358ac0f85205,0x159a81105c04,0x159522c04404,0x189a81004804,0x5e4a8421285405,0x50378b00f84805,0x544c03e1285e05,0x159a80f84e04,0x169482b83e04,
    0x48380b00f85005,0x4a350aa1106205,0x1494a2b03e04,0x48388a81084a05,0x484c03c1606005,0x121502c04204,0x484a0401306005,0x484b83c1385805,0x4a320a80f84e05,0x189ac0f04404,
    0x1693e2b05604,0x3e368ac1505805,0x159442a06204,0x544c03e1005605,0x5c4b8401104805,0x3e368ac1285205,0x40358aa1186205,0x159442c04604,0xf8ce378ae04,0x3e328a81486205,
    0x120c4340ae04,0x121422c05a04,0x484a0401085805,0x121422c04e04,0x3e5692e03,0x3e378ae0f05005,0xf9582a05a04,0x1613e2a83c04,0x1115c2b04a04,0x3e4a04a1605a05,
    0x111562b84604,0x1114a2a85c04,0x40320aa1085005,0xf94a2a04e04,0x1015c2a83e04,0x3e4a0401606005,0x3e300a81505605,0x3e300a81206005,0x3e300ac1185005,0x40320a80f84205,
    0xf9402c05c04,0x3e300aa0f05805,0x111422b04804,0xf9402a04204,0x1895c2b03604,0x189ac0c85404,0x189542b03604,0x151622c03804,0x544b8341605e05,0x159a80d05004,
    0x189ac0e84604,0x5e4a8321285605,0x52378ae0d04c05,0x544b83a1206205,0x544b0341305805,0x128e24a83404,0x48370ae0e85005,0x4a348ac0d05c05,0x141482b03804,0x48370b00d84c05,
    0x484c0361406005,0x129522a83404,0x484c0321285a05,0x484a0361305805,0x484b8321304e05,0x179b00c83e04,0x5e4a8361085605,0x52378ae0e04405,0x544b8341006205,0x544b0381105805,
    0x5a4b0380f84805,0x168aa0e0401205606,0x140b60b03e1205e06,0x544b03a0f84c05,0x4a368aa0d03e05,0x128a80d03e1505e06,0x48340b00e83e05,0x484c0321006005,0x484b83a0f05005,0x484a03a1084a05,
    0x171402b03404,0x3e368ac0e05005,0x3e340ac0d86205,0x3e348ae0d85805,0x3e378a80d84a05,0xf8ac0d84e1585a06,0x3e350b00d84c05,0x3e338ac0e06005,0x3e328a80d05005,0x40320aa0c84c05,
    0xf95a2c03a04,0x444b0381506005,0xf9582a03604,0x3e4a03a1286005,0x444b8321205605,0xf94e2b83604,0x3e4b83a0f05a05,0x3e300aa0d85005,0x404a8380f84605,0xf9402a03604,
    0x189aa0d83a04,0x179382a85804,0x140b4378ae04,0x151382c05e04,0x161342a85004,0x624b0360e04605,0x34380ac1285205,0x34350ae1285a05,0x149382b04a04,0xe8c8370b004,
    0x4c2d0ac1485a05,0x34328a81505605,0x484b8320e85a05,0x484c0320d85805,0x38320a81284e05,0x179382a04404,0x36388ac0f85205,0x34350ae1006005,0x161342a03e04,0x34380aa1004a05,
    0xd0ac0f04a1605c06,0x34358a81084a05,0x4c2d0aa1005a05,0x34328aa0f05805,0x38338ac1104805,0x36388aa0f84005,0x34308ac1585a05,0xe8be348ae04,0x38300aa1186205,0x34308ac1285205,
    0x34328a80f84205,0x34308ac1005c05,0xf9362c05004,0x34308aa1004a05,0xf93a2c03c04,0x345812e03,0xd1602c05804,0x34358ae0c85a05,0x34350ae0d85805,0xd15a2b84c04,
    0x344b84e1606005,0xd1582a04a04,0x34328a80e05c05,0x34328aa0d85005,0x34328aa0c84c05,0xd1602c04004,0x344b8401405a05,0xd1502b84004,0x344c0421285a05,0x344c03c1285805,
    0x34328a80d83e05,0xe93e2a86004,0x362f8aa0e85805,0x344b83c1084a05,0xe93e2a84204,0x342d8ae1705e05,0x342d8ae1506205,0x342d8ae1485605,0x342d8ac1305c05,0x342d8ae1205005,
    0x342d8aa1284c05,0x342d8ac1086205,0x344c0361085805,0x344b8360f04a05,0xd93e2c03404,0xd1362b86004,0x342d8ac0e05005,0xd1362c04c04,0x382d0a80e84005,0x3a2d0ac0c83805,
    0x626b0dc03,0x5e4a82e1506005,0xa8d8388e004,0x1612a3706204,0x544b0301586205,0x148ac358d004,0x189aa0b04a04,0x1892c3385204,0xc0d4388c804,0x1492e3206204,
    0x1492e3205604,0xa8cc378e004,0xa8ca378d004,0xc0d6320dc04,0x524b02e1204a05,0x48380aa0c04c05,0x121303405a04,0x484c0d023,0x121303386004,0x2a328c81385805,
    0x1214e2b83004,0x179aa0c04204,0xb0e24f85004,0x2c340be1706205,0x1612a3106204,0x159aa0c04404,0x1712c3104c04,0x30378be1185605,0x2a360c01206005,0x1612a3084804,
    0xc0c8388bc04,0x2a328c01486205,0x2a328c41505805,0x484b8300f05a05,0x121303085604,0x121303084e04,0x1712c3004404,0x2a300d61806205,0xc0be350e004,0x504b0be23,
    0xc0be368c804,0xa8be1004a1605a06,0xb8d2310c804,0x2a300c81306005,0x2a310ca1305805,0x2a328be1004e05,0x1115c2b02e04,0x2a300be1606005,0xb0c4340be04,0x444a82e1285c05,
    0x2a300be1285005,0x1112e3184804,0x1112c3085c04,0x2c308be1105205,0x3e300a80a84a05,0x1012a2f84204,0x1712c2e85e04,0xb0e24e05204,0xa8d8388ba04,0x544b0300e05e05,
    0x1492e2d05604,0x1892c2d84604,0x2a378ba1305805,0x2a358ba1285a05,0x1492c2e04a04,0xa8cc378ba04,0x2a328b41605a05,0x2a328ba1485605,0x121302e06004,0x2a328ba1205005,
    0x1292a2d04e04,0xb0e24d04204,0x5a2b0b80f85205,0x2a358ba1006005,0x151302e03e04,0x2a388b61004a05,0xa8b41004a1606006,0x2a360b41084a05,0x2a328b61106205,0x2a328b41005005,
    0x121302c84204,0xb0c4388b204,0x2a300b81585a05,0x2a300b81505805,0x2a300b81305c05,0x2a300b81285205,0x2a330b60f84005,0x1012a2e05c04,0x3e2b0ba0f05005,0x2a300b41084a05,
    0xf9302d83c04,0x189362a82c04,0xd0ac380d004,0x522b0b60e06205,0x1612a2d03a04,0xc0b4380c804,0x2a2e8cc1586205,0xc0b4350ca04,0xb0b4330dc04,0x302d0c61285605,
    0x129342a02a04,0x342b0c21686005,0x2a2e0c01605a05,0xa8ba360be04,0x342b0bc1306005,0x2c2e0c41185005,0x2a2e0c01284e05,0xb0b8310dc04,0xa8b8300d004,0x2a2e8be1004c05,
    0x1112c2c83804,0xd12e3786004,0xd12e3585a04,0xd1582a02e04,0xd12e3385a04,0xd12e3285204,0xd14a2a03004,0xd12e2f06004,0xd12e2f05004,0xe1400b0c804,
    0x342b0b21004205,0xd12e2c85a04,0xe92a2e05604,0x342b0b20d84c05,0xc0b42d8be04,0x3a4a8b823,0x1712c2c06204,0x5c2b0b01505e05,0xa8d8378b004,0x2a360ac1585a05,
    0x1492c2b85604,0xb15c3386204,0xb1623185004,0xb1523305c04,0x2a5614c03,0x2a328b01706205,0xc1483505c04,0x30520d423,0x2e5215e03,0xc1483185604,
    0x121302a04c04,0x1892c2a04404,0xb15c3105004,0xb1523086204,0xb1502f85204,0x2a378b01004c05,0x2c4f84e1405c05,0xa9583004a04,0x2c510461305c05,0xa94c3005804,
    0x305213c03,0xa8c0388b004,0x2c508441485c05,0xa8c4360ae04,0x2c508441186205,0x2c4f8421385205,0xa9403284c04,0x2a300ac1086205,0x1112e2a85404,0x2a310ae1004c05,
    0x444a82c0b84205,0x5e4a82c0b83205,0xb1622c85204,0xb1502d05c04,0xb1522e05004,0x2a388b00e84a05,0x2c4e04e1485c05,0x2a358b00d84c05,0x2c4e0461386205,0xa94a2e85804,
    0x305213203,0x2c4c8441706205,0xa8ac0e0401605a06,0x2c4d0421405205,0x2c4c83e1386205,0x2c4e0441185005,0x2a328b00d04205,0x2a300ae0d06005,0x2c4c83e1105005,0x2a300b00d04c05,
    0xf9302b03604,0xa8ba388ae04,0x2c4c8341406205,0xc0b4350ae04,0x302d0aa1286005,0x2c4c8341305205,0x130382b14804,0x2a2e0b01005a05,0x2c4c8381105205,0x342b0a81084a05,
    0x2c4c8341084405,0x384b15e03,0xd12e2b05004,0x2c4c8340e04e05,0xe92a2b83e04,0xd12e2a03a04,0xb1622a05c04,0xb15c2c05204,0xb1502a86204,0x2a5612e03,
    0xa8b0378ca04,0x2a2b0cc1605a05,0x2c4a84c1405205,0xc1482a86004,0xa8ac330d004,0xa94a2c04c04,0x2a2b8c41786005,0x2c4a03e1406205,0x2a2b8c41505805,0x2c4a8421386205,
    0x2c4a03e1305205,0xa94a2c04004,0xa8ae310e004,0xa9402b85804,0x1302e0b13e24,0xa8b0300be04,0x2a2b8ba1705e05,0x2c4a0381486205,0xa8b0358ba04,0x2c4a0341305c05,
    0x2c4a8381385005,0xc1482a83604,0x2c4a0341086205,0x2c4c0320f85205,0x2a4b83a1004a05,0xa8ae310ba04,0x2c4c0320d05c05,0x2c4a0340e05005,0x302d0ac0b84605,0x2a2e8ae0c03e05,
    0xd02c4e0ae04,0xa8b0378ae04,0x2c4a8301405c05,0xa9582b83004,0x2c4a02a1306205,0x2a2b0ae1385805,0xc12a3204a04,0x2c4a0300f85c05,0x2c4a8301085205,0x2a2b0b01084c05,
    0x2a2b0b01004205,0x2c4a8300c86205,0xa92e2e85804,0x2a2b0b00d84c05,0x2a2c0ae0d04005,0x2a2b8b00d03605,0x2a2b0ae0c05a05,0xc12a2b05604,0xa9302b84a04,0xa92e2c04004,
    0xa92e2c03a04,0x304a8ac23,0x5c5792203,0x1795c2905404,0x62748a203,0x545792403,0x1595c2985404,0x159502805a04,0x525592203,0x189a21185c04,
    0x5e490461585c05,0x179502804c04,0x58388a01385405,0x159a61185c04,0x52358a21205005,0x1899e1204a04,0x128e24805204,0x4a348a01786005,0x4a348a01585a05,0x4a348a01505805,
    0x485692403,0x4a378a01185005,0x121502905a04,0x485412203,0x120ce378a404,0x484904e1406005,0x121502984c04,0x904a3216204,0x1214c2785804,0x4c328482804e05,
    0x1895a2804004,0x189a20f85404,0x171582804004,0x151622904404,0x1599e1106204,0x159a60f85204,0x189a21104604,0x5a4803e1285605,0x50378a01104a05,0x56480421385a05,
    0x524883e1285605,0x5c488441204c05,0x4a368a00f85205,0x4a348a01005c05,0x1594e2804204,0x48370a41004e05,0x128a00f84e1505a06,0x483609e0f84c05,0x4a3209e1106205,0x48478401305805,
    0x1214e2904204,0x179422806004,0x3e368a21506205,0x3e368a21485605,0x1613e2805a04,0x544903e1105805,0x1693e2904804,0x3e368a21205005,0x3e348a21285a05,0x1413e2884804,
    0xf8ce388a204,0x44320a41586005,0x48340a60f84005,0x121422986004,0x121422985004,0x484903c1004e05,0x3e5692203,0xf95a2985804,0xf9502885a04,0x111542905604,
    0x111602804a04,0x3e4884e1406005,0xf9502884e04,0x3e3289e1106205,0xf94a2985204,0x403209e0f84c05,0xf95a2984004,0x3e3009e1585e05,0xf9582784004,0x3e488421385a05,
    0x3e3009e1205805,0xf94e2884204,0x444883e1085c05,0x444883e1085405,0xf9402784c04,0x3e5011e03,0x189602803604,0x5c488341606205,0x171582803a04,0x50378a00e85605,
    0x159a60d05c04,0x54360a00e05005,0x189a00d84a04,0x5c4803a1285805,0x52388a20d04c05,0x54488341306205,0x56480321385805,0x5a480381204a05,0x4a378a00c85205,0x4a348a00d86205,
    0x1594e2803a04,0x48380a40d04e05,0x484903a1406205,0x48348a40d84c05,0x48490361385a05,0x48490321385805,0x1214e2903a04,0x5c488341005e05,0x5e490320f85405,0x52378a40e83e05,
    0x54488381106205,0x56498320f85405,0x62480361004e05,0x168a20e03e1205206,0x148a20d03e1286006,0x50480381004805,0x4a3789e0d03e05,0x128a00c8441505e06,0x48358a60c84205,0x484903a0f05a05,
    0x484983a1085005,0x48330a60d03c05,0x1693e2903404,0x3e370a20e85005,0x3e340a20d06005,0x1413e2883404,0x3e370a60d84a05,0xf8a20d84e1506206,0x3e350a60d84a05,0x403209e0e06205,
    0x3e338a20d05805,0x3e338a20d04c05,0xf9602983604,0x44488381505c05,0xf9582783a04,0x3e488361385a05,0x3e4783a1285805,0xf94e2883a04,0x3e4883a0f05a05,0x3e4983a0f05805,
    0x3e3009e0d04a05,0x3e4983a0f04005,0x169382806204,0x169382805604,0x34380a21485605,0x149382886204,0x149382885604,0x179382984604,0x34380a21205005,0x34350a21306005,
    0x34350a41285005,0x60298343204c05,0x343289e1585e05,0x130b4348a204,0x38320a61385a05,0x343289e1205805,0x3a330a01184805,0x189362804204,0x34370a21085805,0x34358a40f05a05,
    0x34350a21085805,0x3a370a01104a05,0xd8a60f8481585c06,0x343589e1004a05,0x38338a01005e05,0x36320a41105205,0x343289e0f84c05,0x34308a21705e05,0x34308a21506205,0xe0c4348a204,
    0x362f8a61206005,0x34308a21205005,0x343289e0f84005,0x34308a20f85a05,0x3e488320e85005,0x111382884604,0xf9362984204,0x345812203,0xd15a2905804,0x34358a20c85a05,
    0xd1502885804,0xd1602984a04,0x344884c1405a05,0xd1502884c04,0x343289e0e06205,0xd14a2905204,0x345291e03,0xd15a2904004,0x34490401405a05,0x34350a40d84005,
    0x344903c1286005,0x34488421385805,0xe1482884004,0xd1422886004,0xd1422885004,0x344883c1084a05,0x364f92603,0xd1602903604,0x342d8a41505e05,0xe8b4350a404,
    0x34488321286005,0x34490361385805,0xe0b4338a204,0x34488361086005,0x342d8a40f85005,0x342e09e1004a05,0x382d0a60f04005,0x342e0a20c85a05,0x342d8a40e05205,0xe9382804604,
    0xd1362904204,0x344d92403,0x5e4902a1706005,0x1899e0b05604,0x171562982c04,0x564982a1706005,0x159a60a86204,0x141562802c04,0x189a20a84e04,0x5a4802e1205605,
    0x52378a40c04805,0x54490301206205,0x159a00c04e04,0x1794c2802804,0x483889e0b85805,0x48348a40b85a05,0x1594e2803004,0x48368a40a84c05,0x48498301406005,0x48490281405805,
    0x48490281305a05,0x48478301285805,0x1214c2982804,0x5c4882c1105e05,0x5e4902a1085405,0x50378a00b84405,0x54488300f86205,0x161aa0803e04,0x5c480301004a05,0x168a00b03e1285006,
    0x140a00b0401206006,0x504802c0f84a05,0x48378a40a04205,0x120a40a03e1605a06,0x4a350a60a83e05,0x48490281005a05,0x48490300f05005,0x48498300f04c05,0x189402802804,0x3e368a20a85805,
    0x3e350a20c05a05,0x3e340a20a85805,0x3e380a60a84a05,0xf8a20a0481605a06,0x3e360a60a04805,0x4a2f8a60a86205,0x3e338a40b05405,0x42320a60a84a05,0x111602802e04,0x444902c1505c05,
    0x111542902c04,0x3e488281305a05,0x444902a1285405,0xf94e2883004,0x3e488281005a05,0x3e488300f05005,0x3e478301004a05,0xf9402982804,0x189a20a03404,0x5a4802c0e05605,
    0x50388a00b03a05,0x56480300c85a05,0x1599e0c03404,0x5e480300c84c05,0x168a00b0381285206,0x140a20b0341205c06,0x56498300d04605,0x48388a40a03605,0x128a00a0341585a06,0x48340a60b83405,
    0x48490300c85a05,0x484782e0e85805,0x4a3209e0c03405,0x5a4802e0e03e05,0x170a20a8341005806,0x148a20b0380f85a06,0x524882e0e03e05,0x168a00a8381004a06,0x1e0b834100481585e07,0x7834158ac1104a06,
    0x128a00a0341005c06,0x128a00a03a0f85406,0x48490280e84205,0x3e378a40a03605,0xf8a60b0361506006,0x3e358a60a03a05,0xf89e0b03a1285e06,0xf8a20a8361385806,0x3e3289e0c03405,0x3e488300c85a05,
    0x444902a0d85605,0x3e498280e84a05,0x3e4782e0e84005,0x1713a2802e04,0x34380a20a85805,0x34358a20a06005,0x54488300d03805,0x38378a60a04805,0xd0a20a04a1585c06,0x3a358a00c04605,
    0x343289e0b06205,0x343309e0b05605,0x48490280d83a05,0x34380a40a84005,0xd0a20b0421486006,0x3a340a00b03e05,0xd0a20a03e1286006,0xd0a20b0421185806,0x383209e0c04005,0x3a2b83e2806005,
    0x34308a20a85805,0x362f8a60a84a05,0xf93a2782e04,0xd1602982e04,0x34488301406005,0x34358a40a03605,0x34490281286005,0x34488281305805,0xd14c2882804,0x344882e0f06005,
    0x34488301085005,0x34488300f04c05,0xd1402902804,0x342e0a20a06005,0x342d8a40b05205,0x342d8a40a84c05,0x342d8a40a84005,0x344882e0c83605,0x30378a01706005,0x2a378a41606005,
    0x2a360a21705e05,0x2a360a21506205,0x1492e2805804,0x1892c2984604,0x2a378a41285005,0x2a360a41205a05,0x1612a2984804,0x2a330a21705e05,0x2a330a21506205,0x2a328a61505605,
    0x2a328a61206005,0x121302905404,0x484782e0c04c05,0x5a4802c0b83e05,0x2a378a21085805,0x2a360a20f85a05,0x1612a2983e04,0x30380a01104805,0xa8a21004c1506206,0x2a358a41004e05,
    0x2a330a20f85a05,0x2a328a41105205,0x484782e0c04005,0x2a300a41706205,0x2a300a41505e05,0xc0be348a204,0x2a300a41205a05,0x2a310a21305805,0xa8c4330a204,0x3e2b0a60f06005,
    0xf9302885404,0x1112c2904604,0x1112e2803c04,0x1712c2983804,0x2a388a20d85805,0x2a360a20d06005,0x1412c2803804,0x2a378a40d84c05,0xa8a20e04c1405e06,0x2a358a60d84a05,
    0x2a328a60e05c05,0x2a330a20d05005,0x2a328a40d04e05,0x2a378a40d84005,0xa8a20e0401405e06,0x2e348a00e84405,0xa8a20d0401306006,0xa8a20d8441305606,0x2a328a60d83e05,0x2a300a60e06205,
    0x2a300a40e05205,0x2a310a40e84a05,0x2a300a40d04205,0xa8ba378a404,0x302d0a21505c05,0x2a360a40d03605,0x2a2e0a61285a05,0x2a2e0a21385805,0xb0b4338a404,0x2a2e0a61006005,
    0x2a2e8a41105605,0x2a2e8a41084805,0x2a300a40d03605,0x3a4802a0b85c05,0xd12e2785804,0xd12e2784a04,0xd12e2983c04,0xe1340b0a204,0x2c5712603,0x2a378a20b85005,
    0x2a358a20c05a05,0x2a5612203,0x2a378a60b84c05,0x30480481506005,0x30340a00b04805,0x2a328a60b05c05,0xa94c2885804,0x2a5292603,0x2a388a60b84005,0x241883e0b15605,
    0xa9582904004,0xa8a20b0441306006,0x2a488401305805,0xb940120a004,0x2e310a00b05c05,0x903e2b15804,0xa9402904c04,0x2a5012403,0x2a378a40c03a05,0xa8a20b8341605a06,
    0xa9582903a04,0x2c478341306205,0x2a4903a1285805,0x2a4883a1284c05,0x2c478381106205,0x30480360f85405,0x2a4903a1004c05,0x2a310a40b83605,0x2a2e0a20c05a05,0x240d02c4e05605,
    0x2a2e8a40c04805,0x2c2d0a40a04205,0x342b0a40a03605,0xa8b0388a204,0x304802c1505c05,0xc1542802c04,0x2a2b8a61206005,0x2a488301285805,0xa94c2883004,0x2c478300f86205,
    0x2a2c0a21105605,0x2a2b0a41004e05,0x304802c0f03e05,0x2a2b0a40e85a05,0x2a4882e0e85805,0x304802c0c84805,0x2a4902e0e84005,0xa93a2902e04,0x2a2b0a60b86005,0xa92e2985804,
    0xa92e2984a04,0xc12a2883e04,0xb92c2803404,0xb8a00a02a0b03006,0x189a00886004,0x5a388a00905405,0x58370a00985e05,0x80d8380d004,0x58680dc03,0x159a00985004,
    0x62480221385a05,0x20368ca1606005,0x98d6370c804,0x20340ca1606005,0x141203285804,0x1714a2802604,0x80ca368d004,0x4a350a00985c05,0x50480ca23,0x98c8370ca04,
    0x48490261605c05,0x80ce360ca04,0x48490261385a05,0x80cc1295604,0x20088461204a1304e07,0x1899e0883e04,0x20380c01605a05,0x22348be1706205,0x161203085e04,0x1599e0983e04,
    0x5e490260f84605,0x20380c01305005,0x20360bc1285a05,0x159262f84604,0x98c8380be04,0x26320c21585c05,0x26320c21505605,0x121263086004,0x20328bc1385805,0x4a3209e0983e05,
    0x179422802604,0x80c0380d004,0x20360bc1006005,0x88be348d004,0x98be380c804,0x222f8ce1485c05,0x98be350ca04,0x80c0330dc04,0x262f8c61285605,0x48498c223,
    0x20300c21686005,0x20308c01605a05,0x98be358bc04,0x20300bc1306005,0x88cc0f95604,0xf94a2782604,0x44480221086005,0x80c0308d004,0xf9262f04a04,0x111422802204,
    0x5e480240c86005,0x22370b41486205,0x20360b61686005,0x161202e05a04,0x80d0360ba04,0x20380ba1285a05,0x20368ba1305805,0x20360ba1386005,0x50480220e04805,0x80cc368ba04,
    0x26320b81506005,0x20340b61284c05,0x48490260c86005,0x80b81295804,0x48478240e84c05,0x5a480220e03e05,0x20380ba1085805,0x80b6100501606006,0x149222e03e04,0x80b61004c1686006,
    0x80b21004a1605a06,0x20340b61004a05,0x20330b21005a05,0x20328ba0f05005,0x48478240e84005,0x3e3789e0903a05,0x20300b21606005,0x22348b40f84205,0x20308ba1285a05,0x20300b21285005,
    0x26320b60f84205,0xf9262d86004,0x88d80f93804,0x3e478220e84c05,0x3e478220e84005,0x189362802604,0x20380b60e85805,0x22348b40e05c05,0x80b6360d004,0x202e8cc1686005,
    0x202d8cc1605a05,0x98b8350c804,0x20328b20e85a05,0x80b6330d004,0x202d8ca1304e05,0xd0a20903c1706206,0x222d0c21485c05,0x20360b20d84005,0x202e8c21305a05,0x202d8c01305005,
    0x80ba330bc04,0x80ba308e004,0x20308b60e85805,0x20300b20d84c05,0x3e498b623,0x222d0b21706205,0x34488241605c05,0x80ba360b204,0x202d8ba1306005,0x34488241385005,
    0xd14a2782404,0x34488261086005,0x202d8ba1085805,0x88c80e13e04,0xd1422882604,0x34488240c86005,0x222d0b20e05205,0xe1222d04804,0xd1222c84204,0xd1362902604,
    0x5e490260a85c05,0x22388aa1485c05,0x80d8368b004,0x159262a85c04,0x159262a85404,0x169202b84a04,0x20380ae1385805,0x20340ae1285a05,0x50480220b04805,0x98c8370ae04,
    0x20328a81605a05,0x80ce360ae04,0x80e21292e04,0x48478240c05805,0x80ca338b004,0x20368ae1006005,0x20368ae1085805,0x20340ae1006005,0x141202b84004,0x20368b01004c05,
    0x80a81004a1606006,0x22348aa0f84c05,0x20328b00f05a05,0x20328a81005005,0x90c01212c04,0x20380b01004205,0x262f8ac1506005,0x98be350ae04,0x262f8aa1286005,0x222f8aa1385005,
    0x262f8ac1184a05,0x88ae0f96204,0x20300ae0f05005,0xf9222a04e04,0x3e478260b84005,0x62480220a03a05,0x20368ae0d85805,0x22348aa0e06205,0x20340ae0d85805,0x20380b00d84c05,
    0x88aa0d04c1485c06,0x20360a80d84a05,0x20328a80e86005,0x20328b00c85005,0x121262b83204,0x20380b00d84005,0x80ae0d8401405a06,0x22340aa0d03e05,0x80ae0d8401386006,0x80b00d83c1285806,
    0x20330a80e84005,0x20300ae0c85a05,0x222f8a80d05005,0x88aa0d03e1084e06,0x88ae0f93804,0x80ba380b004,0x202d8b01606005,0x80ba340ae04,0x202e8ae1386005,0x202d8ae1385805,
    0x36320a40982a05,0x202e8b01086005,0x202e8ae1085605,0x202d8b01084c05,0x202d8b01004205,0x222d0a80e05c05,0x202d8ae0e85005,0x34478220b84a05,0x202e8b00d84205,0x382d0a20982805,
    0x171302802204,0x88aa388d004,0x2a358a20986005,0x151302802404,0x80b0368ca04,0x222a8cc1486205,0x98aa358ca04,0x80ae338e004,0x130a0088280a85606,0x121302782404,
    0x22388a80a83e05,0x202c0c01406005,0x80b0360bc04,0x202b8c01386205,0x202b8bc1385805,0x98aa328be04,0x20300a80b86005,0x202c0bc1005805,0x3e2b09e0984a05,0xf9302782204,
    0x80b0380ba04,0x202c0b61605a05,0x2a358a40983605,0x222a8b81386205,0x222a8b41305005,0x80ae338ba04,0x202c0b61086005,0x202b8ba0f05005,0x202b8b21004e05,0x80b0300b204,
    0x80ae2e8dc04,0x262e0aa0b05405,0x2c2d09e0904c05,0x202c0b60e84205,0x34488240a03005,0x80b0368ae04,0x202b8a81605a05,0x98aa358ae04,0xa8a20902c1385e06,0x202c0a81285805,
    0xa94a2902604,0x202b8b00f05a05,0x222a8b00f85005,0xc1202f04a04,0x222f8a80a83005,0xc1202d86004,0x222a8b00e05205,0x2a488240e84c05,0x2a488240e84005,0x30480b623,
    0x30480220a85c05,0x2a488240c05805,0xa9222c04c04,0xb9202b04004,0x2a2b0a40983605,0xa9302882404,0x805e290261685c06,0x20368a41606005,0x26358a01706005,0x20360a61406005,
    0x148a0088241405606,0x169202904c04,0x20380a21385805,0x20340a21285a05,0x141202884c04,0x20368a61284c05,0x20330a21405e05,0x98c8350a404,0x80a41295e04,0x26320a41185605,
    0x80cc338a204,0x62480220983c05,0x20368a21085805,0x20340a21006005,0x159262803c04,0x20380a41004e05,0x80a20f04c1605a06,0x203609e1004a05,0x20328a60f06005,0x20330a20f05005,
    0x121262903c04,0x98be370a204,0x20300a41406205,0x80a40f0401405806,0x20308a61285a05,0x20308a21385805,0x80c0338a404,0x88a40f95e04,0x20300a61085005,0x3e478220984c05,
    0xf9262883c04,0x20380a40e85a05,0x20380a20e85005,0x20360a20c85a05,0x159262803204,0x20380a60d84a05,0x80a20d84c1405a06,0x26350a00e04a05,0x20330a20c85a05,0x203289e0e85805,
    0x121262903204,0x20368a40d84005,0x80a40c8401605a06,0x20340a40d84005,0x80a20c8401305a06,0x80a20d8421385806,0x20328a60c84205,0x80a60e8401086006,0x20300a40c85005,0x20308a60d84a05,
    0xf9262883204,0x80ba368a404,0x202e8a41405a05,0x20340a40d83a05,0x202e8a41386005,0x80a20c83a1285006,0x20328a60c83605,0x80a40c83a1006006,0x22360382803e05,0x202d8a41004e05,
    0x202e8a40f04205,0xe1222805e04,0x262e0a00d85405,0x202e8a40d84e05,0x34488240983c05,0x34488240983205,0x169202902e04,0x20368a20b85005,0x20360a20a06005,0x141202882e04,
    0x20368a60b84c05,0x80a40a04a1605a06,0x26358a00b84605,0x20330a20a06005,0x20330a20a05005,0x48478240982e05,0x22370a60a83e05,0x80a20c03c1606006,0x20340a60b84005,0x80a20a0401306006,
    0x80a20b83c1385806,0x203289e0c04005,0x20308a20c05a05,0x203009e0b85805,0x20308a20c04e05,0x3e478220982e05,0x20368a40c03a05,0x80a20c0361406006,0x22348a40a83405,0x80a20c0321285a06,
    0x80a20a0361305806,0x26320a40a83605,0x80a20c0321006006,0x80a20b83a0f05006,0x809e0b83a1004a06,0x20300a40a03605,0x202d8a60b86005,0x202d8a40c05005,0x202d8a60c04c05,0x202e8a40c03c05,
    0x34478220902e05,0x202b8a61786005,0x202c0a21405a05,0x80b0340a204,0x202b8a61385a05,0x202b8a61285205,0x262a8a41204a05,0x202b8a60f06005,0x202b8a60f05005,0x202c0a21084e05,
    0x222a8a60f84205,0x202b8a60c85a05,0x202b89e0e85805,0x222a8a40d04e05,0x202c0a20c84205,0x98aa2e0a204,0xb9202885e04,0x262a8a40b05605,0x202c0a20a04c05,0xc1202883c04,
    0xc1202883204,0x98aa2b0a404,0x169202882404,0x20368a40985805,0x20340a20905a05,0x50480a223,0x80a6380ca04,0x80a20904e1406006,0x20340a20984c05,0x202904a2886205,
    0x203309e0885805,0x48478220902605,0x20368a40984005,0x80a4098401405a06,0x203609e0904005,0x20298c21286005,0x20288c21385005,0x20338a20904205,0x20308a20986005,0x20308a20985005,
    0x203009e0904c05,0xf9222782604,0x20380a40983605,0x98a0088381505c06,0x203609e0903a05,0x80a2090361385a06,0x809e0903a1285806,0x80a6328b204,0x80a20903a0f05a06,0x80a40983a0f05806,
    0x20298b61084a05,0x80a40983a0f04006,0x80a4098360e85a06,0x80a2090320e85006,0x262e0a00884605,0x202d8a40984205,0xd1222782404,0x80a6380ae04,0x98a00902c1505c06,0x26350a00902c05,
    0x80a2090281305a06,0x20288a81305005,0x20330a20982805,0x80a2090281005a06,0x80a2090300f05006,0x20298ae0f04a05,0x20300a40982805,0x20298ae0d86005,0x20288b00c85005,0x20298ae0c84a05,
    0x20298ae0d84205,0x202e89e0902e05,0x80a2090280c06006,0x202b89e0985805,0x202b89e0984a05,0x80a62b8bc04,0x242d0200b0a205,0xa9222902604,0x80a2090261806206,0x80a2090261605c06,
    0x80a2090261405606,0x80a2090261385a06,0x20288a41305605,0x203289e0902605,0x20298a21086005,0x1e08022090260f85607,0x20298a40f04a05,0x80a6308a204,0x20298a40d86005,0x20288a40e05805,
    0x22290b40804805,0x20288a60c84205,0x80a62d8a404,0x20288a40b86205,0x809e088240c05806,0x202889e0c04c05,0x20290ac0884005,0x20298a20b83205,0x202c09e0882405,0x80a2290de04,
    0x80a2290d604,0x809e088240984c06,0x20298a20903c05,0x20298a20903205,0x809e088240982e06,0x202889e0902605]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem start : ∀v∈parts 7 7, ∃w, startOK states v w=true := by
  apply by_blocks (startOK states) (parts 7 7) firstWords 54 (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

theorem covered : Coverage 4 7 := by
  apply joined 4 7 states start
  intro e he
  simp only [states,List.mem_cons,List.not_mem_nil] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact finish0
  · exact finish1
  · exact finish2
  · exact finish3
  · exact finish4
  · exact finish5
  · exact finish6
  · exact finish7
  · exact False.elim h
end Case7

theorem coverage : ∀t≤7, Coverage (maxPairs t) t := by
  intro t ht
  interval_cases t
  · exact Case0.covered
  · exact Case1.covered
  · exact Case2.covered
  · exact Case3.covered
  · exact Case4.covered
  · exact Case5.covered
  · exact Case6.covered
  · exact Case7.covered

end ToroidalSide55Packing.Fast
end Toroidal55Recombined

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H3_R1.H2 :=
  Toroidal55Recombined.ToroidalSide55Packing.all_rows Toroidal55Recombined.ToroidalSide55Packing.Fast.coverage
