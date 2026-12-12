import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Prove the horizontal placement for side 51.
Credit: @Katsurado
-/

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

noncomputable def differences (R : I → Finset (ZMod p)) (i j : I) :=
  (R i).toList.flatMap fun a => (R j).toList.map (fun b => a-b)

private theorem length_diffs (R : I → Finset (ZMod p)) (i j : I) :
    (differences R i j).length = (R i).card * (R j).card := by
  simp [differences,List.length_flatMap]

private theorem has_diff (R : I → Finset (ZMod p)) {i j : I} {a b : ZMod p}
    (ha : a∈R i) (hb : b∈R j) : a-b∈differences R i j := by
  exact List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr ha,List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩⟩

theorem pack (ids : List I) (nd : ids.Nodup) (full : ∀ i, i∈ids)
    (R : I → Finset (ZMod p)) (w : I→Nat) (pos : ∀ i, 0 < w i)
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
    have le : k < w i+w j := hk.trans_le ((length_diffs R i j) ▸ enough i j ne)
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
  let _ : Std.Symm clean := ⟨fun i j ok clash=> ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=> pairs.forall (full i) (full j) ne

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
  obtain ⟨t,ok⟩ := free_pos (fun j:P=> w j.val) (fun j=> j.property) (mass.trans_lt room)
    (fun a b:P=> D a.val b.val) (fun i j ne=> cost _ _ (fun eq=> ne (Subtype.ext eq)))
    (fun i j=> rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=> t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=> by have := j.property; rw [eq,z] at this; omega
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
    exact ok _ _ (fun eq=> ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=> cross j i hj hi (by simpa using rev i j _ hit)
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
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=> Nat.zero_le _) (mem_univ i)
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
      | some j => exact two i j (fun eq=> ne (congrArg some eq))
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
  refine ⟨fun i=> t (some i)-t none,fun i=> ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=> ne (Option.some.inj eq))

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
  exact ⟨t,fun i=> by simpa using allowed i,fun i j lt=> by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing

namespace ToroidalSide51Cross
open Finset
abbrev I := Fin 51
abbrev F := ZMod 17
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Give each graph a vertical offset. Each of the m layers then has distinct
field coordinates, disjoint from the old coordinates in that layer. -/
theorem graph_batch (m : ℕ) (S : Finset I) (f : I→Fin m→F) (old : Fin m→Finset F)
    (w : ℕ) (two : m ≤ w+w) (room : S.card*w<17)
    (space : (∑k,(old k).card)+(S.card*w-w)<17) :
    ∃ x : I→F, (∀i∈S,∀k,f i k+x i∉old k) ∧
      ∀k,Set.InjOn (fun i=> f i k+x i) (S : Set I) := by
  classical
  let U (i : S) := univ.biUnion (fun k:Fin m=>(old k).image (fun a=> a-f i k))
  let D (i j : S) := univ.image (fun k:Fin m=> f i k-f j k)
  have size (i : S) : (U i).card≤∑k,(old k).card :=
    card_biUnion_le.trans (sum_le_sum (fun k _=> card_image_le))
  have total : (∑_i:S,w)=S.card*w := by simp
  obtain ⟨v,away,diff⟩ := ShufflePrime.Packing.forbidden_lists (p:=17) (fun _ : S=> w)
    (fun i=>(U i)ᶜ) D (by rwa [total]) (fun i=> by
      rw [total,card_compl,ZMod.card]; have := size i; omega)
    (fun i j _=>(card_image_le.trans (by simpa using two)))
  let x (i : I) := if h:i∈S then v ⟨i,h⟩ else 0
  have eq (i:I) (hi:i∈S) : x i=v ⟨i,hi⟩ := dif_pos hi
  refine ⟨x,?_,?_⟩
  · intro i hi k mem
    apply (mem_compl.mp (away ⟨i,hi⟩))
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr ⟨_,mem,by rw [←eq i hi]; abel⟩⟩
  · intro k i hi j hj same
    by_contra ne
    let u:S:=⟨i,hi⟩
    let z:S:=⟨j,hj⟩
    have contradiction (y t:S) (lt:y < t) (hit : f y k+v y=f t k+v t) : False := by
      apply diff y t lt
      apply mem_image.mpr
      refine ⟨k,mem_univ _,?_⟩
      change f y k-f t k=v t-v y
      linear_combination hit
    have hit : f u k+v u=f z k+v z := by simpa only [←eq i hi,←eq j hj,u,z] using same
    rcases lt_or_gt_of_ne (show u≠z from fun h=> ne (congrArg Subtype.val h)) with lt|gt
    · exact contradiction u z lt hit
    · exact contradiction z u gt hit.symm

end ToroidalSide51Cross

/-! Horizontal placement for three large columns on a cyclic board.
The pair replacement and singleton completion arguments are adapted from the H3 proof. -/
namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
private def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



private theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card < Fintype.card K + 2) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

private theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (T i) (h₀ i)) (shift (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
  classical
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩

private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)

private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)

private theorem cost (B A Z : Finset K) :
    (forbidden B A Z).card ≤ Z.card*(diffs B A).card := by
  classical
  simpa [forbidden,shift] using
    (card_biUnion_le (s:=Z) (t:=fun z => shift (diffs B A) z))

private theorem avoids {A B Z : Finset K} {z w : K}
    (hz : z∉forbidden B A Z) (hw : w∈Z) :
    Disjoint (shift A z) (shift B w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,ea⟩ := mem_map.mp hy
  obtain ⟨b,hb,eb⟩ := mem_map.mp hy'
  change a+z=y at ea
  change b+w=y at eb
  apply hz
  apply mem_biUnion.mpr
  refine ⟨w,hw,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a)∈B ×ˢ A)
  · change b-a+w=z
    calc
      b-a+w=(b+w)-a := by abel
      _=(a+z)-a := by rw [ea,eb]
      _=z := by abel

private theorem count_diffs (A B : Finset K) (xs : List K)
    (cover : ∀ b∈B, ∀ a∈A, b-a∈xs.toFinset) :
    (diffs B A).card ≤ xs.length := by
  apply (Finset.card_le_card (t:=xs.toFinset) ?_).trans
  · exact List.toFinset_card_le _
  · rintro x hx
    obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp hx
    exact cover b (mem_product.mp hm).1 a (mem_product.mp hm).2

private theorem tri_tri (a b c : K) :
    (diffs {a,b,c} {a,b,c}).card ≤ 7 := by
  apply count_diffs _ _ [0,a-b,a-c,b-a,b-c,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp

private theorem tri_pair (a b c : K) :
    (diffs {a,b,c} {a,b}).card ≤ 5 := by
  apply count_diffs _ _ [0,a-b,b-a,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem pair_pair (a b : K) :
    (diffs {a,b} {a,b}).card ≤ 3 := by
  apply count_diffs _ _ [0,a-b,b-a]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- Reserve translates of one shape while avoiding specified offsets. -/
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j < k, X.card + j*(diffs A A).card < Fintype.card K) :
    ∃ Z : Finset K, Z.card=k ∧ (∀ z∈Z,z∉X) ∧
      ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (shift A z) (shift A w) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨Z,cz,clear,sep⟩ := ih (fun j hj => budget j (by omega))
    let bad := X ∪ forbidden A A Z
    have ub : bad.card < Fintype.card K := by
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add_left (cost A A Z) _).trans_lt
        (by simpa [cz] using budget k (Nat.lt_succ_self k)))
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
        (show bad.card < (univ : Finset K).card by simpa using ub)
    have hx : z∉X := fun mem => hz (mem_union_left _ mem)
    have hf : z∉forbidden A A Z := fun mem => hz (mem_union_right _ mem)
    have new (w) (hw : w∈Z) := avoids hf hw
    have fresh : z∉Z := by
      intro hold
      obtain ⟨a,ha⟩ := nonempty
      have hm : a+z∈shift A z := mem_map.mpr ⟨a,ha,rfl⟩
      exact disjoint_left.mp (new z hold) hm hm
    refine ⟨insert z Z,by rw [card_insert_of_notMem fresh,cz],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact hx
      · exact clear _ h
    · intro w hw u hu ne
      rcases mem_insert.mp hw with ew|hw0
      · subst w
        exact new _ ((mem_insert.mp hu).resolve_left ne.symm)
      · rcases mem_insert.mp hu with eu|hu0
        · subst u
          exact (new _ hw0).symm
        · exact sep _ hw0 _ hu0 ne

/-- The triple rows all use columns a,b,c. The preferred pairs all use a,b.
The remaining pairs may have any spacing. Every other row has at most one mark. -/
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card ≤ 1)
    (mass : (∑ i, (S i).card) ≤ Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card) < Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card < Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card ≤ 3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card ≤ 3
    omega
  obtain ⟨Zt,nt,_,tri_sep⟩ := reserve_shape C ∅ hC tr.card (fun j hj => by
    have d := Nat.mul_le_mul_left j (tri_tri a b c)
    simp only [card_empty,zero_add]
    change j*(diffs {a,b,c} {a,b,c}).card < Fintype.card K
    omega)
  let F := Zt.biUnion (shift C)
  have fcard : F.card ≤ 3*tr.card := by
    have t := card_biUnion_le (s:=Zt) (t:=shift C)
    have sumEq : (∑ z∈Zt, (shift C z).card) = Zt.card*C.card := by simp [shift]
    rw [sumEq,nt] at t
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left tr.card cc)
  let X := forbidden C A Zt
  have xc : X.card ≤ 5*tr.card := by
    have bound := (cost C A Zt).trans (Nat.mul_le_mul_left Zt.card (tri_pair a b c))
    simpa [X,nt,Nat.mul_comm] using bound
  obtain ⟨Zp,np,allowed,pair_sep⟩ := reserve_shape A X hA (old.card+todo.card) (fun j hj => by
    have d := Nat.mul_le_mul_left j (pair_pair a b)
    change X.card+j*(diffs {a,b} {a,b}).card < Fintype.card K
    omega)
  have outside (z : K) (hz : z∈Zp) : Disjoint (shift A z) F := by
    apply disjoint_left.mpr
    intro x hx hF
    obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hF
    exact disjoint_left.mp (avoids (allowed z hz) hw) hx hw'
  let E := Zp.map (Equiv.addRight a).toEmbedding
  have eq_edge (z : K) : edge (b-a) (z+a) = shift A z := by
    rw [← shape a b (z+a)]
    simp [A]
  have ecount : E.card=old.card+todo.card := by simpa [E] using np
  have esep : ∀ z∈E, ∀ w∈E, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w) := by
    intro z hz w hw ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change Disjoint (edge _ (u+a)) (edge _ (v+a))
    rw [eq_edge,eq_edge]
    exact pair_sep _ hu _ hv (fun e => ne (e ▸ rfl))
  have eavoid : ∀ z∈E, Disjoint (edge (b-a) z) F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change Disjoint (edge _ (u+a)) F
    rw [eq_edge]
    exact outside _ hu
  obtain ⟨hp,hpF,hpp⟩ := replace_pairs S a b old todo dp same pairs F E ecount esep eavoid
    (by omega)
  let e : tr ≃ Zt := Finset.equivOfCardEq nt.symm
  let ht (i : K) := if hi : i∈tr then (e ⟨i,hi⟩).val else 0
  have htz (i) (hi : i∈tr) : ht i∈Zt := by simpa [ht,hi] using (e ⟨i,hi⟩).property
  have subset (i) (hi : i∈tr) : shift (S i) (ht i) ⊆ F := by
    rw [triples i hi]
    exact fun x hx => mem_biUnion.mpr ⟨ht i,htz i hi,hx⟩
  let h (i : K) := if i∈tr then ht i else hp i
  apply finish S _ light mass h
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · simp only [h,if_pos hi,if_pos hj,triples i hi,triples j hj]
    apply tri_sep _ (htz _ hi) _ (htz _ hj)
    intro eq
    have ev : (e ⟨i,hi⟩).val=(e ⟨j,hj⟩).val := by simpa [ht,hi,hj] using eq
    exact ne (congrArg Subtype.val (e.injective (Subtype.ext ev)))
  · have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,hi,notj] using (hpF j hj).symm.mono_left (subset _ hi)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    simpa [h,noti,hj] using (hpF i hi).mono_right (subset _ hj)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,noti,notj] using hpp _ hi _ hj ne

end ToroidalThreeHorizontal

namespace ToroidalSide51CrossCRT
open Finset
abbrev G := Fin 3 × ZMod 17

def shape (P : Finset (Fin 51)) (d : Fin 51→ZMod 17) (a : Fin 51→Fin 3→ZMod 17)
    (i : Fin 51) : Finset G :=
  if i∈P then {(0,0),(1,d i)} else univ.image (fun k : Fin 3=>(k,a i k))

def normalized (P T : Finset (Fin 51)) (d : Fin 51→ZMod 17)
    (a : Fin 51→Fin 3→ZMod 17) : Prop :=
  ∃h:Fin 51→G,∀i∈P∪T,∀j∈P∪T,i≠j →
    Disjoint ((shape P d a i).map (Equiv.addRight (h i)).toEmbedding)
      ((shape P d a j).map (Equiv.addRight (h j)).toEmbedding)
end ToroidalSide51CrossCRT

namespace ToroidalSide51Cross
open Finset ToroidalSide51CrossCRT
abbrev L := Fin 3
def atLayer (P : Finset I) (d : I→F) (a : I→L→F) (o : I→L) (x : I→F) (i : I) (k : L) : F :=
  (if i∈P then (if k=0 then 0 else d i) else a i (o i+k))+x i

def before (P T : Finset I) (l : I) (k : L) := if k=2 then T else (P.erase l)∪T

/-- Move the rainbow triples first, with any prescribed rotation. The pairs
other than l then fit into layers zero and one while avoiding the triples. -/
theorem prepare (P T : Finset I) (sep:Disjoint P T) (d:I→F) (a:I→L→F) (o:I→L)
    (profile : (P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2)) (l:I) (hl:l∈P) :
    ∃x:I→F,∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set I) := by
  classical
  obtain ⟨z,_,tz⟩ := graph_batch 3 T (fun i k=> a i (o i+k)) (fun _=>∅) 2 (by decide)
    (by rcases profile with h|h <;> omega) (by simp; rcases profile with h|h <;> omega)
  let P' := P.erase l
  let tval (k:L) (i:I) := a i (o i+k)+z i
  let old (k:Fin 2) := T.image (tval k.castSucc)
  have count (k:Fin 2) : (old k).card=T.card := card_image_of_injOn (tz _)
  have nP : P'.card=P.card-1 := card_erase_of_mem hl
  let f (i:I) (k:Fin 2) : F := if k=0 then 0 else d i
  obtain ⟨y,avoid,py⟩ := graph_batch 2 P' f old 1 (by decide)
    (by rw [nP]; rcases profile with h|h <;> omega)
    (by simp only [count,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,nP,mul_one]
        rcases profile with h|h <;> omega)
  let x (i:I) := if i∈P then y i else z i
  have nt (i:I) (hi:i∈T) : i∉P := fun hp=> disjoint_left.mp sep hp hi
  have tr (k:L) (i:I) (hi:i∈T) : atLayer P d a o x i k=tval k i := by simp [atLayer,x,nt i hi,tval]
  have pa (k:Fin 2) (i:I) (hi:i∈P') : atLayer P d a o x i k.castSucc=f i k+y i := by
    have hp:=mem_of_mem_erase hi
    fin_cases k <;> simp [atLayer,x,hp,f]
  refine ⟨x,fun k=>?_⟩
  by_cases two:k=2
  · subst k
    intro i hi j hj e
    change atLayer P d a o x i 2=atLayer P d a o x j 2 at e
    change i∈T at hi
    change j∈T at hj
    rw [tr _ _ hi,tr _ _ hj] at e
    exact tz _ hi hj e
  have kl:k.val<2 := by
    have kn:k.val≠2 := fun h=> two (Fin.ext h)
    have h:k.val<3:=k.isLt
    omega
  let r:Fin 2:=⟨k.val,kl⟩
  have eq : r.castSucc=k := Fin.ext rfl
  intro i hi j hj e
  change atLayer P d a o x i k=atLayer P d a o x j k at e
  have mem (i:I) (hi:i∈before P T l k) : i∈P' ∨ i∈T := by simpa [before,two,P'] using hi
  rcases mem _ hi with ip|it <;> rcases mem _ hj with jp|jt
  · rw [←eq,pa r i ip,pa r j jp] at e
    exact py _ ip jp e
  · exfalso
    apply avoid i ip r
    exact mem_image.mpr ⟨j,jt,by rw [←eq,pa r i ip,tr _ j jt] at e; exact e.symm⟩
  · exfalso
    apply avoid j jp r
    exact mem_image.mpr ⟨i,it,by rw [←eq,pa r j jp,tr _ i it] at e; exact e⟩
  · rw [tr _ i it,tr _ j jt] at e
    exact tz _ it jt e
end ToroidalSide51Cross

namespace ToroidalSide51Cross
open Finset ToroidalSide51CrossCRT

def taken (P T : Finset I) (l : I) (d : I→F) (a : I→L→F) (o : I→L) (x : I→F) (k : L) : Finset F :=
  (before P T l k).image (fun i=> atLayer P d a o x i k)

private def oldShift (P : Finset I) (o : I→L) (x : I→F) (i : I) : G :=
  (if i∈P then 0 else -o i,x i)

private theorem occupied (P T : Finset I) (l : I) (d : I→F) (a : I→L→F) (o : I→L) (x : I→F)
    (i : I) (hi : i∈P∪T) (ne : i≠l) (z : G)
    (hz : z∈(shape P d a i).map (Equiv.addRight (oldShift P o x i)).toEmbedding) :
    i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1 := by
  obtain ⟨w,hw,e⟩:=mem_map.mp hz
  change w+oldShift P o x i=z at e
  subst z
  by_cases h : i∈P
  · have memb : w=(0,0) ∨ w=(1,d i) := by simpa only [shape,if_pos h,mem_insert,mem_singleton] using hw
    have zero : (0:L)≠2 := by decide
    have one : (1:L)≠2 := by decide
    have nonzero : (1:L)≠0 := by decide
    rcases memb with rfl|rfl <;> simp [oldShift,before,atLayer,h,ne,zero,one,nonzero]
  · have it : i∈T := (mem_union.mp hi).resolve_left h
    have memb : w∈univ.image (fun q : L=>(q,a i q)) := by simpa only [shape,if_neg h] using hw
    obtain ⟨q,_,rfl⟩:=mem_image.mp memb
    have ident : o i+(q + -o i)=q := by abel
    have old : oldShift P o x i=(-o i,x i) := by simp [oldShift,h]
    rw [old]
    change i∈before P T l (q + -o i) ∧ a i q+x i=atLayer P d a o x i (q + -o i)
    constructor
    · by_cases top : q + -o i=2 <;> simp [before,top,it]
    · simp [atLayer,h,ident]

theorem extend (P T : Finset I) (_sep : Disjoint P T) (d : I→F) (a : I→L→F)
    (o : I→L) (l : I) (hl : l∈P) (x : I→F)
    (inj : ∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set I))
    (k : L) (b : F) (hole : b∉taken P T l d a o x k)
    (next : b+d l∉taken P T l d a o x (k+1)) : normalized P T d a := by
  let v (i : I) : G := if i=l then (k,b) else oldShift P o x i
  have last (z : G) (hz : z∈(shape P d a l).map (Equiv.addRight (v l)).toEmbedding) :
      z.2∉taken P T l d a o x z.1 := by
    obtain ⟨w,hw,e⟩:=mem_map.mp hz
    change w+v l=z at e
    have memb : w=(0,0) ∨ w=(1,d l) := by simpa only [shape,if_pos hl,mem_insert,mem_singleton] using hw
    subst z
    rcases memb with rfl|rfl
    · simpa [v] using hole
    · simpa [v,add_comm] using next
  have earlier (i : I) (hi:i∈P∪T) (ne:i≠l) (z : G)
      (hz : z∈(shape P d a i).map (Equiv.addRight (v i)).toEmbedding) :
      i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1 :=
    occupied P T l d a o x i hi ne z (by simpa only [v,if_neg ne] using hz)
  have included (i : I) (z : G) (h : i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1) :
      z.2∈taken P T l d a o x z.1 := mem_image.mpr ⟨i,h.1,h.2.symm⟩
  refine ⟨v,?_⟩
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro z zi zj
  by_cases il : i=l
  · subst i
    exact last z zi (included j z (earlier j hj ij.symm z zj))
  by_cases jl : j=l
  · subst j
    exact last z zj (included i z (earlier i hi il z zi))
  have bi:=earlier i hi il z zi
  have bj:=earlier j hj jl z zj
  exact ij (inj z.1 bi.1 bj.1 (bi.2.symm.trans bj.2))
end ToroidalSide51Cross

namespace ToroidalSide51Cross
open Finset

/-- The sum over holes in layer zero minus the sum over holes in layer one
equals the sum of all directed displacements of the rows already placed. -/
theorem hole_sum (P T : Finset I) (sep : Disjoint P T) (d:I→F) (a:I→L→F) (o:I→L)
    (x:I→F) (l:I) (_hl:l∈P)
    (inj:∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set I)) :
    (∑z∈((before P T l 0).image (fun i=> atLayer P d a o x i 0))ᶜ,z)-
      (∑z∈((before P T l 1).image (fun i=> atLayer P d a o x i 1))ᶜ,z)=
      (∑i∈P.erase l,d i)+(∑j∈T,(a j (o j+1)-a j (o j))) := by
  classical
  let f (k:L) (i:I) := atLayer P d a o x i k
  let V (k:L) := (before P T l k).image (f k)
  have balance (k:L) :
      (∑z∈(V k)ᶜ,z)+(∑i∈before P T l k,f k i)=∑z:F,z := by
    have sumEq : (∑z∈V k,z)=(∑i∈before P T l k,f k i) := by
      dsimp only [V]
      rw [sum_image (fun i hi j hj eq=> inj k hi hj eq)]
    rw [←sumEq]
    exact sum_compl_add_sum (V k) (fun z=> z)
  have b0 : before P T l 0=P.erase l∪T := if_neg (by decide : (0:L)≠2)
  have b1 : before P T l 1=P.erase l∪T := if_neg (by decide : (1:L)≠2)
  have dis : Disjoint (P.erase l) T := sep.mono_left (erase_subset ..)
  have pairSum : (∑i∈P.erase l,(f 1 i-f 0 i))=∑i∈P.erase l,d i := by
    apply sum_congr rfl
    intro i hi
    have hp := mem_of_mem_erase hi
    simp [f,atLayer,hp]
  have tripleSum : (∑j∈T,(f 1 j-f 0 j))=∑j∈T,(a j (o j+1)-a j (o j)) := by
    apply sum_congr rfl
    intro j hj
    have hp : j∉P := fun h=> disjoint_left.mp sep h hj
    simp [f,atLayer,hp]
  change (∑z∈(V 0)ᶜ,z)-(∑z∈(V 1)ᶜ,z)=_
  calc
    _=(∑i∈before P T l 1,f 1 i)-(∑i∈before P T l 0,f 0 i) := by
      linear_combination balance 0-balance 1
    _=_ := by
      rw [b1,b0,sum_union dis,sum_union dis,←pairSum,←tripleSum]
      simp only [sum_sub_distrib]
      abel

end ToroidalSide51Cross

namespace ToroidalSide51Cross
open Finset

/-- The sum of the coordinates of a translated set records its cardinality. -/
theorem sum_translate (S : Finset (ZMod 17)) (d : ZMod 17) :
    (∑x∈S.map (Equiv.addRight d).toEmbedding,x)=(∑x∈S,x)+(S.card:ZMod 17)*d := by
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.coe_addRight,sum_add_distrib,
    sum_const,nsmul_eq_mul]

theorem obstruction (A B C : Finset (ZMod 17)) (T : ℕ) (d : ZMod 17)
    (ha : A.card=T) (hb : B.card=T) (hc : C.card=T)
    (bc : ∀x∈B,x+d∈C) (ca : ∀x∈C,x+d∈A) :
    B.map (Equiv.addRight d).toEmbedding=C ∧ C.map (Equiv.addRight d).toEmbedding=A ∧
      (∑x∈A,x)-(∑x∈B,x)=(2*(T:ZMod 17))*d := by
  classical
  have same (U V : Finset (ZMod 17)) (size : U.card=V.card) (inside : ∀x∈U,x+d∈V) :
      U.map (Equiv.addRight d).toEmbedding=V := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
      exact inside y hy
    · simpa only [card_map] using size.ge
  have eb:=same B C (hb.trans hc.symm) bc
  have ec:=same C A (hc.trans ha.symm) ca
  refine ⟨eb,ec,?_⟩
  have bsum:=sum_translate B d
  have csum:=sum_translate C d
  rw [eb,hb] at bsum
  rw [ec,hc] at csum
  rw [csum,bsum]
  ring

/-- B offers a starting position and A offers an ending position. Positions
in C are occupied. Failure in both directions forces a coordinate sum. -/
theorem obstruction_of_blocked (A B C : Finset (ZMod 17)) (T : ℕ) (d : ZMod 17)
    (ha : A.card=T) (hb : B.card=T) (hc : C.card=T)
    (blocked₁ : ¬(∃x∈B,x+d∉C)) (blocked₂ : ¬(∃x:ZMod 17,x∉C ∧ x+d∈A)) :
    B.map (Equiv.addRight d).toEmbedding=C ∧ C.map (Equiv.addRight d).toEmbedding=A ∧
      (∑x∈A,x)-(∑x∈B,x)=(2*(T:ZMod 17))*d := by
  classical
  have ca : A⊆C.map (Equiv.addRight d).toEmbedding := by
    intro y hy
    have yes : y-d∈C := by
      by_contra no
      exact blocked₂ ⟨y-d,no,by simpa using hy⟩
    exact mem_map.mpr ⟨y-d,yes,sub_add_cancel y d⟩
  have eq : A=C.map (Equiv.addRight d).toEmbedding :=
    eq_of_subset_of_card_le ca (by simp only [card_map,ha,hc,le_refl])
  apply obstruction A B C T d ha hb hc
  · intro x hx
    exact Classical.byContradiction (fun no => blocked₁ ⟨x,hx,no⟩)
  · intro x hx
    rw [eq]
    exact mem_map.mpr ⟨x,hx,rfl⟩

end ToroidalSide51Cross

namespace ToroidalSide51Cross
open Finset

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- If every choice of the last pair and all rotations yields the sum
obstruction, every row has constant coordinate modulo 17. -/
theorem rigid (P T : Finset (Fin 51)) (d : Fin 51→ZMod 17) (a : Fin 51→Fin 3→ZMod 17)
    (counts : (P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2))
    (forced : ∀i∈P,∀o:Fin 51→Fin 3,
      (∑j∈P,d j)+(∑j∈T,(a j (o j+1)-a j (o j)))=(2*(T.card:ZMod 17)+1)*d i) :
    (∀i∈P,d i=0) ∧ ∀j∈T,∀k,a j k=a j 0 := by
  classical
  let w : ZMod 17 := 2*(T.card:ZMod 17)+1
  let delta (j : Fin 51) (k : Fin 3) := a j (k+1)-a j k
  have f (i) (hi:i∈P) (o:Fin 51→Fin 3) :
      (∑j∈P,d j)+(∑j∈T,delta j (o j))=w*d i := forced i hi o
  obtain ⟨i₀,hi₀⟩:=card_pos.mp (show 0 < P.card by
    rcases counts with ⟨hp,_⟩|⟨hp,_⟩ <;> omega)
  have localEq (j) (hj:j∈T) (k:Fin 3) : delta j k=delta j 0 := by
    let o (s:Fin 3) := Function.update (fun _:Fin 51=>(0:Fin 3)) j s
    have eval (s:Fin 3) : (∑u∈T,delta u (o s u))=(∑u∈T.erase j,delta u 0)+delta j s := by
      calc
        _=(∑u∈T.erase j,delta u (o s u))+delta j (o s j) := (T.sum_erase_add _ hj).symm
        _=(∑u∈T.erase j,delta u 0)+delta j s := by
          simp only [o,Function.update_self]
          apply congrArg (fun v : ZMod 17=> v+delta j s)
          apply sum_congr rfl
          intro u hu
          rw [Function.update_of_ne (mem_erase.mp hu).1]
    have h₁:=f i₀ hi₀ (o k)
    have h₀:=f i₀ hi₀ (o 0)
    rw [eval] at h₁ h₀
    exact add_left_cancel (add_left_cancel (h₁.trans h₀.symm))
  have triple (j) (hj:j∈T) (k:Fin 3) : a j k=a j 0 := by
    have h₁: a j 1-a j 0=a j 2-a j 1 := (localEq j hj 1).symm
    have h₂: a j 1-a j 0=a j 0-a j 2 := (localEq j hj 2).symm
    have hz : (3:ZMod 17)*(a j 1-a j 0)=0 := by linear_combination h₁+h₂
    have z₁:=sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide))
    have z₂: a j 2=a j 0 := by linear_combination -h₁+2*z₁
    fin_cases k <;> first | rfl | exact z₁ | exact z₂
  have roots : (∑j∈T,delta j 0)=0 := by
    apply sum_eq_zero
    intro j hj
    exact sub_eq_zero.mpr (triple j hj (0+1))
  have weights (i) (hi:i∈P) : (∑j∈P,d j)=w*d i := by
    simpa only [roots,add_zero] using f i hi (fun _=>0)
  have wn : w≠0 := by
    rcases counts with ⟨_,ht⟩|⟨_,ht⟩ <;> simp only [w,ht] <;> decide
  have diff : (P.card:ZMod 17)-w≠0 := by
    rcases counts with ⟨hp,ht⟩|⟨hp,ht⟩ <;> simp only [w,hp,ht] <;> decide
  refine ⟨?_,triple⟩
  intro i hi
  have same (j) (hj:j∈P) : d j=d i :=
    mul_left_cancel₀ wn ((weights j hj).symm.trans (weights i hi))
  have total : (∑j∈P,d j)=(P.card:ZMod 17)*d i := by
    calc
      _=∑_j∈P,d i := sum_congr rfl same
      _=_ := by rw [sum_const,nsmul_eq_mul]
  have zero : ((P.card:ZMod 17)-w)*d i=0 := by
    rw [sub_mul,←total,←weights i hi,sub_self]
  exact (mul_eq_zero.mp zero).resolve_left diff

end ToroidalSide51Cross

namespace ToroidalSide51CrossCRT
open Finset

/-- Give each row its own coordinate modulo 17. Translations in this
coordinate preserve the distinct positions within an individual row. -/
theorem rigid_pack (P T : Finset (Fin 51)) (d : Fin 51→ZMod 17)
    (a : Fin 51→Fin 3→ZMod 17) (room : (P∪T).card ≤ 17)
    (pair : ∀i∈P,d i=0) (triple : ∀i∈T,∀k,a i k=a i 0) :
    normalized P T d a := by
  classical
  let U:=P∪T
  let base (i : Fin 51) : ZMod 17 := if i∈P then 0 else a i 0
  have constant (i : Fin 51) (hi:i∈U) (z:G) (hz:z∈shape P d a i) : z.2=base i := by
    by_cases hp:i∈P
    · simp only [shape,if_pos hp,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · simp [base,hp]
      · simpa [base,hp] using pair i hp
    · have ht:= (mem_union.mp hi).resolve_left hp
      simp only [shape,if_neg hp] at hz
      obtain ⟨k,_,rfl⟩:=mem_image.mp hz
      simpa [base,hp] using triple i ht k
  let e:=Fintype.equivFinOfCardEq (α:=U) (n:=U.card) (by simp)
  let f:=Fintype.equivFinOfCardEq (α:=ZMod 17) (n:=17) (ZMod.card 17)
  let g (i:U) := f.symm ⟨(e i).val,(e i).isLt.trans_le room⟩
  have inj : Function.Injective g := by
    intro i j eq
    exact e.injective (Fin.ext (congrArg (fun u:Fin 17=> u.val) (f.symm.injective eq)))
  let h (i:Fin 51) : G := (0,if hi:i∈U then g ⟨i,hi⟩-base i else 0)
  have atTarget (i:Fin 51) (hi:i∈U) (x:G)
      (hx:x∈(shape P d a i).map (Equiv.addRight (h i)).toEmbedding) : x.2=g ⟨i,hi⟩ := by
    obtain ⟨z,hz,eq⟩:=mem_map.mp hx
    change z+h i=x at eq
    rw [←eq]
    change z.2+(if hj:i∈U then g ⟨i,hj⟩-base i else 0)=g ⟨i,hi⟩
    rw [dif_pos hi,constant i hi z hz]
    abel
  refine ⟨h,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro x hx hy
  exact ne (congrArg Subtype.val (inj ((atTarget i hi x hx).symm.trans (atTarget j hj x hy))))

end ToroidalSide51CrossCRT

namespace ToroidalSide51Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 51
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t

/-- At three residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=3 ∧ dot t e+(k-1)*w<17 ∧ (k=1 ∨ k*w<17))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=> List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=> layer L (A i) r) := by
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
  have one : Disjoint (layer L old r) (s.biUnion (fun i=> layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=> layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide51Layers

namespace ToroidalSide51Layers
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

private theorem negative_coords (L : ℕ) (good : L=3) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 51 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=3) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 51 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 51 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=> min best (v.rotateLeft k)) b) := by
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
theorem orient_to (L : ℕ) (good : L=3) (A : Finset K) (t : List ℕ)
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

end ToroidalSide51Layers

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

/-- A difference set of size at most s+1 from two s-point sets, for s ≥ 3,
forces the ambient group to have a subgroup of order s or s+1. -/
theorem subgroup_order [Fintype K] {P Q : Finset K} {s : ℕ} (hp : P.card=s) (hq : Q.card=s)
    (hs : 3 ≤ s) (small : (diff P Q).card ≤ s+1) :
    ∃ h : ℕ, h ∣ Fintype.card K ∧ s ≤ h ∧ h ≤ s+1 := by
  obtain ⟨H,_,lower,total⟩ := difference_subgroup_budget (u:=s-1) hp hq (by omega) (by omega) (by omega) small
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K)] at dvd
  refine ⟨Nat.card H,dvd,lower,?_⟩
  by_contra! bad
  have upper := (Nat.mul_le_mul_right (s-1) (by omega : s+2 ≤ Nat.card H)).trans total
  have add := Nat.sub_add_cancel (show 1 ≤ s by omega)
  nlinarith only [upper,congrArg (fun a : ℕ => a*s) add,add,hs]

/-- The three growth cases used in the side-35 packing proof. -/
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd

end ToroidalSide35Difference

namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

/-- Pack repeated copies of one pair together with pairs of arbitrary differences. -/
theorem mixed_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (length : 3*(old.card+todo.card) ≤ Fintype.card K)
    (space : 2*old.card+4*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨Z,cz,sep⟩ := reserve (b-a) _ length
  obtain ⟨h,_,works⟩ := replace_pairs R a b old todo split same pairs ∅ Z cz sep
    (by simp) (by simp only [card_empty,cz]; omega)
  exact ⟨h,works⟩

end ToroidalReservedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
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

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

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

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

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

namespace ToroidalSide51CrossCRT
open Finset ToroidalSide51Layers ToroidalThreeHorizontal
private def coords (x : Fin 51) : G := (Fin.ofNat 3 x.val,(x.val : ZMod 17))
private def physical (g : G) : Fin 51 := Fin.ofNat 51 (34*g.1.val+18*g.2.val)

private theorem coords_add : ∀x y:Fin 51, coords (x+y)=coords x+coords y := by decide +kernel
private theorem coords_physical : ∀g:G, coords (physical g)=g := by decide +kernel

private def value (A : Finset (Fin 51)) (q : Fin 3) : ZMod 17 :=
  ∑x∈layer 3 A q.val,(coords x).2

private theorem at_level (A : Finset (Fin 51)) (x : Fin 51) (hx : x∈A)
    (q : Fin 3) (eq : (coords x).1=q) : x∈layer 3 A q.val :=
  mem_filter.mpr ⟨hx,congrArg Fin.val eq⟩

private theorem value_of (A : Finset (Fin 51)) (q : Fin 3) (x : Fin 51)
    (mem : x∈layer 3 A q.val) (one : (layer 3 A q.val).card=1) :
    value A q=(coords x).2 := by
  obtain ⟨y,e⟩:=card_eq_one.mp one
  have xy : x=y := by simpa only [e,mem_singleton] using mem
  simp [value,e,xy]

private theorem pair_points (A : Finset (Fin 51)) (row : counts 3 A=[1,1,0])
    (x : Fin 51) (hx : x∈A) :
    coords x+(0,-value A 0)∈({(0,0),(1,value A 1-value A 0)} : Finset G) := by
  have l0 : (layer 3 A 0).card=1 := congrArg (fun t : List ℕ=> t.getD 0 0) row
  have l1 : (layer 3 A 1).card=1 := congrArg (fun t : List ℕ=> t.getD 1 0) row
  have l2 : (layer 3 A 2).card=0 := congrArg (fun t : List ℕ=> t.getD 2 0) row
  have cases3 : ∀q:Fin 3,q=0 ∨ q=1 ∨ q=2 := by decide
  rcases cases3 (coords x).1 with eq|eq|eq
  · have rep : coords x=(0,value A 0) :=
      Prod.ext eq (value_of A 0 x (at_level A x hx 0 eq) l0).symm
    simp [rep,Prod.mk_add_mk]
  · have rep : coords x=(1,value A 1) :=
      Prod.ext eq (value_of A 1 x (at_level A x hx 1 eq) l1).symm
    simp [rep,Prod.mk_add_mk,sub_eq_add_neg]
  · have ht := card_pos.mpr (show (layer 3 A 2).Nonempty from ⟨x,at_level A x hx 2 eq⟩)
    omega

private theorem triple_points (A : Finset (Fin 51)) (row : counts 3 A=[1,1,1])
    (x : Fin 51) (hx : x∈A) :
    coords x∈univ.image (fun q : Fin 3=>(q,value A q)) := by
  have one (q : Fin 3) : (layer 3 A q.val).card=1 := by
    have cases3 : ∀q:Fin 3,q=0 ∨ q=1 ∨ q=2 := by decide
    rcases cases3 q with rfl|rfl|rfl
    · exact congrArg (fun t : List ℕ=> t.getD 0 0) row
    · exact congrArg (fun t : List ℕ=> t.getD 1 0) row
    · exact congrArg (fun t : List ℕ=> t.getD 2 0) row
  refine mem_image.mpr ⟨(coords x).1,mem_univ _,Prod.ext rfl ?_⟩
  exact value_of A _ x (at_level A x hx _ rfl) (one _)

set_option maxHeartbeats 800000 in
/-- Row translations in the cyclic board realize every normalized packing. -/
theorem of_normalized (R : Fin 51→Finset (Fin 51)) (P T : Finset (Fin 51))
    (pair : ∀i∈P,canon (counts 3 (R i))=[0,1,1])
    (trip : ∀i∈T,canon (counts 3 (R i))=[1,1,1])
    (pack : ∀(d : Fin 51→ZMod 17) (a : Fin 51→Fin 3→ZMod 17), normalized P T d a) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  classical
  let t (i : Fin 51) : List ℕ := if i∈P then [1,1,0] else [1,1,1]
  have can (i : Fin 51) : ∃z:Fin 51, i∈P∪T → counts 3 (shift (R i) z)=t i := by
    by_cases hi : i∈P∪T
    · have len : (t i).length=3 := by by_cases h : i∈P <;> simp [t,h]
      have eq : canon (counts 3 (R i))=canon (t i) := by
        by_cases h : i∈P
        · rw [pair i h,show t i=[1,1,0] by simp [t,h]];decide
        · rw [trip i ((mem_union.mp hi).resolve_left h),show t i=[1,1,1] by simp [t,h]];decide
      obtain ⟨z,hz⟩:=orient_to 3 rfl (R i) (t i) len eq
      exact ⟨z,fun _=> hz⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose z hz using can
  let B (i : Fin 51) := shift (R i) (z i)
  let a (i : Fin 51) := value (B i)
  let d (i : Fin 51) := a i 1-a i 0
  let u (i : Fin 51) : G := coords (z i)+(if i∈P then (0,-a i 0) else 0)
  have localMem (i : Fin 51) (hi : i∈P∪T) (x : Fin 51) (hx : x∈R i) :
      coords x+u i∈shape P d a i := by
    have here : x+z i∈B i := mem_map.mpr ⟨x,hx,rfl⟩
    by_cases h : i∈P
    · have row : counts 3 (B i)=[1,1,0] := by simpa only [B,t,if_pos h] using hz i hi
      simp only [shape,u,if_pos h,←add_assoc,←coords_add]
      exact pair_points (B i) row _ here
    · have row : counts 3 (B i)=[1,1,1] := by simpa only [B,t,if_neg h] using hz i hi
      simp only [shape,u,if_neg h,add_zero,←coords_add]
      exact triple_points (B i) row _ here
  obtain ⟨h,hsep⟩:=pack d a
  let v (i : Fin 51) := physical (u i+h i)
  have send (i : Fin 51) (hi : i∈P∪T) (w : Fin 51) (hw : w∈shift (R i) (v i)) :
      coords w∈(shape P d a i).map (Equiv.addRight (h i)).toEmbedding := by
    obtain ⟨x,hx,e⟩:=mem_map.mp hw
    change x+v i=w at e
    refine mem_map.mpr ⟨coords x+u i,localMem i hi x hx,?_⟩
    change coords x+u i+h i=coords w
    rw [←e,coords_add,show coords (v i)=u i+h i from coords_physical _,add_assoc]
  refine ⟨v,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro w hwI hwJ
  exact disjoint_left.mp (hsep i hi j hj ne) (send i hi w hwI) (send j hj w hwJ)
end ToroidalSide51CrossCRT

namespace ToroidalPrimeFibers
open Finset ToroidalThreeHorizontal

variable (L p : ℕ) [NeZero L] [Fact (Nat.Prime p)]
abbrev Board (L p : ℕ) := Fin (L*p)

def residue (x : Board L p) : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
def field (x : Board L p) : ZMod p := (x.val/L : ℕ)
def lift (t : ZMod p) : Board L p := ⟨L*t.val,Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (NeZero.pos L)⟩
def layer (A : Finset (Board L p)) (r : Fin L) := A.filter (fun x=> residue L p x=r)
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
  univ.biUnion (fun r=>(A r ×ˢ B r).image (fun z=> z.1-z.2))

omit [NeZero L] in
private theorem cost (A B : Fin L→Finset (ZMod p)) :
    (bad L p A B).card≤∑r,(A r).card*(B r).card := by
  exact card_biUnion_le.trans (sum_le_sum (fun r _=> card_image_le.trans_eq (card_product ..)))

omit [NeZero L] in
private theorem clash {A B : Fin L→Finset (ZMod p)} (r : Fin L) {a b : ZMod p}
    (ha:a∈A r) (hb:b∈B r) : a-b∈bad L p A B :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:ZMod p×ZMod p=> z.1-z.2)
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
    (cost L p _ _).trans (sum_le_sum (fun r _=> Nat.mul_le_mul card_image_le card_image_le))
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
  obtain ⟨t,on,apart⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun i:ids=> w i.val) allowed
    (fun i j=> bad L p (S (R i.val)) (S (R j.val))) (total ▸ room) enough rel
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
    rcases lt_or_gt_of_ne (show a≠b from fun e=> ne (congrArg Subtype.val e)) with lt|gt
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
  obtain ⟨h,away,apart,size⟩ := weighted_batch L p R ids occupied (fun _=> w)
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
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=> shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=> o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers

namespace ToroidalSide51Layers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=> x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=> x.val%L)]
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
    (later : clears R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=> if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=> disjoint_left.mp sep hs hi)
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
    (shape : ids.map (fun i=> canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=> canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=> canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=> shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=> separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=> canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=> ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide51Layers

namespace ToroidalSide51Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 3 17 A)=counts 3 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<3 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 3→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 3 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=3) :
    List.ofFn (fun r:Fin 3=> t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 3 (R i))=canon t)
    (ok : permitted 3 (counts 3 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 3 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 3) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 3 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 3 a (ToroidalPrimeFibers.counts 3 17 old)=dot t (counts 3 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 3 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 3 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 3 17 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 3 a a ≤ 2*u) ∧ s.card*u<17 ∧
      ToroidalPrimeFibers.dot 3 a (ToroidalPrimeFibers.counts 3 17 old)+(s.card-1)*u<17 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 3 17 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 3 R := fun s old t same ok=> batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 3 (R i)))))
    (ok : run 3 (List.replicate 3 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 3 R (batches R) ids nd moves shapes ok

end ToroidalSide51Layers

namespace ToroidalSide51Packing
open Finset ToroidalSide51Layers
abbrev Shape := List ℕ

def pairTypes : List Shape := [[0,0,2],[0,1,1]]
def tripleTypes : List Shape := [[0,0,3],[0,2,1],[0,1,2],[1,1,1]]
def tag (R : K→Finset K) (i : K) := canon (counts 3 (R i))

def Crossed : Prop := ∀(R : K→Finset K) (P T : Finset K), Disjoint P T →
  ((P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2)) →
  (∀i∈P,tag R i=[0,1,1]) → (∀i∈T,tag R i=[1,1,1]) → ToroidalLinkedPairs.joint R (P∪T)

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
    (ok : (parts 3 r).all (fun v=> decide (canon v∈keys))=true) : canon (counts 3 A)∈keys := by
  have mem:=parts_mem (counts 3 A)
  rw [counts_length,counts_sum 3 (by decide),size] at mem
  exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)

def freq (keys l : List Shape) := keys.map (fun k=> l.count k)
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
  · have hx : x∉l := fun e=> h (known x e)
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
  copies pairTypes (v.take 2) ++ copies tripleTypes (v.drop 2)

def missing (v : List ℕ) : Bool :=
  v==[0,16,0,0,0,1] || v==[0,14,0,0,0,2]

def Evidence (v : List ℕ) : Prop := missing v=true ∨
  ∃ms, (inventory ms).Perm (expected v) ∧ run 3 [0,0,0] ms=true

def Coverage (p t : ℕ) : Prop :=
  ∀a ≤ p,∀v∈parts 4 t,Evidence ([a,p-a]++v)

/-- Decode one byte per homogeneous prime-fiber batch. The low digit of the
whole word records the number of batches. -/
def alphabet : List Shape :=
  [[2,0,0],[0,0,2],[0,2,0],[1,1,0],[1,0,1],[0,1,1],
   [3,0,0],[0,0,3],[0,3,0],[2,1,0],[1,0,2],[0,2,1],
   [2,0,1],[0,1,2],[1,2,0],[1,1,1]]

def readMoves : ℕ → ℕ → List Move
  | 0,_ => []
  | n+1,w => (alphabet.getD ((w/16)%16) [],(w%16)+1)::readMoves n (w/256)

def decode (w : ℕ) := readMoves (w%32) (w/32)
def wordOK (v : List ℕ) (w : ℕ) : Bool :=
  if w=0 then missing v else
  decide ((inventory (decode w)).Perm (expected v)) && run 3 [0,0,0] (decode w)

def readBlock (a b : ℕ) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => wordOK ([a,b]++v) w && readBlock a b vs ws
  | _,_ => false

theorem block_sound (a b : ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (ok : readBlock a b vs ws=true) : ∀v∈vs,Evidence ([a,b]++v) := by
  induction vs generalizing ws with
  | nil => simp
  | cons u vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl|more
      · by_cases zero : w=0
        · exact Or.inl (by simpa [wordOK,zero] using first)
        · have both := Bool.and_eq_true_iff.mp (show (decide ((inventory (decode w)).Perm (expected ([a,b]++v))) &&
              run 3 [0,0,0] (decode w))=true from by simpa [wordOK,zero] using first)
          exact Or.inr ⟨decode w,of_decide_eq_true both.1,both.2⟩
      · exact ih ws rest v more

end ToroidalSide51Packing

namespace ToroidalSide51Cross
open Finset ToroidalSide51CrossCRT

/-- Failure of both other orientations would prescribe the same equation
for every choice of last pair and every orientation of each rainbow triple. -/
theorem forced (P T : Finset I) (sep:Disjoint P T) (d:I→F) (a:I→L→F)
    (profile : (P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2))
    (no:¬normalized P T d a) (l:I) (hl:l∈P) (o:I→L) :
    (∑j∈P,d j)+(∑j∈T,(a j (o j+1)-a j (o j)))=(2*(T.card:F)+1)*d l := by
  classical
  obtain ⟨x,inj⟩:=prepare P T sep d a o profile l hl
  let U := taken P T l d a o x
  have card (k:L) : (U k).card=(before P T l k).card := card_image_of_injOn (inj k)
  have sums : ((P.erase l)∪T).card=P.card-1+T.card := by
    rw [card_union_of_disjoint (sep.mono_left (erase_subset _ _)),card_erase_of_mem hl]
  have holes (k:L) (ne:k≠2) : (U k)ᶜ.card=T.card := by
    rw [card_compl,ZMod.card,card,before,if_neg ne,sums]
    rcases profile with h|h <;> omega
  have c2 : (U 2).card=T.card := by rw [card]; simp [before]
  have reject (k:L) (b:F) (hb:b∉U k) (hv:b+d l∉U (k+1)) := no (extend P T sep d a o l hl x inj k b hb hv)
  have bc : ¬∃b∈(U 1)ᶜ,b+d l∉U 2 := by
    rintro ⟨b,h,h'⟩
    exact reject 1 b (mem_compl.mp h) h'
  have ca : ¬∃b:F,b∉U 2 ∧ b+d l∈(U 0)ᶜ := by
    rintro ⟨b,h,h'⟩
    exact reject 2 b h (mem_compl.mp h')
  have sum := (obstruction_of_blocked (U 0)ᶜ (U 1)ᶜ (U 2) T.card (d l)
    (holes 0 (by decide)) (holes 1 (by decide)) c2 bc ca).2.2
  have calculated := hole_sum P T sep d a o x l hl inj
  have move := (calculated.symm.trans sum)
  have insert := add_sum_erase P d hl
  rw [←insert]
  calc
    d l + (∑j∈P.erase l,d j) + (∑j∈T,(a j (o j+1)-a j (o j))) =
        ((∑j∈P.erase l,d j)+(∑j∈T,(a j (o j+1)-a j (o j))))+d l := by abel
    _ = _ := by rw [move]; ring

theorem all_normalized (P T:Finset I) (sep:Disjoint P T) (d:I→F) (a:I→L→F)
    (profile : (P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2)) : normalized P T d a := by
  classical
  by_contra no
  obtain ⟨pz,tz⟩ := rigid P T d a profile (forced P T sep d a profile no)
  have room : (P∪T).card ≤ 17 := by rw [card_union_of_disjoint sep]; rcases profile with h|h <;> omega
  exact no (rigid_pack P T d a room pz tz)

theorem crossed : ToroidalSide51Packing.Crossed := by
  intro R P T sep profile pair trip
  exact of_normalized R P T pair trip (fun d a=> all_normalized P T sep d a profile)
end ToroidalSide51Cross

namespace ToroidalSide51Packing
open Finset ToroidalSide51Layers

def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- A placement theorem for the largest requested number of pairs at a fixed triple count. -/
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)

/-- Unused row labels can carry artificial pairs. Restriction afterwards preserves all original rows. -/
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 51)
    (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card ≤ p) (tc : T.card=t)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
  classical
  have subset : P⊆Tᶜ := fun _ hi=> mem_compl.mpr (disjoint_left.mp dis hi)
  have room : p ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
  let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
  have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
  have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
    intro i hi
    by_cases inside:i∈P
    · rw [same i (mem_union_left _ inside)]
      exact two i inside
    · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
      rw [show RR i=({0,1}:Finset K) from if_neg outside]
      decide) (fun i hi=> by rw [same i (mem_union_right _ hi)]; exact three i hi)
  have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
    (fun hp=> mem_union_left _ (sub hp)) (mem_union_right _)
  refine ⟨h,fun i hi j hj ne=>?_⟩
  simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne

/-- Convert the six counts in a row-family certificate into a placement of
the original labeled rows. Only the two explicitly named inventories need
the separate crossed-pair argument. -/
theorem place_of_coverage (crossed : Crossed) {p t : ℕ} (cover : Coverage p t) : ExactRows t p := by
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
  let a:=pl.count [0,0,2]
  let b:=pl.count [0,1,1]
  let c:=tl.count [0,0,3]
  let d:=tl.count [0,2,1]
  let e:=tl.count [0,1,2]
  let f:=tl.count [1,1,1]
  have pcount : a+b=p := by
    have h:=freq_total pairTypes pl (by decide) ps
    simpa [a,b,pairTypes,freq,pl,pc] using h
  have tcount : c+(d+(e+f))=t := by
    have h:=freq_total tripleTypes tl (by decide) ts
    simpa [c,d,e,f,tripleTypes,freq,tl,tc] using h
  have porder : pl.Perm (copies pairTypes [a,b]) := grouped pl pairTypes (by decide) ps
  have torder : tl.Perm (copies tripleTypes [c,d,e,f]) := grouped tl tripleTypes (by decide) ts
  have inside := parts_mem [c,d,e,f]
  have sz : [c,d,e,f].sum=t := by simpa using tcount
  rw [sz] at inside
  have ev:=cover a (by omega) [c,d,e,f] inside
  rw [show p-a=b by omega] at ev
  rcases ev with miss|⟨ms,perm,run⟩
  · have codes : [a,b,c,d,e,f]=[0,16,0,0,0,1] ∨ [a,b,c,d,e,f]=[0,14,0,0,0,2] := by
      simpa only [missing,Bool.or_eq_true,beq_iff_eq,List.cons_append,List.nil_append] using miss
    simp only [List.cons.injEq,and_true] at codes
    have za : a=0 := by rcases codes with h|h <;> tauto
    have zc : c=0 := by rcases codes with h|h <;> tauto
    have zd : d=0 := by rcases codes with h|h <;> tauto
    have ze : e=0 := by rcases codes with h|h <;> tauto
    apply crossed R P T dis
    · rw [pc,tc]
      omega
    · intro i hi
      have eq : pl.Perm (List.replicate b [0,1,1]) := by simpa [pairTypes,copies,za] using porder
      exact (List.mem_replicate.mp (eq.mem_iff.mp (List.mem_map_of_mem (f:=tag R) (mem_toList.mpr hi)))).2
    · intro i hi
      have eq : tl.Perm (List.replicate f [1,1,1]) := by simpa [tripleTypes,copies,zc,zd,ze] using torder
      exact (List.mem_replicate.mp (eq.mem_iff.mp (List.mem_map_of_mem (f:=tag R) (mem_toList.mpr hi)))).2
  · let ids:=P.toList++T.toList
    have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
      intro i hi j hj eq
      subst j
      exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)⟩
    have ordered : (inventory ms).Perm (ids.map (fun i=> canon (counts 3 (R i)))) := by
      rw [List.map_append]
      exact perm.trans (porder.append torder).symm
    change ToroidalLinkedPairs.joint R (P∪T)
    simpa [ids] using execute R ids nd ms ordered run

end ToroidalSide51Packing

namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

-- A cell is written (column, row).
def height (v : K → K) (P : K × K) := P.2 + v P.1
def fiber (S : Finset (K × K)) (v : K → K) (y : K) :=
  S.filter (fun P => height v P = y)
def weight (S : Finset (K × K)) (v : K → K) :=
  ∑ y : K, (fiber S v y).card * ((fiber S v y).card - 1)

private theorem pair_bound (P Q : K × K) (hne : P ≠ Q) :
    Fintype.card K * ((univ : Finset (K → K)).filter (fun v => height v P = height v Q)).card
      ≤ Fintype.card (K → K) := by
  classical
  let T := (univ : Finset (K → K)).filter (fun v => height v P = height v Q)
  let encode : K × T → (K → K) := fun z => Function.update z.2.val P.1 z.1
  have inj : Function.Injective encode := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Function.update v.val P.1 x = Function.update w.val P.1 y at h
    have hxy : x = y := by simpa using congrFun h P.1
    have hv := (mem_filter.mp v.property).2
    have hw := (mem_filter.mp w.property).2
    change P.2 + v.val P.1 = Q.2 + v.val Q.1 at hv
    change P.2 + w.val P.1 = Q.2 + w.val Q.1 at hw
    have different : Q.1 ≠ P.1 := by
      intro eq
      rw [eq] at hv
      exact hne (Prod.ext eq.symm (add_right_cancel hv))
    have agree (k : K) (hk : k ≠ P.1) : v.val k = w.val k := by
      simpa [Function.update_of_ne hk] using congrFun h k
    apply Prod.ext hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = P.1
    · subst k
      exact add_left_cancel (hv.trans ((congrArg (fun z => Q.2 + z) (agree Q.1 different)).trans hw.symm))
    · exact agree k hk
  simpa only [Fintype.card_prod, Fintype.card_coe, T] using Fintype.card_le_of_injective encode inj

def across (S : Finset (K × K)) := S.offDiag.filter (fun e => e.1.1 ≠ e.2.1)

private theorem weight_le_clashes (S : Finset (K × K)) (v : K → K) :
    weight S v ≤ ((across S).filter (fun e => height v e.1 = height v e.2)).card := by
  classical
  let part := fun y => (fiber S v y).offDiag
  have dis : (↑(univ : Finset K) : Set K).PairwiseDisjoint part := by
    intro u _ z _ huz
    apply disjoint_left.mpr
    intro e he hf
    exact huz (((mem_filter.mp (mem_offDiag.mp he).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp hf).1).2)
  have incl : univ.biUnion part ⊆ (across S).filter (fun e => height v e.1 = height v e.2) := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hy
    obtain ⟨p,ep⟩ := mem_filter.mp hp
    obtain ⟨q,eq⟩ := mem_filter.mp hq
    have equalRows := ep.trans eq.symm
    have different : e.1.1 ≠ e.2.1 := by
      intro ex
      unfold height at equalRows
      rw [ex] at equalRows
      exact ne (Prod.ext ex (add_right_cancel equalRows))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨p,q,ne⟩,different⟩, equalRows⟩
  have hc := card_le_card incl
  rw [card_biUnion dis] at hc
  simpa only [weight, part, offDiag_card, Nat.mul_sub, Nat.mul_one] using hc

/-- A vertical move with at most the average number of ordered row collisions. -/
theorem light_vertical (S : Finset (K × K)) :
    ∃ v : K → K, Fintype.card K * weight S v ≤ (across S).card := by
  classical
  let clash (v : K → K) (e : (K×K) × (K×K)) : Nat := if height v e.1 = height v e.2 then 1 else 0
  have pair (e) (he : e ∈ across S) :
      Fintype.card K * (∑ v : K → K, clash v e) ≤ Fintype.card (K→K) := by
    simpa only [clash, Finset.card_filter] using pair_bound e.1 e.2 (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have point (v : K → K) : weight S v ≤ ∑ e ∈ across S, clash v e := by
    simpa only [clash, Finset.card_filter] using weight_le_clashes S v
  have all : (∑ v : K → K, Fintype.card K * weight S v) ≤ (across S).card * Fintype.card (K→K) := calc
    _ ≤ ∑ v : K → K, Fintype.card K * (∑ e ∈ across S, clash v e) :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (point v))
    _ = ∑ e ∈ across S, Fintype.card K * (∑ v : K → K, clash v e) := by
      simp only [Finset.mul_sum]; rw [sum_comm]
    _ ≤ ∑ _e ∈ across S, Fintype.card (K→K) := sum_le_sum pair
    _ = _ := by simp
  by_contra! bad
  have gt : (∑ _v : K → K, (across S).card) < ∑ v : K→K, Fintype.card K * weight S v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun v _ => bad v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at gt
  rw [Nat.mul_comm (across S).card] at all
  exact (Nat.not_lt_of_ge all) (by simpa using gt)

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim

/-- Disjoint translates for a family with small sum of ordered within-row pairs. -/
theorem sparse_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (size : ∑ i ∈ s, (R i).card ≤ Fintype.card K)
    (light : 2 * (∑ i ∈ s, (R i).card*((R i).card-1)) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R s
  intro u incl i hi small
  let t := u.erase i
  have size' : (∑ j ∈ u, (R j).card) ≤ Fintype.card K :=
    (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega)).trans size
  have light' : 2*(∑ j ∈ u, (R j).card*((R j).card-1)) < Fintype.card K :=
    (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega))).trans_lt light
  have sz := u.sum_erase_add (fun j => (R j).card) hi
  have wt := u.sum_erase_add (fun j => (R j).card*((R j).card-1)) hi
  change (∑ j ∈ t, (R j).card) + _ = _ at sz
  change (∑ j ∈ t, (R j).card*((R j).card-1)) + _ = _ at wt
  change (∑ j ∈ t, (R i).card*(R j).card) < Fintype.card K
  by_cases smallrow : (R i).card ≤ 1
  · by_cases zero : (R i).card = 0
    · simp only [zero, zero_mul, Finset.sum_const_zero]
      omega
    · have one : (R i).card = 1 := by omega
      simp only [one, one_mul]
      omega
  · have individual (j) (hj : j ∈ t) :
        (R i).card*(R j).card ≤ 2*((R j).card*((R j).card-1)) := by
      have m := small j (Finset.mem_of_mem_erase hj)
      have v : (R i).card ≤ 2*((R j).card-1) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card] using
        Nat.mul_le_mul_right (R j).card v
    have total : (∑ j ∈ t, (R i).card*(R j).card) ≤ 2*(∑ j ∈ t, (R j).card*((R j).card-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum individual
    omega

/-- One vertical and one horizontal move put a sparse set in distinct columns. -/
theorem transversal_of_across (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(across S).card < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  obtain ⟨v,hv⟩ := light_vertical S
  have bound : 2*weight S v < Fintype.card K := by
    by_contra! nh
    have lower := Nat.mul_le_mul_left (Fintype.card K) nh
    have upper := Nat.mul_le_mul_left 2 hv
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card K) 2, Nat.mul_assoc] at lower
    omega
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have card (y : K) : (R y).card=(fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have total : ∑ y : K, (R y).card = S.card := by
    simp_rw [card]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  obtain ⟨h,hh⟩ := sparse_pack R univ (total.trans_le size) (by simpa only [card,weight] using bound)
  refine ⟨v,h,?_⟩
  intro P Q eq
  change P.val.1 + h (height v P.val) = Q.val.1 + h (height v Q.val) at eq
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq
    exact Subtype.ext (unique (add_right_cancel eq) same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (hh _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq).elim

theorem partial_transversal (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(S.card*(S.card-1)) < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  apply transversal_of_across S size
  have sub : (across S).card ≤ S.offDiag.card := card_le_card (filter_subset _ _)
  have exactCount : S.offDiag.card = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [exactCount] at sub
  exact (Nat.mul_le_mul_left 2 sub).trans_lt density

/-- The row-first Fin n coordinates of mo-271115, including every composite side. -/
theorem board {n : Nat} [NeZero n] (S : Finset (Fin n × Fin n)) (size : S.card ≤ n)
    (density : 2*(S.card*(S.card-1)) < n*n) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  let T := S.image Prod.swap
  have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨v,h,hh⟩ := partial_transversal T (by simpa only [card,Fintype.card_fin] using size)
    (by simpa only [card,Fintype.card_fin] using density)
  refine ⟨v,h,?_⟩
  intro P Q eq
  let swapCell (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
  have e : swapCell P = swapCell Q := hh (a₁:=swapCell P) (a₂:=swapCell Q) eq
  exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))


end ToroidalPartial

namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def doubles (l : K → ℕ) := univ.filter (fun y => l y=2)
private def emptyRows (l : K → ℕ) := univ.filter (fun y => l y=0)

private theorem counts (l : K → ℕ) (cap : ∀ y, l y ≤ 2) :
    (∑ y, l y) + (emptyRows l).card = Fintype.card K + (doubles l).card := by
  classical
  simp only [emptyRows,doubles,card_filter]
  rw [←sum_add_distrib,←card_univ,card_eq_sum_ones,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := cap y
  split <;> split <;> omega

private theorem source (E B : Finset K) (lt : B.card < E.card) (d : K) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩

private theorem choose_add (l : K → ℕ) (A : Finset K) (sm : A.card ≤ 2)
    (cap : ∀ y, l y ≤ 2) (room : (∑ y, l y)+A.card ≤ Fintype.card K)
    :
    ∃ v : K, let next (y : K) := l y + if y-v∈A then 1 else 0
      (∀ y, next y ≤ 2) ∧ ((doubles next).card≤(doubles l).card ∨
        (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧
         Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
  classical
  have eq := counts l cap
  by_cases zero : A.card=0
  · rw [card_eq_zero.mp zero]
    exact ⟨0,by simpa using cap⟩
  obtain ⟨a,b,sh⟩ : ∃ a b, A={a,b} := by
    by_cases one : A.card=1
    · obtain ⟨a,ha⟩ := card_eq_one.mp one
      exact ⟨a,a,by simpa using ha⟩
    · obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (by omega : A.card=2)
      exact ⟨a,b,hab⟩
  let d := b-a
  have more : (doubles l).card < (emptyRows l).card := by omega
  obtain ⟨x,hx,hz,limit⟩ : ∃ x, l x=0 ∧ l (x+d) ≤ 1 ∧
      (l (x+d)=0 ∨ (A.card=2 ∧ Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
    by_cases same : a=b
    · obtain ⟨x,he,_⟩ := source _ _ more d
      have h0 := (mem_filter.mp he).2
      exact ⟨x,h0,by simp [d,same,h0],Or.inl (by simp [d,same,h0])⟩
    by_cases early : Fintype.card K < 2*(emptyRows l).card
    · have lt : (emptyRows l)ᶜ.card < (emptyRows l).card := by rw [card_compl]; omega
      obtain ⟨x,he,h⟩ := source _ _ lt d
      have h0 := (mem_filter.mp (not_not.mp (fun hn => h (mem_compl.mpr hn)))).2
      exact ⟨x,(mem_filter.mp he).2,by omega,Or.inl h0⟩
    · obtain ⟨x,he,h⟩ := source _ _ more d
      have hz' : l (x+d) ≠ 2 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have := cap (x+d)
      exact ⟨x,(mem_filter.mp he).2,by omega, Or.inr ⟨by simp [sh,same],by omega⟩⟩
  let v := x-a
  let next (y : K) := l y + if y-v∈A then 1 else 0
  have hit (y : K) (hy : y-v∈A) : y=x ∨ y=x+d := by
    rw [sh,mem_insert,mem_singleton] at hy
    rcases hy with h|h
    · left; calc y = a+v := sub_eq_iff_eq_add.mp h
                 _ = x := by dsimp [v]; abel
    · right; calc y = b+v := sub_eq_iff_eq_add.mp h
                  _ = x+d := by dsimp [v,d]; abel
  have bound (y) : next y ≤ 2 := by
    dsimp [next]
    split
    · rename_i hy
      rcases hit y hy with h|h <;> subst y <;> omega
    · simpa using cap y
  have old {y} (hy : y∈doubles next) : y∈doubles l ∨ (y=x+d ∧ l (x+d)=1) := by
    have val := (mem_filter.mp hy).2
    change l y + (if y-v∈A then 1 else 0)=2 at val
    split at val
    · rename_i moved
      rcases hit y moved with rfl|rfl
      · omega
      · exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  refine ⟨v,bound,?_⟩
  change (doubles next).card≤(doubles l).card ∨
    (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧ _)
  rcases limit with no|⟨two,late⟩
  · have sub : doubles next ⊆ doubles l := fun _ hy => (old hy).resolve_right (by omega)
    exact Or.inl (card_le_card sub)
  · have sub : doubles next ⊆ insert (x+d) (doubles l) := by
      intro y hy; rcases old hy with h|⟨rfl,_⟩
      · exact mem_insert_of_mem h
      · exact mem_insert_self _ _
    exact Or.inr ⟨two,(card_le_card sub).trans (card_insert_le _ _),late⟩


variable {I : Type*} [DecidableEq I]

/-- Starting row coordinates of a column, translated by its chosen offset. -/
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)

theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (row R s v y).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [row,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp

theorem vertical_extension (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 2) :
    let B := (doubles (fun y => (row R s v₀ y).card)).card
    let M := ∑ i∈s, (R i).card
    ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪t) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪t, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪t, (R i).card) := by
  classical
  let B := (doubles (fun y => (row R s v₀ y).card)).card
  let M := ∑ i∈s, (R i).card
  have run : ∀ u ⊆ t, ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪u) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪u) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪u, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪u, (R i).card) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨v₀,by simp,by simpa using start,?_⟩
      simp [B,M]
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]; exact ⟨fun h => disjoint_left.mp disj h inc.1,fresh⟩
      obtain ⟨v,agree,cap,inv,delta⟩ := ih inc.2
      let l := fun y => (row R (s∪u) v y).card
      have suml : (∑ y, l y)=∑ j∈s∪u, (R j).card := row_sum _ _ _
      have key : s∪insert i u = insert i (s∪u) := by ext; simp [or_left_comm]
      have cardSum : (∑ j∈s∪insert i u, (R j).card)=(∑ j∈s∪u, (R j).card)+(R i).card := by
        rw [key,sum_insert hout,Nat.add_comm]
      have room' := (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans room
      rw [cardSum] at room'
      obtain ⟨z,good,next⟩ := choose_add l (R i) (small i inc.1) cap
        (by rwa [suml])
      let w := Function.update v i z
      have hrow (y : K) : (row R (s∪insert i u) w y).card =
          l y + (if y-z∈R i then 1 else 0) := by
        have old : (s∪u).filter (fun j => y-w j∈R j) = row R (s∪u) v y := by
          apply filter_congr
          intro j hj
          have ne : j≠i := fun e => hout (e ▸ hj)
          simp [w,Function.update_of_ne ne]
        change ((s∪insert i u).filter (fun j => y-w j∈R j)).card = _
        rw [key,filter_insert,old]
        by_cases hy : y-z∈R i
        · have ni : i∉row R (s∪u) v y := fun h => hout (mem_filter.mp h).1
          change (if y-w i∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y).card=_
          simp [w,hy,ni,l]
        · change (if y-w i∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y).card=_
          simp [w,hy,l]
      refine ⟨w,fun j hj => by
        have ne : j≠i := fun e => hout (mem_union_left _ (e ▸ hj))
        simpa [w,Function.update_of_ne ne] using agree j hj,
        fun y => by rw [hrow]; exact good y,?_⟩
      simp only [hrow,cardSum]
      simp only [suml] at next
      change ((doubles l).card ≤ B ∨ 4*(doubles l).card+_ ≤ _) at inv
      change 2*(doubles l).card+M ≤ _ at delta
      omega
  exact run t (by rfl)

private theorem extend (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 1) :
    ∃ v : I → K, (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
      4*(doubles (fun y => (row R (s∪t) v y).card)).card ≤ Fintype.card K := by
  have no : doubles (fun y => (row R s v₀ y).card) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have one := start y
    have err : (row R s v₀ y).card=2 := (mem_filter.mp hy).2
    omega
  obtain ⟨v,_,cap,h,_⟩ := vertical_extension R s t disj small room v₀
    (fun y => (start y).trans (by decide))
  rw [no,card_empty] at h
  exact ⟨v,cap,by omega⟩

private theorem pack_rows (R : K → Finset K) (cap : ∀ y, (R y).card ≤ 2)
    (small : 4*(doubles (fun y => (R y).card)).card ≤ Fintype.card K)
    (mass : (∑ y, (R y).card) ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i ∈ univ, ∀ j ∈ univ, i≠j →
      ∀ a∈R i, ∀ b∈R j, a+h i ≠ b+h j := by
  classical
  apply ToroidalPartial.ordered_pack
  intro s hs i hi low
  have m := (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)).trans mass
  have eq := s.sum_erase_add (fun j => (R j).card) hi
  have ci := cap i
  rcases (show (R i).card=0 ∨ (R i).card=1 ∨ (R i).card=2 by omega) with zero|one|two
  · simp [zero,Fintype.card_pos]
  · simp only [one,one_mul]; omega
  · have exactTwo (j) (hj : j∈s) : (R j).card=2 := by
      have := low j hj
      have := cap j
      omega
    have sub : s ⊆ doubles (fun y => (R y).card) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,exactTwo j hj⟩
    have count := card_le_card sub
    have eq4 : (∑ j∈s.erase i, (R i).card*(R j).card) = (s.erase i).card*4 := by
      calc
        _ = ∑ _j∈s.erase i, 4 := sum_congr rfl (fun j hj => by rw [two,exactTwo j (mem_of_mem_erase hj)])
        _ = _ := by simp
    have smaller := card_erase_lt_of_mem hi
    rw [eq4]; omega

/-- A vertical and a horizontal rotation suffice when all columns outside a
vertically disjoint family contain at most two marks. Coordinates are (row,column). -/
theorem families (R : K → Finset K) (large : Finset K)
    (light : ∀ i∉large, (R i).card ≤ 2) (mass : (∑ i, (R i).card) ≤ Fintype.card K)
    (v₀ : K → K) (start : ∀ y, (row R large v₀ y).card ≤ 1) :
    ∃ v h : K → K, ∀ a i b j : K, a∈R i → b∈R j →
      i+h (a+v i) = j+h (b+v j) → (a,i)=(b,j) := by
  classical
  have union : large∪largeᶜ = univ := sup_compl_eq_top
  obtain ⟨v,cap,small⟩ := extend R large largeᶜ disjoint_compl_right
    (fun i hi => light i (mem_compl.mp hi)) (by simpa only [union]) v₀ start
  rw [union] at cap small
  obtain ⟨h,separate⟩ := pack_rows (row R univ v) cap small (by rwa [row_sum])
  refine ⟨v,h,?_⟩
  intro a i b j ha hb eq
  have mem (r c : K) (hr : r∈R c) : c∈row R univ v (r+v c) := by simpa [row] using hr
  have same : a+v i=b+v j := by
    by_contra diff
    exact separate _ (mem_univ _) _ (mem_univ _) diff i (mem a i ha) j (mem b j hb) eq
  rw [same] at eq
  have ij := add_right_cancel eq
  subst j
  exact Prod.ext (add_right_cancel same) rfl

end ToroidalSmallColumns

namespace ToroidalSmallColumns
open Finset
variable {n : ℕ} [NeZero n]

/-- Original row indices of the marks in column i. -/
def column (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter (fun a => (a,i)∈S)

theorem column_sum (S : Finset (Fin n × Fin n)) :
    (∑ i, (column S i).card) = S.card := by
  classical
  simp only [column,card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp

theorem board (S : Finset (Fin n × Fin n)) (size : S.card=n) (large : Finset (Fin n))
    (light : ∀ i∉large, (column S i).card ≤ 2)
    (v₀ : Fin n → Fin n) (start : ∀ y, (row (column S) large v₀ y).card ≤ 1) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  classical
  obtain ⟨v,h,place⟩ := families (column S) large light
    (by simp [column_sum,size]) v₀ start
  let target (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective target := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ eq
    exact Subtype.ext (place a i b j (by simpa [column] using ha) (by simpa [column] using hb) eq)
  have surj := (Fintype.bijective_iff_injective_and_card target).mpr
    ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := surj.surjective j
  exact ⟨p,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩

/-- The exceptional column may contain arbitrarily many marks. -/
theorem one_large (S : Finset (Fin n × Fin n)) (size : S.card=n) (c : Fin n)
    (light : ∀ i, i≠c → (column S i).card ≤ 2) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  apply board S size {c} (by simpa using light) 0
  intro y
  exact (card_le_card (filter_subset _ _)).trans (by simp)

end ToroidalSmallColumns

namespace ToroidalSide35Empty

open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]

/-- Bound on empty rows after processing an ordered list of column sizes. -/
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e

theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))

/-- The empty rows in an initial set E after applying shifts to columns s. -/
noncomputable def emptyIn (R : I → Finset K) (E : Finset K) (s : Finset I) (v : I → K) : Finset K := by
  classical exact E.filter (fun y => ∀ i ∈ s, y-v i ∉ R i)

theorem one_step (E A : Finset K) :
    ∃ z : K, (E.filter (fun y => y-z∉A)).card ≤ E.card*(Fintype.card K-A.card)/(Fintype.card K) := by
  classical
  let f (z : K) := (E.filter (fun y => y-z∉A)).card
  have visit (y : K) : (∑ z : K, if y-z∉A then 1 else 0) = Fintype.card K-A.card := by
    change (∑ z : K, (fun x : K => if x∉A then (1:ℕ) else 0) ((Equiv.subLeft y) z)) = _
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∉A then (1:ℕ) else 0)]
    rw [← Finset.card_filter]
    have off : univ.filter (fun x : K => x∉A) = Aᶜ := by ext; simp
    rw [off,Finset.card_compl]
  have total : (∑ z : K, f z) = E.card*(Fintype.card K-A.card) := by
    simp only [f,card_filter]
    rw [Finset.sum_comm]
    simp_rw [visit]
    simp
  obtain ⟨z,_,hz⟩ := univ.exists_min_image f (univ_nonempty (α:=K))
  refine ⟨z,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  calc
    _ = ∑ _w : K, f z := by simp [f,Nat.mul_comm]
    _ ≤ ∑ w : K, f w := sum_le_sum (fun w hw => hz _ hw)
    _ = _ := total

/-- Process the actual column indices in the displayed order. No finiteness
assumption on the index type is needed. -/
theorem ordered (R : I → Finset K) (cols : List I) (nd : cols.Nodup) (E : Finset K) :
    ∃ v : I → K, (emptyIn R E cols.toFinset v).card ≤
      curve (Fintype.card K) E.card (cols.map (fun i => (R i).card)) := by
  classical
  induction cols generalizing E with
  | nil => exact ⟨fun _ => 0, by simp [emptyIn,curve]⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz⟩ := one_step E (R i)
    let E' := E.filter (fun y => y-z∉R i)
    obtain ⟨v,old⟩ := ih rest E'
    let w := Function.update v i z
    have keep (y : K) : (∀ j∈tail.toFinset, y-w j∉R j) ↔ (∀ j∈tail.toFinset, y-v j∉R j) := by
      constructor <;> intro F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
    have eq : emptyIn R E (i::tail).toFinset w = emptyIn R E' tail.toFinset v := by
      ext y
      simp only [emptyIn,E',mem_filter,List.toFinset_cons,Finset.forall_mem_insert,keep,
        show w i=z by simp [w],and_assoc]
    refine ⟨w,?_⟩
    rw [eq]
    exact old.trans (curve_mono (Fintype.card K) _ hz)

/-- A permutation of the size list lifts to a permutation of the corresponding
physical columns, even if different columns have the same size. -/
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R s v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun sizes xs => sizes = List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  obtain ⟨v,bound⟩ := ordered R cols (perm.nodup_iff.mpr s.nodup_toList) univ
  have same : cols.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  rw [same,card_univ] at bound
  have rows : emptyIn R univ s v = univ.filter (fun y => (row R s v y).card = 0) := by
    ext y
    simp [emptyIn,row,Finset.filter_eq_empty_iff]
  rw [rows] at bound
  exact ⟨v,ord ▸ bound⟩

/-- A list may omit empty columns. -/
theorem of_support_order [Fintype I] (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (support : ∀ i, (R i).Nonempty → i∈s)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R univ v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
  obtain ⟨v,bound⟩ := of_size_order R s sizes order
  have same (y : K) : row R univ v y = row R s v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hy => ⟨support i ⟨y-v i,hy⟩,hy⟩, And.right⟩
  exact ⟨v,by simpa only [same] using bound⟩

end ToroidalSide35Empty

namespace ToroidalSide51Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (51*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t : ℕ) : Prop := t ≤ 7 ∧ (p+2*t ≤ 17 ∨ (t=1 ∧ p=16) ∨ (t=2 ∧ p=14))
instance (p t : ℕ) : Decidable (permitted p t) := by unfold permitted; infer_instance

def terminal (u : State) : Bool :=
  decide (permitted (u.getD 2 0) (u.getD 3 0))

def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=4 → h.sum=a →
      (∀j<4,h.getD j 0 ≤ u.getD j 0) → score 3 a u h w ≤ 0 →
        h.getD 3 0=0 ∧ Wins rest (next 3 u h)

theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]

theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm

end ToroidalSide51Strong

namespace ToroidalSide51Packing.P17T0
private def words0 : List ℕ := [0x80be2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 17 (parts 4 0) words0=true := by decide +kernel
private def words1 : List ℕ := [0xbe2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 16 (parts 4 0) words1=true := by decide +kernel
private def words2 : List ℕ := [0x2bc2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 15 (parts 4 0) words2=true := by decide +kernel
private def words3 : List ℕ := [0x4ba2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 14 (parts 4 0) words3=true := by decide +kernel
private def words4 : List ℕ := [0x6b82]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 13 (parts 4 0) words4=true := by decide +kernel
private def words5 : List ℕ := [0x8b62]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 12 (parts 4 0) words5=true := by decide +kernel
private def words6 : List ℕ := [0xab42]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 11 (parts 4 0) words6=true := by decide +kernel
private def words7 : List ℕ := [0xcb22]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 10 (parts 4 0) words7=true := by decide +kernel
private def words8 : List ℕ := [0xeb02]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 9 (parts 4 0) words8=true := by decide +kernel
private def words9 : List ℕ := [0x406e2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 8 (parts 4 0) words9=true := by decide +kernel
private def words10 : List ℕ := [0x426c2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 7 (parts 4 0) words10=true := by decide +kernel
private def words11 : List ℕ := [0x446a2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 6 (parts 4 0) words11=true := by decide +kernel
private def words12 : List ℕ := [0x46682e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 5 (parts 4 0) words12=true := by decide +kernel
private def words13 : List ℕ := [0x66482e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 4 (parts 4 0) words13=true := by decide +kernel
private def words14 : List ℕ := [0x644a2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 3 (parts 4 0) words14=true := by decide +kernel
private def words15 : List ℕ := [0x624c2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 2 (parts 4 0) words15=true := by decide +kernel
private def words16 : List ℕ := [0x804e2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 1 (parts 4 0) words16=true := by decide +kernel
private def words17 : List ℕ := [0x4e2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked17 : readBlock 17 0 (parts 4 0) words17=true := by decide +kernel
theorem coverage : Coverage 17 0 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 17 (parts 4 0) words0 checked0
  · exact block_sound 1 16 (parts 4 0) words1 checked1
  · exact block_sound 2 15 (parts 4 0) words2 checked2
  · exact block_sound 3 14 (parts 4 0) words3 checked3
  · exact block_sound 4 13 (parts 4 0) words4 checked4
  · exact block_sound 5 12 (parts 4 0) words5 checked5
  · exact block_sound 6 11 (parts 4 0) words6 checked6
  · exact block_sound 7 10 (parts 4 0) words7 checked7
  · exact block_sound 8 9 (parts 4 0) words8 checked8
  · exact block_sound 9 8 (parts 4 0) words9 checked9
  · exact block_sound 10 7 (parts 4 0) words10 checked10
  · exact block_sound 11 6 (parts 4 0) words11 checked11
  · exact block_sound 12 5 (parts 4 0) words12 checked12
  · exact block_sound 13 4 (parts 4 0) words13 checked13
  · exact block_sound 14 3 (parts 4 0) words14 checked14
  · exact block_sound 15 2 (parts 4 0) words15 checked15
  · exact block_sound 16 1 (parts 4 0) words16 checked16
  · exact block_sound 17 0 (parts 4 0) words17 checked17
end ToroidalSide51Packing.P17T0

namespace ToroidalSide51Packing.P15T1
private def words0 : List ℕ := [0x8de0ae3,0x180bc2,0x120bc2,0xc0bc2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 15 (parts 4 1) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8be0ae4,0x180ba3,0x120ba3,0xc0ba3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 14 (parts 4 1) words1=true := by decide +kernel
private def words2 : List ℕ := [0x289e0ae4,0x380b83,0x320b83,0xc002b83]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 13 (parts 4 1) words2=true := by decide +kernel
private def words3 : List ℕ := [0x487e0ae4,0x580b63,0x520b63,0xc002b64]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 12 (parts 4 1) words3=true := by decide +kernel
private def words4 : List ℕ := [0x685e0ae4,0x780b43,0x720b43,0x2c002b44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 11 (parts 4 1) words4=true := by decide +kernel
private def words5 : List ℕ := [0x883e0ae4,0x980b23,0x920b23,0x8c0b23]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 10 (parts 4 1) words5=true := by decide +kernel
private def words6 : List ℕ := [0x88001e0ae5,0xb80b03,0xb20b03,0xac0b03]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 9 (parts 4 1) words6=true := by decide +kernel
private def words7 : List ℕ := [0xde0ae3,0xd80ae3,0xd20ae3,0x200ac0ae4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 8 (parts 4 1) words7=true := by decide +kernel
private def words8 : List ℕ := [0x6de02e3,0x63c0682e4,0x6320682e4,0x6300682e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 7 (parts 4 1) words8=true := by decide +kernel
private def words9 : List ℕ := [0x406be02e4,0x6001c0682e5,0x604120682e5,0x600100682e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 6 (parts 4 1) words9=true := by decide +kernel
private def words10 : List ℕ := [0x4269e02e4,0x3c0682e4,0x4320682e4,0xc042682e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 5 (parts 4 1) words10=true := by decide +kernel
private def words11 : List ℕ := [0x4467e02e4,0x41c002662e5,0x12042662e5,0xc044662e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 4 (parts 4 1) words11=true := by decide +kernel
private def words12 : List ℕ := [0x6447e02e4,0x65c0462e4,0x612062462e5,0xc064462e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 3 (parts 4 1) words12=true := by decide +kernel
private def words13 : List ℕ := [0x6249e02e4,0x6380482e4,0x12062482e4,0xc062482e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 2 (parts 4 1) words13=true := by decide +kernel
private def words14 : List ℕ := [0x604be02e4,0x61804a2e4,0x61204a2e4,0x60c04a2e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 1 (parts 4 1) words14=true := by decide +kernel
private def words15 : List ℕ := [0x4de02e3,0x1804c2e3,0x1204c2e3,0xc04c2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 0 (parts 4 1) words15=true := by decide +kernel
theorem coverage : Coverage 15 1 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 15 (parts 4 1) words0 checked0
  · exact block_sound 1 14 (parts 4 1) words1 checked1
  · exact block_sound 2 13 (parts 4 1) words2 checked2
  · exact block_sound 3 12 (parts 4 1) words3 checked3
  · exact block_sound 4 11 (parts 4 1) words4 checked4
  · exact block_sound 5 10 (parts 4 1) words5 checked5
  · exact block_sound 6 9 (parts 4 1) words6 checked6
  · exact block_sound 7 8 (parts 4 1) words7 checked7
  · exact block_sound 8 7 (parts 4 1) words8 checked8
  · exact block_sound 9 6 (parts 4 1) words9 checked9
  · exact block_sound 10 5 (parts 4 1) words10 checked10
  · exact block_sound 11 4 (parts 4 1) words11 checked11
  · exact block_sound 12 3 (parts 4 1) words12 checked12
  · exact block_sound 13 2 (parts 4 1) words13 checked13
  · exact block_sound 14 1 (parts 4 1) words14 checked14
  · exact block_sound 15 0 (parts 4 1) words15 checked15
end ToroidalSide51Packing.P15T1

namespace ToroidalSide51Packing.P13T2
private def words0 : List ℕ := [0x8be2ac3,0x6981e0ae4,0x182b82,0x8921e0ae4,0x698140ae4,0x122b82,0xc086a5e0aa5,0xc180b83,0xc120b83,0xc2b82]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 13 (parts 4 2) words0=true := by decide +kernel
private def words1 : List ℕ := [0x89e2ac4,0x838063e0ae6,0x182b63,0x632083e0ae6,0x18120b64,0x122b63,0xc087e0ae5,0xc180b64,0xc120b64,0xc2b63]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 12 (parts 4 2) words1=true := by decide +kernel
private def words2 : List ℕ := [0x287e2ac4,0x2818063e0ae6,0x382b43,0x2612083e0ae6,0x38120b44,0x322b43,0x2c085e0ae5,0x2c180b44,0x2c120b44,0x2c2b43]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 11 (parts 4 2) words2=true := by decide +kernel
private def words3 : List ℕ := [0x485e2ac4,0x58063e0ae5,0x582b23,0x52083e0ae5,0x58120b24,0x522b23,0x4c083e0ae5,0x580c0b24,0x520c0b24,0x4c2b23]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 10 (parts 4 2) words3=true := by decide +kernel
private def words4 : List ℕ := [0x683e2ac4,0x4600181e0ae6,0x782b03,0x4800121e0ae6,0x78120b04,0x722b03,0x680c1e0ae5,0x780c0b04,0x720c0b04,0x2804020c2ae6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 9 (parts 4 2) words4=true := by decide +kernel
private def words5 : List ℕ := [0x68001e2ac5,0x981e0ae4,0x982ae3,0x921e0ae4,0x98120ae4,0x922ae3,0x8c1e0ae4,0x400780c0ae5,0x200720c0ae5,0x402004c2ae5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 8 (parts 4 2) words5=true := by decide +kernel
private def words6 : List ℕ := [0xbe2ac3,0x400781e000ac6,0x400982ac4,0x200721e000ac6,0x381204222ac6,0x200922ac4,0x402004c1e000ac7,0x2c1804222ac6,0x2c1204222ac6,0x402204c2ac5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 7 (parts 4 2) words6=true := by decide +kernel
private def words7 : List ℕ := [0x6be22c3,0x63c067e02c5,0x63c2662c4,0x632067e02c5,0x63c120662c5,0x6322662c4,0x630067e02c5,0x63c0c0662c5,0x632100662c5,0x60c100682c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 6 (parts 4 2) words7=true := by decide +kernel
private def words8 : List ℕ := [0x4069e22c4,0x61c067e02e5,0x61c2662e4,0x612067e02e5,0x61c120662e5,0x6122662e4,0x610067e02e5,0x61c0c0662e5,0x612100662e5,0xc100682e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 5 (parts 4 2) words8=true := by decide +kernel
private def words9 : List ℕ := [0x4267e22c4,0x1c067e02e5,0x1c2662e4,0x412067e02e5,0x41c120662e5,0x4122662e4,0x10067e02e5,0x41c0c0662e5,0x12100662e5,0x40c100662e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 4 (parts 4 2) words9=true := by decide +kernel
private def words10 : List ℕ := [0x6445e22c4,0x1c00265e02e5,0x3c2642e4,0x1204265e02e5,0x43c120642e5,0x4322642e4,0xc04265e02e5,0x101c002642e5,0xc12042642e5,0x302642e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 3 (parts 4 2) words10=true := by decide +kernel
private def words11 : List ℕ := [0x6247e22c4,0x63c045e02e5,0x63c2442e4,0x1206245e02e5,0x63c120442e5,0x6322442e4,0xc06245e02e5,0x63c0c0442e5,0xc12062442e5,0x62c2442e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 2 (parts 4 2) words11=true := by decide +kernel
private def words12 : List ℕ := [0x6049e22c4,0x61c007e02e5,0x61c2062e4,0x612047e02e5,0x6121c0462e5,0x6122462e4,0x60c047e02e5,0x60c1c0462e5,0x6120c0462e5,0x60c2462e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 1 (parts 4 2) words12=true := by decide +kernel
private def words13 : List ℕ := [0x4be22c3,0x1c009e02e4,0x1c2082e3,0x12049e02e4,0x12180482e4,0x122482e3,0xc049e02e4,0xc180482e4,0x120c0482e4,0xc2482e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 0 (parts 4 2) words13=true := by decide +kernel
theorem coverage : Coverage 13 2 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 13 (parts 4 2) words0 checked0
  · exact block_sound 1 12 (parts 4 2) words1 checked1
  · exact block_sound 2 11 (parts 4 2) words2 checked2
  · exact block_sound 3 10 (parts 4 2) words3 checked3
  · exact block_sound 4 9 (parts 4 2) words4 checked4
  · exact block_sound 5 8 (parts 4 2) words5 checked5
  · exact block_sound 6 7 (parts 4 2) words6 checked6
  · exact block_sound 7 6 (parts 4 2) words7 checked7
  · exact block_sound 8 5 (parts 4 2) words8 checked8
  · exact block_sound 9 4 (parts 4 2) words9 checked9
  · exact block_sound 10 3 (parts 4 2) words10 checked10
  · exact block_sound 11 2 (parts 4 2) words11 checked11
  · exact block_sound 12 1 (parts 4 2) words12 checked12
  · exact block_sound 13 0 (parts 4 2) words13 checked13
end ToroidalSide51Packing.P13T2

namespace ToroidalSide51Packing.P11T3
private def words0 : List ℕ := [0x89e4aa3,0x6781e2ac4,0x6583e0ae4,0x6184b23,0x8721e2ac4,0x89c1e140aa5,0x658340ae4,0x8523e0ae4,0x65812140ae5,0x8124b23,0xc084a5e2a85,0x82c065e1c0aa6,0xc182b43,0x62c085e140aa6,0xc18120b44,0xc122b43,0xc282a5e0aa5,0xc380b43,0xc320b43,0xc4b42]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 11 (parts 4 3) words0=true := by decide +kernel
private def words1 : List ℕ := [0x87e4aa4,0x6581e2ac5,0x6383e0ae5,0x184b23,0x8521e2ac5,0x838121e0ae6,0x618320b05,0x8323e0ae5,0x812380b05,0x124b23,0xc085e2ac5,0xc18063e0ae6,0xc182b24,0xc12083e0ae6,0xc18120b25,0xc122b24,0xc080a5e0c0aa7,0xc180c0b25,0xc120c0b25,0xc400b23]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 10 (parts 4 3) words1=true := by decide +kernel
private def words2 : List ℕ := [0x285e4aa4,0x26381e2ac5,0x600183e0ae6,0x384b03,0x28321e2ac5,0x2818121e0ae6,0x38320b04,0x800123e0ae6,0x32380b04,0x324b03,0x2c083e2ac5,0x260c181e0ae6,0x2c182b04,0x280c121e0ae6,0x2c18120b05,0x2c122b04,0x40c283e020ac6,0xc08020c1c0ae7,0xc08040c140ae7,0xc4804020ae5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 9 (parts 4 3) words2=true := by decide +kernel
private def words3 : List ℕ := [0x483e4aa4,0x2600181e2ac6,0x583e0ae4,0x584ae3,0x2800121e2ac6,0x58121e0ae5,0x52182ae4,0x523e0ae4,0x58122ae4,0x524ae3,0x480c1e2ac5,0x4c181e0ae5,0x4002c182ae5,0x4c121e0ae5,0x2c1802120ae6,0x2002c122ae5,0xc08040c1e020ac8,0x40c18020c0ae7,0xc1204020c0ae7,0x4020c400ae5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 8 (parts 4 3) words3=true := by decide +kernel
private def words4 : List ℕ := [0x48001e4aa5,0x781e2ac4,0x583e020ac5,0x400584ac4,0x721e2ac4,0x58121e020ac6,0x40052182ac5,0x523e020ac5,0x20058122ac5,0x200524ac4,0x6c1e2ac4,0x40c18021e000ac8,0x2c04382ac5,0xc1204021e000ac8,0xc181204222ac6,0x2c02322ac5,0x4002c3e020ac6,0xc3804222ac5,0xc3204222ac5,0x4222c4ac4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 7 (parts 4 3) words4=true := by decide +kernel
private def words5 : List ℕ := [0x9e4aa3,0x981e2aa4,0x583e022aa5,0x24584aa4,0x921e2aa4,0x521c1e022aa6,0x321c224aa5,0x523e022aa5,0x321c12024aa6,0x22524aa4,0x2006c1e2aa5,0xc18043e022aa7,0x2c1c224aa5,0xc12043e022aa7,0xc181204224aa6,0x2c12224aa5,0x42c3e022aa6,0xc3804224aa5,0xc120c04224aa6,0x4224c4aa4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 6 (parts 4 3) words5=true := by decide +kernel
private def words6 : List ℕ := [0x69e42a3,0x63c065e22a5,0x65c3e0622a5,0x1c4a82a3,0x632065e22a5,0x65c121e0622a6,0x121c2a82a4,0x6523e0622a5,0x121c120a82a5,0x124a82a3,0x630065e22a5,0x65c101e0622a6,0xc1c2a82a4,0x652101e0622a6,0x121c0c0a82a5,0xc122a82a4,0x6503e0622a5,0x1c0c2a82a4,0x12100c0a82a5,0xc4a82a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 5 (parts 4 3) words6=true := by decide +kernel
private def words7 : List ℕ := [0x4067e42a4,0x61c065e22c5,0x61c265e02c5,0x67c42c3,0x612065e22c5,0x61c12065e02c6,0x61c320642c5,0x612265e02c5,0x6123c0642c5,0x67242c3,0x610065e22c5,0x61c0c065e02c6,0x60c1c2642c5,0x61210065e02c6,0x6121c100642c6,0x610122642c5,0xc10067e02c5,0x61c0c2642c5,0x612102642c5,0x67042c3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 4 (parts 4 3) words7=true := by decide +kernel
private def words8 : List ℕ := [0x4265e42a4,0x1c065e22c5,0x1c265e02e4,0x65c42e3,0x412065e22c5,0x1c12065e02e5,0x1c320642e4,0x12265e02e4,0x123c0642e4,0x65242e3,0x10065e22c5,0x1c0c065e02e5,0xc1c2642e4,0x1210065e02e5,0x121c100642e5,0x10122642e4,0xc10065e02e5,0x1c0c2642e4,0x12102642e4,0x65042e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 3 (parts 4 3) words8=true := by decide +kernel
private def words9 : List ℕ := [0x6245e42a4,0x63c043e22c5,0x63c3e02e5,0x63c42e4,0x1206243e22c5,0x41c12063e02e6,0x12063c22e5,0x406323e02e5,0x41c063222e5,0x4063242e4,0xc06243e22c5,0x1c10063e02e6,0x40c063c22e5,0x1210063e02e6,0x1c12100622e6,0x10063222e5,0x6303e02e5,0x63c1022e5,0x12063022e5,0x63042e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 2 (parts 4 3) words9=true := by decide +kernel
private def words10 : List ℕ := [0x6047e42a4,0x61c005e22c5,0x6003c3e02e5,0x6003c42e4,0x612045e22c5,0x61c12043e02e6,0x612003c22e5,0x604323e02e5,0x61c043222e5,0x6043242e4,0x60c045e22c5,0x61c0c043e02e6,0x610003c22e5,0x6120c043e02e6,0x61c120c0422e6,0x60c043222e5,0x600303e02e5,0x61c003022e5,0x612003022e5,0x6003042e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 1 (parts 4 3) words10=true := by decide +kernel
private def words11 : List ℕ := [0x49e42a3,0x1c007e22c4,0x1c205e02e4,0x5c42e3,0x12047e22c4,0x121c045e02e5,0x121c2442e4,0x12245e02e4,0x121c120442e5,0x45242e3,0xc047e22c4,0xc1c045e02e5,0xc1c2442e4,0x120c045e02e5,0x121c0c0442e5,0xc122442e4,0xc245e02e4,0xc1c0c0442e5,0xc120c0442e5,0x5042e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 0 (parts 4 3) words11=true := by decide +kernel
theorem coverage : Coverage 11 3 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 11 (parts 4 3) words0 checked0
  · exact block_sound 1 10 (parts 4 3) words1 checked1
  · exact block_sound 2 9 (parts 4 3) words2 checked2
  · exact block_sound 3 8 (parts 4 3) words3 checked3
  · exact block_sound 4 7 (parts 4 3) words4 checked4
  · exact block_sound 5 6 (parts 4 3) words5 checked5
  · exact block_sound 6 5 (parts 4 3) words6 checked6
  · exact block_sound 7 4 (parts 4 3) words7 checked7
  · exact block_sound 8 3 (parts 4 3) words8 checked8
  · exact block_sound 9 2 (parts 4 3) words9 checked9
  · exact block_sound 10 1 (parts 4 3) words10 checked10
  · exact block_sound 11 0 (parts 4 3) words11 checked11
end ToroidalSide51Packing.P11T3

namespace ToroidalSide51Packing.P9T4
private def words0 : List ℕ := [0x87e6a83,0x6581e4aa4,0x6383e2ac4,0x6385e0ac4,0x6386ac3,0x8521e4aa4,0x678141e2a85,0x6583e140aa5,0x6383c140ac5,0x8323e2ac4,0x8521c1e140aa6,0x6581c142aa5,0x8325e0ac4,0x8323c140ac5,0x8326ac3,0xc082a5e4a65,0xc06180a5e2a86,0xc182a5e0aa5,0x8580c1c2aa5,0xc08120a5e2a86,0x64c181e140aa6,0x60c18340ae5,0xc122a5e0aa5,0x80c123c0ae5,0x6520c142aa5,0xc280a5e2a85,0xc380a5e0aa5,0x84c3c2aa4,0xc320a5e0aa5,0xc380a540aa5,0x64c342aa4,0xc481e0ae4,0xc580b03,0xc520b03,0xa10084c4a85]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 9 (parts 4 4) words0=true := by decide +kernel
private def words1 : List ℕ := [0x85e6a84,0x6381e4aa5,0x6183e2ac5,0x6185e0ac5,0x185c0ae4,0x8321e4aa5,0x838121e2aa6,0x6383e140aa6,0x6183c140ac6,0x8123e2ac5,0x8321c1e140aa7,0x6381c142aa6,0x8125e0ac5,0x8123c140ac6,0x12540ae4,0xc083e4aa5,0x60c181e2ac6,0xc183e0ae5,0xc183c0ae5,0x80c121e2ac6,0xc18121e0ae6,0x40c18340ae5,0xc123e0ae5,0xc1812140ae6,0xc12340ae5,0xc2a5e2a85,0x2080c261e1c0aa7,0xc38021c0ae5,0x4060c281e140aa7,0x40c38140ae5,0xc3204140ae5,0xc461e020ac5,0x40c580ae4,0x20c520ae4,0x210084c4a85]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 8 (parts 4 4) words1=true := by decide +kernel
private def words2 : List ℕ := [0x283e6a84,0x600181e4aa6,0x383e2ac4,0x185e040ac5,0x4386ac3,0x800121e4aa6,0x2818121e2aa6,0x818321e042aa6,0x383c140ac5,0x323e2ac4,0x612381e022aa6,0x600181c142aa7,0x125e020ac5,0x323c140ac5,0x2326ac3,0x280c1e4aa5,0x2c181e2ac5,0x40c183e020ac6,0xc183c022ac5,0x2c121e2ac5,0xc18121e020ac7,0xc12181c022ac6,0xc123e020ac6,0xc123c022ac5,0xc1234042ac5,0xc2804021e2aa6,0x40c381e020ac6,0xc381c022ac5,0xc32041e020ac6,0xc321c022ac5,0xc3214042ac5,0x40c5e020ac5,0xc5c022ac4,0xc52022ac4,0x1002282c4a85]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 7 (parts 4 4) words2=true := by decide +kernel
private def words3 : List ℕ := [0x28001e6a85,0x581e4aa4,0x583e2aa4,0x185e042aa5,0x4586aa3,0x521e4aa4,0x58121e2aa5,0x18341e042aa6,0x1854044aa4,0x523e2aa4,0x123c1e022aa6,0x581c142aa5,0x125e022aa5,0x125c024aa4,0x2526aa3,0x4c1e4aa4,0x4002c181e2aa6,0x40c183e022aa6,0xc181c224aa5,0x2002c121e2aa6,0xc121c1e022aa7,0xc121c224aa5,0xc123e022aa6,0xc121c12024aa6,0xc1214244aa5,0x4020c3e2aa6,0xc3c1e022aa6,0xc3c224aa4,0x40c321e022aa6,0xc3c12024aa5,0xc34244aa4,0x40c5e022aa5,0xc5c024aa4,0xc52024aa4,0x40602040e0c4a87]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 6 (parts 4 4) words3=true := by decide +kernel
private def words4 : List ℕ := [0x7e6a83,0x781e4a84,0x383e242a85,0x185e044a85,0x4786a83,0x721e4a84,0x321c1e222a86,0x121c3e024a86,0x1854046a84,0x323e222a85,0x123c1e024a86,0x123c226a84,0x125e024a85,0x125c026a84,0x2726a83,0x2004c1e4a85,0xc18043e222a86,0xc1c3e024a86,0xc1c426a84,0xc12043e222a86,0xc121c1e024a87,0xc121c226a85,0x40c123e024a86,0x123c10026a85,0x1250026a84,0x42c3e222a85,0x40c1c0c1e024a87,0xc3c226a84,0x40c321e024a86,0xc121c10026a86,0xc1230026a85,0x40c5e024a85,0xc3c10026a85,0xc12100c026a86,0x100c426a84]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 5 (parts 4 4) words4=true := by decide +kernel
private def words5 : List ℕ := [0x67e6283,0x63c063e4285,0x61c2a5e2285,0x61c5e0a4285,0x67c6283,0x632063e4285,0x61c120a5e2286,0x6121c3e0a4286,0x121c4a6284,0x6122a5e2285,0x6121c121e0a4287,0x123c2a6284,0x6125e0a4285,0x123c120a6285,0x6726283,0x630063e4285,0x61c0c0a5e2286,0x60c1c3e0a4286,0xc1c4a6284,0x6120c0a5e2286,0x61c120c1e0a4287,0xc121c2a6285,0x60c123e0a4286,0xc1c122a6285,0x124c0a6284,0x60c10065e2286,0x61c0c3e0a4286,0xc3c2a6284,0x612100c1e0a4287,0xc121c100a6286,0x12300c0a6285,0x60c5e0a4285,0xc3c100a6285,0x10120c2a6285,0x100c4a6284]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 4 (parts 4 4) words5=true := by decide +kernel
private def words6 : List ℕ := [0x4065e6284,0x61c063e42a5,0x65c3e22a4,0x61c5e0622a5,0x65c62a3,0x612063e42a5,0x61c12063e22a6,0x61c321e0622a6,0x612083c42a5,0x6523e22a4,0x6123c1e0622a6,0x123c2a42a4,0x6125e0622a5,0x61c0a3242a5,0x65262a3,0x610063e42a5,0x61c0c063e22a6,0x60c1c3e0622a6,0x60c063c42a5,0x61210063e22a6,0x6121c101e0622a7,0xc121c2a42a5,0x610123e0622a6,0xc1c122a42a5,0x610063242a5,0xc10065e22a5,0x61c0c3e0622a6,0x1c2c2a42a4,0x612103e0622a6,0x1c120c2a42a5,0x12302a42a4,0x60c103e0622a6,0x618063042a5,0x12085042a4,0xc065042a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 3 (parts 4 4) words6=true := by decide +kernel
private def words7 : List ℕ := [0x6243e6284,0x1c063e42a5,0x63c3e22c4,0x63c5e02c4,0x63c62c3,0x412063e42a5,0x1c12063e22c5,0x6321c3e02c5,0x6321c42c4,0x6323e22c4,0x63c123e02c5,0x63c3222c4,0x6325e02c4,0x63c1242c4,0x63262c3,0x10063e42a5,0x1c0c063e22c5,0xc063c3e02c5,0xc063c42c4,0x1210063e22c5,0x121c10063e02c6,0x6320c1c22c5,0x1006323e02c5,0x63c101222c5,0x10063242c4,0x6303e22c4,0x63c103e02c5,0x63c3022c4,0x1206303e02c5,0x121c083022c5,0x6323022c4,0x6305e02c4,0x6381042c4,0x12063042c4,0xc063042c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 2 (parts 4 4) words7=true := by decide +kernel
private def words8 : List ℕ := [0x6045e6284,0x61c003e42a5,0x6001c3e22c5,0x61c5e02e4,0x61c62e3,0x612043e42a5,0x6041c121e22c6,0x6121c3e02e5,0x6121c42e4,0x604123e22c5,0x61c123e02e5,0x61c3222e4,0x6125e02e4,0x61c1242e4,0x61262e3,0x60c043e42a5,0x6001c101e22c6,0x60c1c3e02e5,0x60c1c42e4,0x60012101e22c6,0x61c12101e02e6,0x6120c1c22e5,0x610123e02e5,0x61c101222e5,0x6101242e4,0x600103e22c5,0x61c103e02e5,0x61c3022e4,0x612103e02e5,0x61c121022e5,0x6123022e4,0x6105e02e4,0x6181042e4,0x6121042e4,0x60c1042e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 1 (parts 4 4) words8=true := by decide +kernel
private def words9 : List ℕ := [0x47e6283,0x1c005e42a4,0x3c3e22c4,0x1c5e02e4,0x1c62e3,0x12045e42a4,0x121c043e22c5,0x121c3e02e5,0x121c42e4,0x4323e22c4,0x41c123e02e5,0x41c3222e4,0x4125e02e4,0x41c1242e4,0x41262e3,0xc045e42a4,0xc1c043e22c5,0x40c1c3e02e5,0x40c1c42e4,0x120c043e22c5,0x1c12101e02e6,0x4120c1c22e5,0x10123e02e5,0x1c101222e5,0x4101242e4,0x303e22c4,0x1c103e02e5,0x1c3022e4,0x12103e02e5,0x1c121022e5,0x123022e4,0x105e02e4,0x181042e4,0x121042e4,0xc1042e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 0 (parts 4 4) words9=true := by decide +kernel
theorem coverage : Coverage 9 4 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 9 (parts 4 4) words0 checked0
  · exact block_sound 1 8 (parts 4 4) words1 checked1
  · exact block_sound 2 7 (parts 4 4) words2 checked2
  · exact block_sound 3 6 (parts 4 4) words3 checked3
  · exact block_sound 4 5 (parts 4 4) words4 checked4
  · exact block_sound 5 4 (parts 4 4) words5 checked5
  · exact block_sound 6 3 (parts 4 4) words6 checked6
  · exact block_sound 7 2 (parts 4 4) words7 checked7
  · exact block_sound 8 1 (parts 4 4) words8 checked8
  · exact block_sound 9 0 (parts 4 4) words9 checked9
end ToroidalSide51Packing.P9T4

namespace ToroidalSide51Packing.P7T5
private def words0 : List ℕ := [0xade82,0x6580a7e64,0x6583e4a64,0x6383e3a0a85,0x8383e1c2a85,0x6da82,0x8520a7e64,0x8581e560a65,0x6383e360a85,0x838141e1c2a86,0x838141c4a85,0x8523e4a64,0x838121e360a86,0x6383e14160a86,0x8343c4a84,0x8323e360a85,0x6321c1e142a86,0x63c344a84,0x6323e142a85,0x6321c144a85,0x8d682,0xc0ade63,0xc180a5e4a65,0x6381c1e2e0a86,0x82c181e1c2a86,0x8380e1c4a85,0xc120a5e4a65,0x62c18141e2a86,0x82c141e1c2a86,0xc18140a1c2aa6,0x6323e2e0a85,0x62c1c1e142a86,0x60c181c142aa6,0x62c121e142a86,0xc121c0a142aa6,0x63210144a85,0xc2a5e4a64,0xc063c1e2e0a86,0x82c3e1c2a85,0x82c3c4a84,0x62c121e2e0a86,0x838121e100e0a87,0xc340a1c2aa5,0x62c3e142a85,0xc3c0a142aa5,0x62c344a84,0xc5e2ac3,0xa0c5e1c0aa5,0xa0c5c2aa4,0xa0c5e140aa5,0xc5c140ac4,0xa0c542aa4,0xc283e100e0a86,0xc5c0a2e0a85,0xc520a2e0a85,0x100c482e0a85]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 7 (parts 4 5) words0=true := by decide +kernel
private def words1 : List ℕ := [0xabe83,0x6380a7e65,0x60a183e4a66,0x8183c1e2a86,0x8183e1c2a86,0x185c2aa4,0x8320a7e65,0x8381e560a66,0x6183e360a86,0x818141e1c2a87,0x80018141c4a86,0x80a123e4a66,0x818121e360a87,0x8183e12160a87,0x800143c4a85,0x812341e2a86,0x6121c1e142a87,0x6001c344a85,0x6123e142a86,0x600121c144a86,0x12542aa4,0x80c1e6a85,0xc181e4aa5,0xc180a1c1e2a87,0x2080c181e1c2a87,0x800180e1c4a86,0xc121e4aa5,0x4060c18141e2a87,0xc181c1e140aa7,0xc18141c2aa6,0xc120a141e2a87,0xc121c1e140aa7,0x40c181c142aa6,0x4060c121e142a87,0xc121c142aa6,0x6001210144a86,0x40a080c3e4a66,0x20a0c3c1e2a86,0x2080c3e1c2a86,0x8020c3c4a85,0x40a0c341e2a86,0x818121e100e0a88,0x20c341c2aa5,0x4060c3e142a86,0x40c3c142aa5,0x6040c344a85,0x20c5e2aa4,0x20c5e1c0aa5,0x20c5c2aa4,0x40c5e140aa5,0x20c5c140aa5,0x40c542aa4,0x80c3e100e0a87,0x60c1802100e0c0a88,0x80c1204100e0c0a88,0xa0c40100e0a86]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 6 (parts 4 5) words1=true := by decide +kernel
private def words2 : List ℕ := [0x2a9e83,0x804180a7e66,0x804383e4a65,0x383c1e2a85,0x383e1c2a85,0x269a83,0x602120a7e66,0x800181e560a67,0x383e360a85,0x38141e1c2a86,0x38141c4a85,0x602323e4a65,0x38121e360a86,0x383e12160a86,0x343c4a84,0x32341e2a85,0x321c1e142a86,0x3c344a84,0x323e142a85,0x321c144a85,0x289683,0x2c1e6a84,0x40c181e4a86,0x20c181c1e2a87,0xc18023e1c2a86,0x410186a85,0x20c121e4a86,0xc121c1e222a86,0xc12023e1c2a86,0x2340c1c4a85,0x40c12141e2a87,0xc18043e142a86,0x2c1c342a85,0xc12043e142a86,0x43c0c144a85,0x20e126a85,0x4020c3e4a85,0xc3c1e222a85,0x22c3e1c2a85,0x22c3c4a84,0xc341e242a85,0x38121e100e0a87,0x2c120e1c2a86,0x42c3e142a85,0x2c1810142a86,0x42c344a84,0xc5e222a84,0xc5c1e022a85,0x22c5c2a84,0xc541e042a85,0xc321c10022a86,0x42c542a84,0x2c3e100e0a86,0xc5810022a85,0xc5210022a85,0x402100e0c4a86]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 5 (parts 4 5) words2=true := by decide +kernel
private def words3 : List ℕ := [0x4a7e83,0x580a7e64,0x4383e4a65,0x185e244a64,0x6000a5e003a66,0x467a83,0x520a7e64,0x581e560a65,0x541e3c2a65,0x38141e041c2a67,0x52067a64,0x2323e4a65,0x5c1e342a65,0x3c3e02142a66,0x543c4a64,0x125e224a64,0x321c1e02142a67,0x5c344a64,0x8000a5e003666,0x58087664,0x487683,0x2002c0a7e65,0x20c18043e4a66,0xc1c181e224a66,0xc1c381e024a66,0x2002c067a65,0x40c12023e4a66,0xc121c1e224a66,0xc121c3e024a66,0x4101202384a66,0xc14121e244a66,0xc18143e044a66,0x25a0c1c122a66,0x12501e024a65,0x20e1804324a66,0x2002c087665,0x4022c3e4a65,0xc3c1e224a65,0xc3c3e024a65,0xc225c4a64,0xc341e244a65,0xc1218101e024a67,0xc18121c10024a67,0xc12301e024a66,0xc123c10024a66,0xc24544a64,0xc5e224a64,0xc38101e024a66,0x45a2c4a64,0xc32101e024a66,0x4023a160c4a66,0x2562c4a64,0x100c5e024a65,0x25a100c4a65,0x4560e0c4a65,0x410022e0c4a66]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 4 (parts 4 5) words3=true := by decide +kernel
private def words4 : List ℕ := [0x6427e83,0x65c1e6264,0x1c285e4264,0x1c5e284264,0x4065e003a66,0x6407a83,0x6521e6264,0x121c0a5e4265,0x1c321e284265,0x1c521e084265,0x656007a64,0x122a5e4264,0x123c1e2a4265,0x65c3e122265,0x652384264,0x125e2a4264,0x125c1e0a4265,0x65c364264,0x2085e003666,0x85a007664,0x8407683,0x6501e6264,0xc1c0a5e4265,0xc1c3e2a4265,0xc1c5e0a4265,0xc08447a64,0xc120a5e4265,0xc1c121e2a4266,0xc121c3e0a4266,0xc120a5c4265,0x12301e2a4265,0x123c101e0a4266,0x1012382a4265,0x12501e0a4265,0x101c08524265,0xc06427664,0xc2a5e4264,0xc3c1e2a4265,0xc3c3e0a4265,0xc2a5c4264,0xc12101e2a4266,0xc121c101e0a4267,0xc121c300a4266,0xc12301e0a4266,0x1238102a4265,0x1028524264,0xc5e2a4264,0xc3c101e0a4266,0x658304264,0xc32101e0a4266,0x8181206304266,0x852304264,0x100c5e0a4265,0xc1806504265,0xc1208504265,0xc28504264]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 3 (parts 4 5) words4=true := by decide +kernel
private def words5 : List ℕ := [0x406227e84,0x63c1e6284,0x63c3e4284,0x63c5e2284,0x63c3e1c2285,0xa209a83,0x6321e6284,0x63c121e4285,0x6321c3e2285,0x6321c1e1c2286,0x6321c6284,0x6323e4284,0x63c123e2285,0x63c3e122285,0x6323c4284,0x6325e2284,0x63c121e122286,0x63c324284,0x6323e122285,0x63c126284,0xa209683,0x6301e6284,0x63c101e4285,0x62c1c3e2285,0x63c0c1e1c2286,0x62c1c6284,0x632101e4285,0x121c100a3e2286,0x632101e1c2286,0x62c121c4285,0x630123e2285,0x63c0c1e122286,0x63c2c122285,0x632101e122286,0x6301c124285,0x630126284,0x6303e4284,0x638103e2285,0x6383e102285,0x62c3c4284,0x1208303e2285,0x6321c1e102286,0x8321c302285,0x6323e102285,0x8321c12102286,0x630324284,0x6305e2284,0xc063c1e102286,0x638304284,0xc12063e102286,0x63812104285,0x832304284,0x62c3e102285,0xc1806304285,0xc1206304285,0x62c304284]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 2 (parts 4 5) words5=true := by decide +kernel
private def words6 : List ℕ := [0x604227e84,0x6001c1e6285,0x61c3e42a4,0x61c5e22a4,0x61c5e1c02a5,0x61c82a3,0x604121e6285,0x61c121e42a5,0x6121c3e22a5,0x61c5e1202a5,0x6121c62a4,0x6123e42a4,0x61c123e22a5,0x6121c3e1202a6,0x6123c42a4,0x6125e22a4,0x61c123e1202a6,0x61c3242a4,0x6125e1202a5,0x61c1262a4,0x61282a3,0x600101e6285,0x61c101e42a5,0x60c1c3e22a5,0x61c5e1002a5,0x60c1c62a4,0x612101e42a5,0x61c12101e22a6,0x6121c3e1002a6,0x60c121c42a5,0x610123e22a5,0x6121c121e1002a7,0x61c2c1222a5,0x6125e1002a5,0x6101c1242a5,0x6101262a4,0x6103e42a4,0x61c0c3e22a5,0x60c1c3e1002a6,0x60c3c42a4,0x612103e22a5,0x61c120c1e1002a7,0x6121c3022a5,0x60c123e1002a6,0x6121c121022a6,0x6103242a4,0x6105e22a4,0x61c0c3e1002a6,0x6183042a4,0x612100c1e1002a7,0x618121042a5,0x6123042a4,0x60c5e1002a5,0x60c181042a5,0x6120c1042a5,0x60c3042a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 1 (parts 4 5) words6=true := by decide +kernel
private def words7 : List ℕ := [0x4427e83,0x1c003e6284,0x1c3e42a4,0x1c5e22c3,0x1c7e02c3,0x1c82c2,0x12043e6284,0x41c121e42a5,0x121c3e22c4,0x121c5e02c4,0x121c62c3,0x4123e42a4,0x1c123e22c4,0x1c323e02c4,0x123c42c3,0x125e22c3,0x1c125e02c4,0x1c3242c3,0x127e02c3,0x1c1262c3,0x1282c2,0xc043e6284,0x1c101e42a5,0xc1c3e22c4,0xc1c5e02c4,0xc1c62c3,0x12101e42a5,0x1c12101e22c5,0x12101c3e02c5,0xc121c42c4,0x10123e22c4,0x1c0c123e02c5,0x1c2c1222c4,0x10125e02c4,0x101c1242c4,0x101262c3,0x103e42a4,0x1c0c3e22c4,0x1c2c3e02c4,0xc3c42c3,0x12103e22c4,0x121c103e02c5,0x121c3022c4,0x12303e02c4,0x121c121022c5,0x103242c3,0x105e22c3,0x1c0c5e02c4,0x1c2c42c3,0x12105e02c4,0x12181042c4,0x123042c3,0xc105e02c4,0xc181042c4,0x120c1042c4,0xc3042c3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 0 (parts 4 5) words7=true := by decide +kernel
theorem coverage : Coverage 7 5 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 7 (parts 4 5) words0 checked0
  · exact block_sound 1 6 (parts 4 5) words1 checked1
  · exact block_sound 2 5 (parts 4 5) words2 checked2
  · exact block_sound 3 4 (parts 4 5) words3 checked3
  · exact block_sound 4 3 (parts 4 5) words4 checked4
  · exact block_sound 5 2 (parts 4 5) words5 checked5
  · exact block_sound 6 1 (parts 4 5) words6 checked6
  · exact block_sound 7 0 (parts 4 5) words7 checked7
end ToroidalSide51Packing.P7T5

namespace ToroidalSide51Packing.P5T6
private def words0 : List ℕ := [0xa9ea2,0x69a1e83,0x69a3e63,0x69e5a43,0x69e3a63,0x69e1a83,0x1c089a83,0x8961e83,0x8380a561e65,0x120a9a3e44,0x612181e3a2a66,0x6521e063a65,0x12089a83,0x8963e63,0x180a963e44,0x8183e362a65,0x6185e162a65,0x122a9a63,0x89e5643,0x818121e362a66,0x618341e162a66,0x61c38144a65,0x89e3663,0x8581e083665,0x182a9663,0x89e1683,0x18069683,0x14069683,0xc0a9e83,0xc0a5c0a3e65,0x8183e500a65,0x60c181e3a2a66,0x185e1c100a85,0xc069a83,0xc0a540a3e65,0x8521c0e0a3e46,0x80c141e3c2a66,0xc181c1e141a0a87,0xc18141c3a0a86,0x6123e4e0a65,0x60c1c1e342a66,0xc18141e1c160a87,0xc143c4a84,0x80c121e362a66,0xc12141e1c160a87,0xc1c344a84,0x125e140e0a85,0xc121c14360a86,0xc089683,0xc0a8e1e64,0x60c181e4e0a66,0xc181c1e2e0a86,0xc181c3e0e0a86,0xc180e1c4a85,0x60c121e4e0a66,0xc121c1e2e0a86,0xc1c181e140e0a87,0xc181c340e0a86,0xc12141e300a86,0xc121c1e140e0a87,0xc121c340e0a86,0xc12143e100a86,0xc12143c100a86,0xc1210144a85,0x60c3e4e0a65,0xc3c1e2e0a85,0xc183e100e0a86,0xe0c3c4a84,0xc341e300a85,0xc18121e100e0a87,0xc1834100e0a86,0xc123e100e0a86,0xc181214100e0a87,0x100c344a84,0xc5e2e0a84,0xc381e100e0a86,0xe0c5c2a84,0xc321e100e0a86,0xc3814100e0a86,0x100c542a84,0xc5e100e0a85,0xc58100e0a85,0xc52100e0a85,0xc4a8e43]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 5 (parts 4 6) words0=true := by decide +kernel
private def words1 : List ℕ := [0xa7ea3,0x2067a1e84,0x2067a3e64,0x67e5a44,0x67e3a64,0x67e1a84,0x1c087a84,0x408761e84,0x8180a561e66,0x120a7a3e45,0x12181e3a2a66,0x6321e063a66,0x412087a84,0x408763e64,0x180a763e45,0x183e362a65,0x185e04162a65,0x412287a64,0x87e5644,0x18121e362a66,0x18341e04162a66,0x1c38144a65,0x87e3664,0x8381e083666,0x218267664,0x87e1684,0x218067684,0x14067684,0xc0a7e84,0x20c0a3c0a3e66,0x183e500a65,0xc181e3a2a66,0xc063e063a66,0xc067a84,0x40c0a340a3e66,0xc181e560a66,0x20c141e3c2a66,0xc18121e041a2a67,0x1210087a65,0x123e4e0a65,0x40c1c1e342a66,0xc1c3e02142a66,0x20c143c4a65,0xc121e362a66,0xc18121e02162a67,0x40c1c344a65,0xc083e083666,0x180e067665,0xc087684,0xc0a6e1e65,0x40c181e4e0a66,0x40c3e3a2a65,0xc180e1e041c2a67,0x40c10087a65,0x40c121e4e0a66,0xc121c1e2e0a67,0x20c120e1e1c2a67,0x20c120e1c4a66,0x20c3e362a65,0x40c18101e142a67,0xc181c10142a67,0xc12101e02142a67,0x40c1810144a66,0x20c0e067665,0x40c3e4e0a65,0x40c3c1e2e0a66,0xe0c3e041c2a66,0x20e0c3c4a65,0xc121e300e0a67,0xc18121e02100e0a68,0x40c340e1c2a66,0x100c3e02142a66,0x20c3c10142a66,0x4100c344a65,0x40c5e2e0a65,0xc381e02100e0a67,0x20e0c5c2a65,0xc321e02100e0a67,0xc3c14100e0a67,0x4100c542a65,0xc5e02100e0a66,0x40c58100e0a66,0x20c52100e0a66,0x40c4a6e44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 4 (parts 4 6) words1=true := by decide +kernel
private def words2 : List ℕ := [0x2a5ea3,0x65c023e84,0x265a3e64,0x265e5a44,0x265e3a64,0x265e1a84,0x38065a84,0x652023e84,0x65c12023e65,0x320a5a3e45,0x8521e243a45,0x6521e003a65,0x32065a84,0x28563e64,0x380a563e45,0x383e362a45,0x4323e085a45,0x32265a64,0x285e5644,0x6581e223645,0x2383e065645,0x2a585644,0x285e3664,0x8581e003665,0x38285664,0x285e1684,0x38085684,0x32085684,0x4020c0a5e85,0x60c1c0a223e66,0x1000285a3e45,0x10085e203a45,0xc0a5e003a65,0x2c065a84,0x6101208223e66,0x4020c1c140a5e47,0xc02341e3c2a46,0x32101e085a46,0x4020c12065a66,0xe0026563e45,0xc043c1e342a46,0x4020e181e1c122a48,0x100032285a45,0xe065e203645,0x380e1e065646,0xe0038265645,0xc0a5e003665,0x4020c18085666,0x2c085684,0x60c0a30023e66,0x3c0a4e3e45,0x3c3e2e2a45,0xc04301e085a46,0x42c265a64,0x12042a4e3e45,0x3c121e2e2a46,0x43a3e120c2a46,0x3210285a45,0x323e2e2a45,0x2363e180c2a46,0x23a161c120c2a47,0xc022e1e065646,0x380e265645,0x22c285664,0x4265e4e44,0x61c083e242e46,0x3c3e064e45,0x265c4e44,0x12085e242e45,0x43c121e064e46,0x3c32064e45,0x4323e064e45,0x4323c064e45,0x426524e44,0xc065e242e45,0x43c0c1e064e46,0xc043c264e45,0x32101e064e46,0x321c10064e46,0x100032264e45,0xc04301e064e46,0x3810264e45,0x3210264e45,0x28504e44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 3 (parts 4 6) words2=true := by decide +kernel
private def words3 : List ℕ := [0x6225ea3,0x63c025e84,0x63c225e64,0xa205e5a44,0x6205e3a64,0x6205e1a84,0x63c005a84,0x632025e84,0x63c12025e65,0x63c321e4245,0x8321e243a46,0x406321e003a66,0x1208245a84,0x632225e64,0x6323c1e4245,0x6381c1e362246,0x8323e045a45,0x832245a64,0xa205e5644,0x6381e223646,0x6383e025645,0x622585644,0x8205e3664,0x208381e003666,0x638225664,0x8205e1684,0x1806225684,0x834005684,0x630025e84,0xc1c0a225e65,0x62c1c3e4245,0x410083e203a46,0x40c0a3e003a66,0x630005a84,0x101208225e65,0x8321c101e4246,0x10120a3e382246,0xc12083e045a46,0xc1208245a65,0x630123e4245,0xc1c083e362246,0x101c083e18122247,0xc0634245a45,0x20e063e203646,0xc18063e025646,0xc083c225645,0x20c0a3e003666,0xc1806225665,0x82e005684,0x62c10025e65,0x638103e4245,0x6383e302245,0x82c3e045a45,0x82c245a64,0x832103e4245,0x838121e302246,0x6383e12102246,0xc3406245a45,0x8323e302245,0x8323e18102246,0x6381c14302246,0x62c3e025645,0xc3c08225645,0x62c225664,0x6245e4e44,0x1c083e242e46,0x6383e044e45,0xa205c4e44,0x12063e242e46,0x638121e044e46,0x8321c244e45,0x6323e044e45,0x123c0a244e45,0x824524e44,0xc063e242e46,0xc18063e044e46,0xc083c244e45,0xc12063e044e46,0xc121c08244e46,0x62c12244e45,0x62c3e044e45,0xc3c08244e45,0xc120c0a244e46,0x820504e44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 2 (parts 4 6) words3=true := by decide +kernel
private def words4 : List ℕ := [0x604025ea4,0x61c027e84,0x61c3e6264,0x61c5e4264,0xa007e3a64,0x6007e1a84,0x818047a84,0x612027e84,0x61c121e6265,0x61c321e4265,0x61c121e382266,0x804321e003a66,0x812047a84,0x6123e6264,0x6123c1e4265,0x61c181e362266,0x61c183e162266,0x812247a64,0x6125e4264,0x6121c1e362266,0x6121c3e162266,0x6181c364265,0xa007e3664,0x602381e003666,0x618227664,0x8007e1684,0x618027684,0x612027684,0x610027e84,0x61c0c1e6265,0x60c1c3e4265,0x60c1c1e3c2266,0x80400101e003a67,0x610007a84,0x612101e6265,0x6121c101e4266,0x610121e382266,0x61c160c1e182267,0x80c14047a65,0x610123e4265,0x60c1c1e362266,0x60c1c3e162266,0x61012384265,0x610121e322266,0x61218101e162267,0x60c1c364265,0x602000e1e003667,0x60c1c027665,0x80e007684,0x60c101e6265,0x61c0c3e4265,0xa1c3e2c2265,0x6183c1e102266,0x80c247a64,0x612103e4265,0x612181e302266,0xa1c321e0c2266,0x6101210184266,0x8123e302265,0x8123c1e102266,0x8121c34102266,0x8125e102265,0x60c1c0c164266,0x60c227664,0x60c103e4265,0x60c181e302266,0x60c183e102266,0x618504264,0x60c121e302266,0x60c18121e102267,0x81832104265,0xc122a1e102266,0x81812304265,0x812504264,0x60c3e302265,0xc281c1e102266,0x60c18304265,0xc320a1e102266,0x80c1218104266,0x80c12304265,0xa0c5e102265,0xc2818104265,0x80c120c104266,0xc48104264]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 1 (parts 4 6) words4=true := by decide +kernel
private def words5 : List ℕ := [0x4225ea3,0x1c027e84,0x1c3e6283,0x1c5e4283,0x1c7e2283,0x9e1a83,0x18047a84,0x412027e84,0x1c121e6284,0x1c321e4284,0x1c521e2284,0x1c121c1e182286,0x12047a84,0x123e6283,0x123c1e4284,0x121c361e2285,0x1c381e162285,0x1c12384284,0x125e4283,0x125c1e2284,0x121c3e162285,0x1c18364284,0x127e2283,0x121c121e162286,0x121c364284,0x9e1683,0x18027684,0x12027684,0x10027e84,0x1c0c1e6284,0xc1c3e4284,0xc1c5e2284,0xc1c3e1c2285,0x10009a83,0x12101e6284,0x121c101e4285,0x1c320c1e2285,0x1c160c1e182286,0x1c1210184285,0x10123e4284,0x123c101e2285,0xc1c3e162285,0x1012384284,0x10125e2284,0x1218101e162286,0xc1c364284,0x10123e122285,0x121c0c164285,0xe009683,0xc101e6284,0x1c0c3e4284,0x1c2c3e2284,0x1c5e0c2284,0x101c10184285,0x12103e4284,0x1218103e2285,0x1c321e0c2285,0x101210184285,0x12303e2284,0x123c1e102285,0xc3c362284,0x125e102284,0xc1c0c164285,0xc120c164285,0xc103e4284,0x18105e2284,0xc183e102285,0x18504283,0x12105e2284,0xc121c1e102286,0x1c360c4284,0xc123e102285,0x1238104284,0x12504283,0xc105e2284,0xc3c1e102285,0xc18304284,0xc321e102285,0xc1812104285,0xc12304284,0xc5e102284,0xc180c104285,0xc120c104285,0xc504283]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 0 (parts 4 6) words5=true := by decide +kernel
theorem coverage : Coverage 5 6 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 5 (parts 4 6) words0 checked0
  · exact block_sound 1 4 (parts 4 6) words1 checked1
  · exact block_sound 2 3 (parts 4 6) words2 checked2
  · exact block_sound 3 2 (parts 4 6) words3 checked3
  · exact block_sound 4 1 (parts 4 6) words4 checked4
  · exact block_sound 5 0 (parts 4 6) words5 checked5
end ToroidalSide51Packing.P5T6

namespace ToroidalSide51Packing.P3T7
private def words0 : List ℕ := [0xa5ec2,0x65e5a1e44,0x65e9a23,0x85c1a3e64,0x65e5a63,0x61c083e3a65,0x1c085e1a84,0x1c285a83,0x85e561e44,0xa58161e84,0x6120a3a3e65,0x612083e5a45,0x12085e3a64,0x12085e1a84,0x121c085a84,0x85e9623,0x8180a363e65,0xa58363e44,0x122a5e3a44,0x8123e063a65,0x12285a83,0x854163e64,0x818063e5645,0x182a5e3644,0x185e0a5644,0x6525a63,0x85e5663,0x18065e3664,0x8183e083665,0x8585663,0x814063e3665,0x18065e1684,0x18265683,0x14065e1684,0x1814065684,0x14265683,0x65e4e1e44,0x65c0e1e84,0xc0a5a3e64,0x60c063e5a45,0xc065e3a64,0xc065e1a84,0xc18065a84,0x6520e1e84,0xa5c120e1e65,0xc120a5a3e45,0xc120a5e3a45,0x60c121e063a66,0xc12065a84,0xc0a563e64,0xc180a563e45,0xc085e3a3625,0xc123e0a5a45,0x1230085a64,0x80c083e5645,0xc180a5e3645,0xc183e0a5645,0xa5a0c183645,0xc085e3664,0x80c181e083666,0x182e065664,0xc085e1684,0xc18085684,0xc12085684,0xc0a4e1e84,0x60c1c0a2e1e66,0x1c284e3e44,0xc10085e3a45,0xa0c3e063a65,0xc265a83,0x61012082e1e66,0x121c0a4e3e45,0x18341e302a45,0xc321e0a5a45,0x10120c085a65,0x122a4e3e44,0x123c1e2e2a45,0x121c3e160e2a46,0xc121016085a46,0xc0e065e3645,0xc381e0a5645,0xc180e1a065646,0xa0c3e083665,0xe180c065665,0xc285683,0xc0a500e1e65,0x61c063e4e45,0x1c2a5e2e44,0x1c5e0a4e44,0xa4c5a63,0x612063e4e45,0x1c120a5e2e45,0x121c3e0a4e45,0x612083c4e45,0x122a5e2e44,0x121c121e0a4e46,0x123c2a4e44,0x125e0a4e44,0x61c0a324e45,0xa4c5663,0x610063e4e45,0x1c0c0a5e2e45,0xc1c3e0a4e45,0x60c063c4e45,0x120c0a5e2e45,0x1c120c1e0a4e46,0xc1c36064e45,0xc123e0a4e45,0x101238064e45,0x61006324e45,0xc10065e2e45,0x1c0c3e0a4e45,0x101c0c18064e46,0x12100c1e0a4e46,0xc181016064e46,0xc121016064e46,0xc5e0a4e44,0x1806504e44,0x1208504e44,0xc08504e44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 3 (parts 4 7) words0=true := by decide +kernel
private def words1 : List ℕ := [0xa3ec3,0x2063e5a1e45,0x63e9a24,0x83c1a3e65,0x63e5a64,0x1c083e3a65,0x1c083e1a85,0x63c3a84,0x4083e561e45,0xa38161e85,0x120a3a3e65,0x412083e5a45,0x12063e3a65,0x12063e1a85,0x121c063a85,0x83e9624,0x180a363e65,0xa38363e45,0x206323e3a45,0x123e063a65,0x6323a84,0x834163e65,0x218063e5645,0x408383e3645,0xa381e183646,0x206325a64,0x83e5664,0x18083e3665,0x183e083665,0x408385664,0x14063e3665,0x18083e1685,0x8383684,0x14063e1685,0x1814083685,0x8343684,0x4063e4e1e45,0x2063c0e1e85,0xc0a3a3e65,0x40c063e5a45,0xc063e3a65,0xc063e1a85,0xc1c063a85,0x206320e1e85,0xa3c120e1e66,0x40c120a3a3e46,0x1210083e3a46,0x40c121e063a66,0xc12063a85,0xc0a363e65,0x20c180a363e46,0xc083e3a3626,0x40c0a3e123a46,0xc0a323a65,0x20c083e5645,0x180e063e3646,0x20c0a3e183646,0xa3a0c183646,0xc083e3665,0x20c181e083666,0xc0a383665,0xc083e1685,0xc18083685,0xc14083685,0x40c0a2e1e85,0x40c1c0a2e1e66,0x63c2e3e45,0x40a2c3e3a45,0x40c3e063a65,0x4062c3a84,0x41012082e1e66,0x121c0a2e3e46,0x120a3e3c2e26,0x206361e0c3a46,0x40a320c3a65,0x406322e3e45,0x41c083e322e26,0x41c3e08322e26,0x206362c3a45,0x20a2c3e3645,0x2083a1e0c3646,0x4083a2c3645,0x20c3e083665,0x20a380c3665,0x2082c3684,0xc0a300e1e66,0x1c063e4e45,0x63c3e2e45,0x1c083e1c2e46,0x40a2c5a64,0x412063e4e45,0x41c12063e2e46,0x412083e1c2e46,0x412083c4e45,0x406323e2e45,0x1c0a3e122e46,0x4063c322e45,0x4120a3e122e46,0x41c0a324e45,0x20a2c5664,0x10063e4e45,0x41c0c063e2e46,0x40c063e1c2e46,0x40c063c4e45,0x1210063e2e46,0x121c1e10062e47,0x1210083c2e46,0x10063e122e46,0x41c0c0a322e46,0x41006324e45,0x6303e2e45,0x18063e102e46,0x83c302e45,0x12063e102e46,0x121806302e46,0x632302e45,0xc063e102e46,0x1808304e45,0x1208304e45,0xc08304e45]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 2 (parts 4 7) words1=true := by decide +kernel
private def words2 : List ℕ := [0x6023ec3,0xa003e5a1e45,0xa003e9a24,0x818043a3e65,0x6003e5a64,0x618043e3a65,0x618043e1a85,0x6003c3a84,0xa003e561e45,0x81804361e85,0xa00321a3e65,0x812043e5a45,0x812043e3a65,0x612003e1a85,0x61812043a85,0xa003e9624,0xa0038163e65,0x60238363e45,0x8123e243a45,0x8123e043a65,0x600323a84,0x61202363e65,0x618023e5645,0x6183e223645,0x818043e183646,0xa00325a64,0x8003e5664,0x618023e3665,0x6183e023665,0xa00385664,0x812023e3665,0x818003e1685,0x800383684,0x812023e1685,0x81218023685,0x800343684,0x8043e4e1e45,0xa003c0e1e85,0x80c043a3e65,0x80c043e5a45,0x80c043e3a65,0x60c003e1a85,0x60c1c003a85,0x804320e1e85,0x60c1c16023e66,0x80c12043a3e46,0x80c121e243a46,0x80c121e043a66,0x61210003a85,0x60c02363e65,0x60c1802363e46,0xa002c1e3a3626,0x80c043e123a46,0x80c04323a65,0x60c023e5645,0x60c181e223646,0x60c023e183646,0x60c1c02383646,0x80c023e3665,0x60c181e023666,0x60c02383665,0x80c003e1685,0x8180e003685,0x80c14003685,0x60c10023e85,0x61c0c022e1e66,0xa003c2e3e45,0x80c3e243a45,0x60c101e003a66,0x6042c3a84,0x61210022e1e66,0x8043c120e3e46,0xa00321e3c2e26,0xa16003e0c3a46,0xa16002c3a65,0x804322e3e45,0x8043c1e322e26,0x61c3e02322e26,0xa00362c3a45,0x60c3e223645,0xa1a003e0c3646,0xa003a2c3645,0x80c0e1e003666,0xa1a002c3665,0x8022c3684,0x60c10022e1e66,0x61c003e4e45,0x61c181e242e46,0x618043e1c2e46,0xa042c5a64,0x612043e4e45,0x6121c1e242e46,0x812043e1c2e46,0x812043c4e45,0x6123e242e45,0xa1c003e122e46,0x8043c322e45,0x616003e122e46,0xa1c00324e45,0xa022c5664,0x60c043e4e45,0x60c1c1e242e46,0x610003e1c2e46,0x80c043c4e45,0x6120c1e242e46,0x618121e10042e47,0x61012003c2e46,0x60c043e122e46,0x60c1c04322e46,0xa1000324e45,0x60c3e242e45,0x818043e102e46,0x8003c302e45,0x812043e102e46,0x8121804302e46,0x60032302e45,0x60c003e102e46,0x60038104e45,0x80032104e45,0x80c00304e45]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 1 (parts 4 7) words2=true := by decide +kernel
private def words3 : List ℕ := [0x4023ec3,0x5e5a1e44,0x5e9a23,0x18045a3e64,0x5e5a63,0x18045e3a64,0x18045e1a84,0x18245a83,0x5e561e44,0x21804361e85,0x521a3e64,0x12043e5a45,0x12045e3a64,0x12045e1a84,0x1218045a84,0x5e9623,0x58163e64,0x1c3e542244,0x123e243a45,0x123e043a65,0x12245a83,0x1202563e64,0x18023e5645,0x183e223645,0x185e045644,0x525a63,0x5e5663,0x18025e3664,0x183e023665,0x585663,0x12025e3664,0x18025e1684,0x18225683,0x12025e1684,0x1812025684,0x12225683,0x45e4e1e44,0x5c0e1e84,0xc045a3e64,0xc045e5a44,0xc045e3a64,0xc045e1a84,0x180c045a84,0x4520e1e84,0x40c1c16023e66,0xc1c361e4245,0xc121e243a46,0xc121e043a66,0xc12045a84,0xc02563e64,0x1012381e4245,0xc181c1e362246,0xc123e045a45,0xc12245a64,0xc025e5644,0xc181e223646,0xc183e025645,0xc181c225645,0xc025e3664,0xc181e023666,0xc18225664,0xc025e1684,0xc18025684,0x120c025684,0xc10025e84,0x41c0c022e1e66,0x101c0c181e4246,0x20c3e243a45,0x40c101e003a66,0xc245a83,0x1210022e1e66,0xc1810161e4246,0x10321e382245,0xc341e045a45,0xc120c045a65,0xc1210161e4246,0xc3c1e362245,0xc183e10162246,0xc34245a44,0x40c3e223645,0xc3c1e025645,0xc3c225644,0x20c0e1e003666,0xc180c025665,0xc225683,0x40c10022e1e66,0x1c005e4e44,0x1c181e242e46,0x1c5e004e44,0x44c5a63,0x12045e4e44,0x121c1e242e46,0x1c321e004e45,0x12043c4e45,0x123e242e45,0x123c1e044e45,0x45c322e44,0x125e044e44,0x41c00324e45,0x24c5663,0xc045e4e44,0xc1c1e242e46,0xc183e044e45,0xc045c4e44,0x4120c1e242e46,0xc18121e044e46,0xc121c244e45,0xc123e044e45,0xc121c12044e46,0x1000524e44,0x40c3e242e45,0xc3c1e044e45,0xc3c244e44,0xc321e044e45,0xc3c12044e45,0x1032204e44,0xc5e044e44,0x58104e44,0x52104e44,0xc00304e45]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 0 (parts 4 7) words3=true := by decide +kernel
theorem coverage : Coverage 3 7 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 3 (parts 4 7) words0 checked0
  · exact block_sound 1 2 (parts 4 7) words1 checked1
  · exact block_sound 2 1 (parts 4 7) words2 checked2
  · exact block_sound 3 0 (parts 4 7) words3 checked3
end ToroidalSide51Packing.P3T7

namespace ToroidalSide51Packing.P16T1
private def words0 : List ℕ := [0,0x180be2,0x120be2,0xc0be2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 16 (parts 4 1) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8de0ae4,0x180bc3,0x120bc3,0xc0bc3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 15 (parts 4 1) words1=true := by decide +kernel
private def words2 : List ℕ := [0x28be0ae4,0x380ba3,0x320ba3,0xc002ba3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 14 (parts 4 1) words2=true := by decide +kernel
private def words3 : List ℕ := [0x489e0ae4,0x580b83,0x520b83,0xc002b84]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 13 (parts 4 1) words3=true := by decide +kernel
private def words4 : List ℕ := [0x687e0ae4,0x780b63,0x720b63,0x2c002b64]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 12 (parts 4 1) words4=true := by decide +kernel
private def words5 : List ℕ := [0x885e0ae4,0x980b43,0x920b43,0x8c0b43]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 11 (parts 4 1) words5=true := by decide +kernel
private def words6 : List ℕ := [0xa83e0ae4,0xb80b23,0xb20b23,0xac0b23]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 10 (parts 4 1) words6=true := by decide +kernel
private def words7 : List ℕ := [0xc81e0ae4,0xd80b03,0xd20b03,0x8804020c0ae6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 9 (parts 4 1) words7=true := by decide +kernel
private def words8 : List ℕ := [0x6fe02e3,0x65c0682e4,0x6520682e4,0x6500682e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 8 (parts 4 1) words8=true := by decide +kernel
private def words9 : List ℕ := [0x406de02e4,0x63c0682e5,0x406320682e5,0x6300682e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 7 (parts 4 1) words9=true := by decide +kernel
private def words10 : List ℕ := [0x426be02e4,0x406001c0682e6,0x604120682e6,0x600100682e6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 6 (parts 4 1) words10=true := by decide +kernel
private def words11 : List ℕ := [0x4469e02e4,0x5c0682e4,0x4520682e4,0xc044682e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 5 (parts 4 1) words11=true := by decide +kernel
private def words12 : List ℕ := [0x6647e02e4,0x67c0462e4,0x632062462e5,0xc066462e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 4 (parts 4 1) words12=true := by decide +kernel
private def words13 : List ℕ := [0x6449e02e4,0x6580482e4,0x6520482e4,0xc064482e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 3 (parts 4 1) words13=true := by decide +kernel
private def words14 : List ℕ := [0x624be02e4,0x63804a2e4,0x63204a2e4,0xc0624a2e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 2 (parts 4 1) words14=true := by decide +kernel
private def words15 : List ℕ := [0x604de02e4,0x61804c2e4,0x120804c2e4,0xc0604c2e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 1 (parts 4 1) words15=true := by decide +kernel
private def words16 : List ℕ := [0x4fe02e3,0x1804e2e3,0x1204e2e3,0xc04e2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 0 (parts 4 1) words16=true := by decide +kernel
theorem coverage : Coverage 16 1 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 16 (parts 4 1) words0 checked0
  · exact block_sound 1 15 (parts 4 1) words1 checked1
  · exact block_sound 2 14 (parts 4 1) words2 checked2
  · exact block_sound 3 13 (parts 4 1) words3 checked3
  · exact block_sound 4 12 (parts 4 1) words4 checked4
  · exact block_sound 5 11 (parts 4 1) words5 checked5
  · exact block_sound 6 10 (parts 4 1) words6 checked6
  · exact block_sound 7 9 (parts 4 1) words7 checked7
  · exact block_sound 8 8 (parts 4 1) words8 checked8
  · exact block_sound 9 7 (parts 4 1) words9 checked9
  · exact block_sound 10 6 (parts 4 1) words10 checked10
  · exact block_sound 11 5 (parts 4 1) words11 checked11
  · exact block_sound 12 4 (parts 4 1) words12 checked12
  · exact block_sound 13 3 (parts 4 1) words13 checked13
  · exact block_sound 14 2 (parts 4 1) words14 checked14
  · exact block_sound 15 1 (parts 4 1) words15 checked15
  · exact block_sound 16 0 (parts 4 1) words16 checked16
end ToroidalSide51Packing.P16T1

namespace ToroidalSide51Packing.P14T2
private def words0 : List ℕ := [0,0x8fe1c0aa4,0x8fc2aa3,0x6fe140aa4,0x6b8140ae4,0x6f42aa3,0x71e0e0a84,0xc180ba3,0xc120ba3,0xc2ba2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 14 (parts 4 2) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8be2ac4,0x6981e0ae5,0x182b83,0x8921e0ae5,0x698140ae5,0x122b83,0xc086a5e0aa6,0xc180b84,0xc120b84,0xc2b83]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 13 (parts 4 2) words1=true := by decide +kernel
private def words2 : List ℕ := [0x289e2ac4,0x2838063e0ae6,0x382b63,0x2632083e0ae6,0x38120b64,0x322b63,0x62c087e022aa6,0x2c180b64,0x2c120b64,0x2c2b63]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 12 (parts 4 2) words2=true := by decide +kernel
private def words3 : List ℕ := [0x487e2ac4,0x4818063e0ae6,0x582b43,0x4612083e0ae6,0x58120b44,0x522b43,0x40c087e020ac7,0x4c180b44,0x4c120b44,0x4c2b43]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 11 (parts 4 2) words3=true := by decide +kernel
private def words4 : List ℕ := [0x685e2ac4,0x78063e0ae5,0x782b23,0x72083e0ae5,0x78120b24,0x722b23,0x4002c085e020ac7,0x780c0b24,0x720c0b24,0x42c28422ac5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 10 (parts 4 2) words4=true := by decide +kernel
private def words5 : List ℕ := [0x883e2ac4,0x86181e0ae5,0x982b03,0x88121e0ae5,0x98120b04,0x922b03,0x4004c083e020ac7,0x460418020c0ae7,0x481204020c0ae7,0xc2824222ac6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 9 (parts 4 2) words5=true := by decide +kernel
private def words6 : List ℕ := [0xa81e2ac4,0xb81e0ae4,0x400982ae4,0xb21e0ae4,0x9802120ae5,0x200922ae4,0x68040c1e020ac7,0x40078020c0ae6,0x7204020c0ae6,0x2c080c04222ac7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 8 (parts 4 2) words6=true := by decide +kernel
private def words7 : List ℕ := [0x6de22c3,0x65c067e02c5,0x65c2662c4,0x652067e02c5,0x65c120662c5,0x6522662c4,0x650067e02c5,0x65c0c0662c5,0x652100662c5,0x64c100662c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 7 (parts 4 2) words7=true := by decide +kernel
private def words8 : List ℕ := [0x406be22c4,0x63c067e02e5,0x63c2662e4,0x632067e02e5,0x63c120662e5,0x6322662e4,0x630067e02e5,0x63c0c0662e5,0x632100662e5,0x60c100682e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 6 (parts 4 2) words8=true := by decide +kernel
private def words9 : List ℕ := [0x4269e22c4,0x6001c067e02e6,0x6001c2662e5,0x60412067e02e6,0x6041c120662e6,0x604122662e5,0x60010067e02e6,0x6041c0c0662e6,0x60012100662e6,0x40c100682e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 5 (parts 4 2) words9=true := by decide +kernel
private def words10 : List ℕ := [0x4467e22c4,0x3c067e02e5,0x3c2662e4,0x432067e02e5,0x43c120662e5,0x4322662e4,0xc04267e02e5,0x43c0c0662e5,0x32100662e5,0xc04300662e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 4 (parts 4 2) words10=true := by decide +kernel
private def words11 : List ℕ := [0x6447e22c4,0x65c045e02e5,0x65c2442e4,0x61206245e02e6,0x65c120442e5,0x6522442e4,0xc06445e02e5,0x65c0c0442e5,0xc12064442e5,0xc264442e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 3 (parts 4 2) words11=true := by decide +kernel
private def words12 : List ℕ := [0x6249e22c4,0x63c007e02e5,0x63c2062e4,0x632047e02e5,0x6321c0462e5,0x6322462e4,0xc06247e02e5,0xc063c0462e5,0xc12062462e5,0x62c2462e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 2 (parts 4 2) words12=true := by decide +kernel
private def words13 : List ℕ := [0x604be22c4,0x61c009e02e5,0x61c2082e4,0x612049e02e5,0x612180482e5,0x6122482e4,0x60c049e02e5,0x60c180482e5,0x6120c0482e5,0x60c2482e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 1 (parts 4 2) words13=true := by decide +kernel
private def words14 : List ℕ := [0x4de22c3,0x1c00be02e4,0x1c20a2e3,0x1204be02e4,0x121804a2e4,0x1224a2e3,0xc04be02e4,0xc1804a2e4,0xc1204a2e4,0xc24a2e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 0 (parts 4 2) words14=true := by decide +kernel
theorem coverage : Coverage 14 2 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 14 (parts 4 2) words0 checked0
  · exact block_sound 1 13 (parts 4 2) words1 checked1
  · exact block_sound 2 12 (parts 4 2) words2 checked2
  · exact block_sound 3 11 (parts 4 2) words3 checked3
  · exact block_sound 4 10 (parts 4 2) words4 checked4
  · exact block_sound 5 9 (parts 4 2) words5 checked5
  · exact block_sound 6 8 (parts 4 2) words6 checked6
  · exact block_sound 7 7 (parts 4 2) words7 checked7
  · exact block_sound 8 6 (parts 4 2) words8 checked8
  · exact block_sound 9 5 (parts 4 2) words9 checked9
  · exact block_sound 10 4 (parts 4 2) words10 checked10
  · exact block_sound 11 3 (parts 4 2) words11 checked11
  · exact block_sound 12 2 (parts 4 2) words12 checked12
  · exact block_sound 13 1 (parts 4 2) words13 checked13
  · exact block_sound 14 0 (parts 4 2) words14 checked14
end ToroidalSide51Packing.P14T2

namespace ToroidalSide51Packing
open Finset ToroidalSide51Layers

theorem regular (t : ℕ) (ht:t ≤ 7) : Coverage (17-2*t) t := by
  interval_cases t
  · exact P17T0.coverage
  · exact P15T1.coverage
  · exact P13T2.coverage
  · exact P11T3.coverage
  · exact P9T4.coverage
  · exact P7T5.coverage
  · exact P5T6.coverage
  · exact P3T7.coverage

theorem all_rows (crossed : Crossed) (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (perm : r.Perm (s.toList.map (fun i=>(R i).card))) (entries : ∀k∈r,k=2 ∨ k=3)
    (allow : ToroidalSide51Strong.permitted (r.count 2) (r.count 3)) : ToroidalLinkedPairs.joint R s := by
  classical
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=> f i==3)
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
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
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
  rw [ToroidalSide51Strong.permitted,cy,cx] at allow
  obtain ⟨bound,room⟩:=allow
  rcases room with ordinary|⟨one,sixteen⟩|⟨two,fourteen⟩
  · exact fewer_pairs (place_of_coverage crossed (regular xs.length bound)) (by omega)
      R _ _ dis (by omega) tc py' tx'
  · exact place_of_coverage crossed P16T1.coverage R _ _ dis (by omega) (by omega) py' tx'
  · exact place_of_coverage crossed P14T2.coverage R _ _ dis (by omega) (by omega) py' tx'

end ToroidalSide51Packing

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro R s r order
  dsimp only
  intro ready
  exact ToroidalSide51Packing.all_rows ToroidalSide51Cross.crossed R s r order ready.1 ready.2
