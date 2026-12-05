import OMAStatements.S_oeis_a226729
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.OfFn

/-! # Words of q12 upward q0 and their unique tree decomposition

A nonempty word at level k starts at k, stays at least k, and may rise by
at most one at a step. Split it at its next occurrence of k. The intervening
word starts at k+1 if nonempty and the suffix again starts at k.
-/
namespace Conjectures.Rascoe
open Finset

def q0 (p : ℕ) : List ℕ → Prop
  | [] => True
  | h::t => h ≤ p+1 ∧ q0 h t

def q1 (k : ℕ) (w : List ℕ) : Prop :=
  (∀ a ∈ w, k ≤ a) ∧ (∀ a ∈ w.head?, a=k) ∧ q0 k w

@[simp] theorem q2 (k : ℕ) : q1 k [] := by simp [q1,q0]

theorem q3 (k h : ℕ) (t : List ℕ) :
    q1 k (h::t) ↔ h=k ∧ (∀ a ∈ t, k ≤ a) ∧ q0 k t := by
  simp [q1,q0];aesop

theorem q4 {p : ℕ} {w z : List ℕ} (h : q0 p (w++z)) : q0 p w := by
  induction w generalizing p with
  | nil => trivial
  | cons a t ih => exact ⟨h.1,ih h.2⟩

theorem q5 {p k : ℕ} {w z : List ℕ} (hp : k ≤ p+1)
    (lo : ∀ a ∈ w, k ≤ a) (jw : q0 p w) (gz : q1 k z) : q0 p (w++z) := by
  induction w generalizing p with
  | nil =>
    cases z with
    | nil => trivial
    | cons a z =>
      obtain ⟨rfl,_,tail⟩ := (q3 ..).mp gz
      exact ⟨hp,tail⟩
  | cons a w ih =>
    have ha := lo a (by simp)
    exact ⟨jw.1,ih (by omega) (fun x hx => lo _ (by simp [hx])) jw.2⟩

theorem q6 {k : ℕ} {w z : List ℕ} (hw : q1 (k+1) w) (hz : q1 k z) :
    q1 k (k::(w++z)) := by
  apply (q3 ..).mpr
  refine ⟨rfl,fun a ha => ?_,?_⟩
  · rcases List.mem_append.mp ha with h|h
    · exact (Nat.le_succ k).trans (hw.1 _ h)
    · exact hz.1 _ h
  · apply q5 (Nat.le_succ _) (fun a ha => (Nat.le_succ k).trans (hw.1 a ha)) _ hz
    cases w with
    | nil => trivial
    | cons a t =>
      obtain ⟨rfl,_,tail⟩ := (q3 ..).mp hw
      exact ⟨le_rfl,tail⟩

inductive q7 where
  | nil
  | node (children siblings : q7)
  deriving DecidableEq, Repr

def q7.word (k : ℕ) : q7 → List ℕ
  | .nil => []
  | .node c s => k::(c.word (k+1) ++ s.word k)

theorem q7.word_good (f : q7) (k : ℕ) : q1 k (f.word k) := by
  induction f generalizing k with
  | nil => exact q2 _
  | node c s hc hs => exact q6 (hc _) (hs _)

theorem q7.split_unique {k : ℕ} {u v x y : List ℕ} (hu : q1 (k+1) u)
    (hv : q1 k v) (hx : q1 (k+1) x) (hy : q1 k y) (eqn : u++v=x++y) :
    u=x ∧ v=y := by
  have cut (l r : List ℕ) (hl : q1 (k+1) l) (hr : q1 k r) :
      (l++r).takeWhile (fun a => decide (k<a))=l := by
    have all : ∀ a∈l, decide (k<a)=true := fun a ha => decide_eq_true (hl.1 a ha)
    rw [List.takeWhile_append_of_pos all]
    cases r with
    | nil => simp
    | cons a r =>
      obtain ⟨rfl,_,_⟩ := (q3 ..).mp hr
      simp
  have same : u=x := (cut u v hu hv).symm.trans ((congrArg _ eqn).trans (cut x y hx hy))
  exact ⟨same,List.append_cancel_left (same ▸ eqn)⟩

theorem q7.word_injective (k : ℕ) : Function.Injective (q7.word k) := by
  intro f
  induction f generalizing k with
  | nil =>
    intro g h;cases g <;> simp_all [word]
  | node c s hc hs =>
    intro g h;cases g with
    | nil => simp [word] at h
    | node a b =>
      have hh := List.cons.inj h
      obtain ⟨eqc,eqs⟩ := split_unique (c.word_good _) (s.word_good _) (a.word_good _) (b.word_good _) hh.2
      rw [hc _ eqc,hs _ eqs]

theorem q8 {k : ℕ} {t : List ℕ} (lo : ∀ a ∈ t, k ≤ a) (j : q0 k t) :
    ∃ u z : List ℕ, t=u++z ∧ q1 (k+1) u ∧ q1 k z := by
  let test := fun a : ℕ => decide (k<a)
  let u := t.takeWhile test
  let z := t.dropWhile test
  have eqn : t=u++z := (List.takeWhile_append_dropWhile ..).symm
  have all : ∀ a∈u, k+1 ≤ a := by
    intro a ha
    have hh : test a = true := List.mem_takeWhile_imp (p:=test) (l:=t) ha
    exact of_decide_eq_true hh
  have pre : q0 k u := q4 (eqn ▸ j : q0 k (u++z))
  have suffix (l r : List ℕ) (p : ℕ) (h : q0 p (l++r)) : ∃ a, q0 a r := by
    induction l generalizing p with
    | nil => exact ⟨p,h⟩
    | cons a l ih => exact ih _ h.2
  refine ⟨u,z,eqn,?_,?_⟩
  · generalize hu : u = w at all pre ⊢
    cases w with
    | nil => exact q2 _
    | cons a w =>
      have e : a=k+1 := Nat.le_antisymm pre.1 (all _ (by simp))
      apply (q3 ..).mpr;exact ⟨e,fun x hx => all _ (by simp [hx]),e ▸ pre.2⟩
  · have low (a : ℕ) (ha : a ∈ z) := lo a (eqn ▸ List.mem_append_right u ha)
    obtain ⟨p,jz⟩ := suffix u z k (eqn ▸ j)
    have zero_head := List.head?_dropWhile_not test t
    cases he : z with
    | nil => exact q2 _
    | cons a z' =>
      rw [show t.dropWhile test=z from rfl,he] at zero_head
      have non : ¬ k<a := by simpa [test] using zero_head
      have e : a=k := Nat.le_antisymm (by omega) (low a (by simp [he]))
      rw [he] at jz
      exact (q3 ..).mpr ⟨e,fun x hx => low _ (by simp [he,hx]),e ▸ jz.2⟩

theorem q9 (k : ℕ) (w : List ℕ) (h : q1 k w) : ∃ f : q7, f.word k=w := by
  match w with
  | [] => exact ⟨.nil,rfl⟩
  | a::t =>
    obtain ⟨ea,lo,j⟩ := (q3 ..).mp h
    subst a
    obtain ⟨u,z,e,hu,hz⟩ := q8 lo j
    obtain ⟨c,hc⟩ := q9 (k+1) u hu
    obtain ⟨s,hs⟩ := q9 k z hz
    exact ⟨.node c s,by simp [q7.word,hc,hs,e]⟩
termination_by w.length
decreasing_by all_goals simp only [e,List.length_cons,List.length_append];omega

end Conjectures.Rascoe

/-! # Counting labeled forests by their q68 weight

The generating function for a sequence of trees is the reciprocal of
one minus the generating function for a single tree. Coefficients count
the actual finite set of level words by the unique decomposition.
-/
namespace Conjectures.Rascoe
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def q7.cost (b : ℕ → ℕ) (k : ℕ) : q7 → ℕ
  | .nil => 0
  | .node c s => b k+1+c.cost b (k+1)+s.cost b k

theorem q7.cost_word (f : q7) (b : ℕ → ℕ) (k : ℕ) :
    f.cost b k = ((f.word k).map fun a => b a+1).sum := by
  induction f generalizing k with
  | nil => rfl
  | node c s hc hs => simp [cost,word,hc,hs,Nat.add_assoc]

def q10 (p : q7 × q7) : q7 := .node p.1 p.2

theorem q11 : Function.Injective q10 := by rintro ⟨a,b⟩ ⟨c,d⟩ h;cases h;rfl

def q12 : ℕ → Finset q7
  | 0 => {.nil}
  | n+1 => insert .nil (((q12 n) ×ˢ (q12 n)).image q10)

theorem q13 (f : q7) (b : ℕ → ℕ) (k n : ℕ) (h : f.cost b k ≤ n) : f∈q12 n := by
  induction n generalizing f k with
  | zero =>
    cases f with
    | nil => simp [q12]
    | node c s => simp [q7.cost] at h
  | succ n ih =>
    cases f with
    | nil => simp [q12]
    | node c s =>
      rw [q12]; apply mem_insert_of_mem
      apply mem_image.mpr; refine ⟨(c,s),mem_product.mpr ⟨ih c (k+1) ?_,ih s k ?_⟩,rfl⟩ <;>
        simp only [q7.cost] at h <;> omega

def q14 (b : ℕ → ℕ) (k n : ℕ) := (q12 n).filter (fun f => f.cost b k=n)

@[simp] theorem q15 {b : ℕ → ℕ} {k n : ℕ} {f : q7} : f∈q14 b k n ↔ f.cost b k=n := by
  simp only [q14,mem_filter];exact ⟨And.right,fun h => ⟨q13 f b k n h.le,h⟩⟩

theorem q16 (b : ℕ → ℕ) (k : ℕ) : q14 b k 0 = {.nil} := by
  ext f;cases f <;> simp [q7.cost]

def q17 (b : ℕ → ℕ) (k : ℕ) (ij : ℕ × ℕ) : Finset q7 :=
  ((q14 b (k+1) ij.1) ×ˢ (q14 b k ij.2)).image q10

@[simp] theorem q18 {b : ℕ → ℕ} {k : ℕ} {ij : ℕ × ℕ} {c s : q7} :
    .node c s ∈ q17 b k ij ↔ c.cost b (k+1)=ij.1 ∧ s.cost b k=ij.2 := by
  simp [q17,q10]

theorem q19 (b : ℕ → ℕ) (k n : ℕ) :
    q14 b k (b k+1+n)=(antidiagonal n).biUnion (q17 b k) := by
  ext f
  cases f with
  | nil => simp [q7.cost,q17,q10];omega
  | node c s =>
    simp only [q15, q7.cost,mem_biUnion,HasAntidiagonal.mem_antidiagonal,q18]
    constructor
    · intro h
      exact ⟨(c.cost b (k+1), s.cost b k),by dsimp;omega,rfl,rfl⟩
    · rintro ⟨⟨i,j⟩,h,hi,hj⟩;dsimp at *;omega

theorem q20 (b : ℕ → ℕ) (k n : ℕ) :
    (q14 b k (b k+1+n)).card =
    ∑ ij∈antidiagonal n,(q14 b (k+1) ij.1).card*(q14 b k ij.2).card := by
  rw [q19,card_biUnion]
  · apply sum_congr rfl;intro ij h;rw [q17,card_image_of_injective _ q11,card_product]
  · intro i hi j hj hne;apply Finset.disjoint_left.mpr
    intro f hfi hfj
    cases f with
    | nil => simpa [q17,q10] using hfi
    | node c s =>
      obtain ⟨h₁,h₂⟩ := q18.mp hfi;obtain ⟨h₃,h₄⟩ := q18.mp hfj
      exact hne (Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄))

theorem q21 {b : ℕ → ℕ} {k n : ℕ} (hn : 0 < n) (h : n < b k+1) : q14 b k n=∅ := by
  ext f;cases f <;> simp [q7.cost] <;> omega

def F (b : ℕ → ℕ) (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (q14 b k n).card

theorem q22 (b : ℕ → ℕ) (k : ℕ) :
    F b k = 1 + X^(b k+1)*(F b (k+1)*F b k) := by
  ext n
  rw [map_add,coeff_X_pow_mul']
  by_cases h : b k+1 ≤ n
  · rw [if_pos h,coeff_one,if_neg (by omega),zero_add,coeff_mul]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa [F,q20] using (show ((q14 b k (b k+1+s)).card : ℚ) =
      ∑ ij ∈ antidiagonal s,((q14 b (k+1) ij.1).card : ℚ)*(q14 b k ij.2).card by
        exact_mod_cast q20 b k s)
  · rw [if_neg h,add_zero]
    by_cases hn : n=0
    · subst n;simp [F,q16]
    · simp [F,q21 (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge h),coeff_one,hn]

def q23 (e : ℕ) (A : ℚ⟦X⟧) : ℚ⟦X⟧ := (1-X^(e+1)*A)⁻¹

theorem q24 (b : ℕ → ℕ) (k : ℕ) : F b k = q23 (b k) (F b (k+1)) := by
  symm;unfold q23
  apply (inv_eq_iff_mul_eq_one (ψ:=1-X^(b k+1)*F b (k+1)) (by simp)).mpr
  have h:=q22 b k
  linear_combination h

def q25 (b : ℕ → ℕ) (k n : ℕ) : Finset (List ℕ) := (q14 b k n).image (q7.word k)

theorem q26 {b : ℕ → ℕ} {k n : ℕ} {w : List ℕ} :
    w∈q25 b k n ↔ q1 k w ∧ (w.map fun a => b a+1).sum=n := by
  constructor
  · intro h;obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact ⟨f.word_good _,f.cost_word b k ▸ q15.mp hf⟩
  · rintro ⟨hw,hn⟩;obtain ⟨f,rfl⟩ := q9 k w hw
    exact mem_image.mpr ⟨f,q15.mpr ((f.cost_word _ _).trans hn),rfl⟩

theorem q27 (b : ℕ → ℕ) (k n : ℕ) :
    coeff n (F b k) = ((q25 b k n).card : ℚ) := by
  simp [F,q25,card_image_of_injective _ (q7.word_injective _)]

end
end Conjectures.Rascoe

/-! # Truncations of the continued fraction

One new level improves coefficient agreement by at least one power of X.
This gives the coefficients of the original finite truncations without
assuming an unspecified value for an infinite continued fraction.
-/
namespace Conjectures.Rascoe
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def q28 (b : ℕ → ℕ) (k : ℕ) : ℕ → ℚ⟦X⟧
  | 0 => 1
  | n+1 => q23 (b k) (q28 b (k+1) n)

theorem q29 (e : ℕ) (f : ℚ⟦X⟧) : (1-X^(e+1)*f)*q23 e f=1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem q30 (e : ℕ) (f g : ℚ⟦X⟧) : q23 e f - q23 e g =
    X^(e+1)*(f-g)*(q23 e f*q23 e g) := by
  have hf:=q29 e f
  have hg:=q29 e g
  linear_combination q23 e g*hf - q23 e f*hg

theorem q31 (b : ℕ → ℕ) (n k : ℕ) :
    (X : ℚ⟦X⟧)^n ∣ F b k-q28 b k n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (k+1)
    rw [q24 b k,q28,q30,hu]
    refine ⟨X^(b k)*u*(q23 (b k) (F b (k+1)) * q23 (b k) (q28 b (k+1) n)),?_⟩
    simp only [pow_succ];ring

theorem q32 (b : ℕ → ℕ) (k n d : ℕ) (h : n<d) :
    coeff n (q28 b k d)=((q25 b k n).card : ℚ) := by
  have v:=X_pow_dvd_iff.mp (q31 b d k) n h
  rw [map_sub,sub_eq_zero] at v
  exact v.symm.trans (q27 ..)

def q33 (i : ℕ) := 2*(i/2)

export OMA.S_oeis_a226729 (Wd a)

theorem q34 (d k : ℕ) : (Wd d k)⁻¹=q28 q33 (2*k) (2*d) := by
  induction d generalizing k with
  | zero => simp [Wd,q28]
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,q28,q28,Wd,ih]
    simp only [q23,q33]
    rw [show 2*k/2=k by omega, show (2*k+1)/2=k by omega, show 2*k+1+1=2*(k+1) by omega]

theorem q35 (n : ℕ) : a n = ((q25 q33 0 n).card : ℚ) := by
  rw [a,q34];exact q32 _ _ _ _ (by omega)

end
end Conjectures.Rascoe

/-! # Pairing two consecutive continued-fraction levels

In a nonempty forest inspect the first root and its first child. The two
possibilities with only one residual forest give the two horizontal
colors. Two residual forests give an up-step, an q47 and a return.
-/
namespace Conjectures.Rascoe
noncomputable section

inductive q36 where
  | point
  | flat (color : Bool) (tail : q36)
  | arch (inside tail : q36)
  deriving DecidableEq, Repr

def q36.pair : q36 → q7 × q7
  | .point => (.nil,.nil)
  | .flat false t => (.nil,q10 t.pair)
  | .flat true t => (.node .nil t.pair.1,t.pair.2)
  | .arch s t => (.node (q10 s.pair) t.pair.1,t.pair.2)

def q7.size : q7 → ℕ
  | .nil => 0
  | .node x y => x.size+y.size+1

def q37 : q7 → q7 → q36
  | .nil, .nil => .point
  | .nil, .node a b => .flat false (q37 a b)
  | .node .nil a, b => .flat true (q37 a b)
  | .node (.node a b) c, d => .arch (q37 a b) (q37 c d)
termination_by a b => a.size+b.size
decreasing_by all_goals simp [q7.size] <;> omega

theorem q38 (a b : q7) : (q37 a b).pair=(a,b) := by
  induction a,b using q37.induct with
  | case1 => rw [q37,q36.pair]
  | case2 a b ih => rw [q37,q36.pair,ih];rfl
  | case3 a b ih => rw [q37,q36.pair,ih]
  | case4 a b c d ih jt => rw [q37,q36.pair,ih,jt];rfl

theorem q39 (m : q36) : q37 m.pair.1 m.pair.2=m := by
  induction m with
  | point => rw [q36.pair,q37]
  | flat c t ih => cases c <;> simp [q36.pair,q10,q37,ih]
  | arch s t hs ht => simp [q36.pair,q10,q37,hs,ht]

def q36.cost (h : ℕ) : q36 → ℕ
  | .point => 2*h+1
  | .flat _ t => 2*h+1+t.cost h
  | .arch u t => 2*h+1+u.cost (h+1)+t.cost h

theorem q36.cost_pair (m : q36) (h : ℕ) : (q10 m.pair).cost q33 (2*h)=m.cost h := by
  induction m generalizing h with
  | point => simp [q10,pair,q7.cost,cost,q33]
  | flat color t ih =>
    have hh:=ih h
    cases color <;> simp [q10,pair,q7.cost,cost,q33] at * <;> omega
  | arch s t hs ht =>
    have h₁:=hs (h+1);have h₂:=ht h
    simp [q10,pair,q7.cost,cost,q33,show 2*h+1+1=2*(h+1) by omega] at *
    omega

abbrev q40 := Bool × Bool

def q41 (a : q40) : ℤ := (if a.1 then 1 else 0) - (if a.2 then 1 else 0)

def q42 (w : List q40) : ℤ := (w.map q41).sum

@[simp] theorem q43 : q42 []=0 := rfl
@[simp] theorem q44 (a : q40) (w : List q40) : q42 (a::w)=q41 a+q42 w := rfl
@[simp] theorem q45 (u v : List q40) : q42 (u++v)=q42 u+q42 v := by simp [q42]

def q46 (z : ℤ) : List q40 → Prop
  | [] => 0 ≤ z
  | a::w => 0 ≤ z ∧ q46 (z+q41 a) w

def q47 (w : List q40) := q46 0 w ∧ q42 w=0

theorem q48 {z : ℤ} {w : List q40} (h : q46 z w) : 0≤z := by cases w <;> simp_all [q46]

theorem q49 (z : ℤ) (u v : List q40) :
    q46 z (u++v) ↔ q46 z u ∧ q46 (z+q42 u) v := by
  induction u generalizing z with
  | nil => simp [q46];exact fun h => q48 h
  | cons a u ih => simp [q46,ih,Int.add_assoc,and_assoc]

theorem q50 {z t : ℤ} (hz : z≤t) (w : List q40) (hw : q46 z w) : q46 t w := by
  induction w generalizing z t with
  | nil => exact hw.trans hz
  | cons a w ih => exact ⟨hw.1.trans hz,ih (by omega : z+q41 a≤t+q41 a) hw.2⟩

def q36.steps : q36 → List q40
  | .point => []
  | .flat c t => (c,c)::t.steps
  | .arch u t => (true,false)::(u.steps++(false,true)::t.steps)

theorem q36.exc (m : q36) : q47 m.steps := by
  induction m with
  | point => exact ⟨le_rfl,rfl⟩
  | flat c t ih => simpa [steps,q47,q46,q41] using ih
  | arch u t hu ht =>
    obtain ⟨h₁,e₁⟩:=hu;obtain ⟨h₂,e₂⟩:=ht
    simp [steps,q47,q46,q41,q49,e₁,e₂,h₂,q50 (by decide : (0:ℤ)≤1) _ h₁]

def q51 (z : ℤ) : List q40 → ℕ
  | [] => 0
  | a::w => if 0≤z+q41 a then 1+q51 (z+q41 a) w else 0

theorem q52 (z : ℤ) (w t : List q40) (hs : q46 z w) (he : z+q42 w=0) :
    q51 z (w++(false,true)::t)=w.length := by
  induction w generalizing z with
  | nil => simp [q42] at he;subst z;simp [q51,q41]
  | cons a w ih =>
    simp only [List.cons_append,q51,List.length_cons,if_pos (q48 hs.2)]
    rw [ih _ hs.2 (by simpa [q44,add_assoc] using he),Nat.add_comm]

theorem q53 {u v x y : List q40} (hu : q47 u) (hx : q47 x)
    (eqn : u++(false,true)::v=x++(false,true)::y) : u=x ∧ v=y := by
  have size : u.length=x.length :=
    (q52 0 u v hu.1 (by simp [hu.2])).symm.trans
      ((congrArg (q51 0) eqn).trans (q52 0 x y hx.1 (by simp [hx.2])))
  have first := congrArg (List.take u.length) eqn
  have ux : u=x := by simpa [size] using first
  subst x;exact ⟨rfl,(List.cons.inj (List.append_cancel_left eqn)).2⟩

theorem q36.steps_injective : Function.Injective q36.steps := by
  intro m
  induction m with
  | point =>
    intro n h;cases n <;> simp_all [steps]
  | flat c t ih =>
    intro n h;cases n with
    | point => simp [steps] at h
    | flat c' t' => simp only [steps,List.cons.injEq,Prod.mk.injEq,and_self] at h
                    obtain ⟨rfl,ht⟩:=h;rw [ih ht]
    | arch => cases c <;> simp [steps] at h
  | arch u t hu ht =>
    intro n h;cases n with
    | point => simp [steps] at h
    | flat c t' => cases c <;> simp [steps] at h
    | arch a b =>
      obtain ⟨h₁,h₂⟩:=q53 u.exc a.exc (List.cons.inj h).2
      rw [hu h₁,ht h₂]

theorem q54 (z : ℤ) (w : List q40) (hz : 0≤z) (he : z+q42 w<0) :
    ∃ u t, w=u++(false,true)::t ∧ q46 z u ∧ z+q42 u=0 := by
  induction w generalizing z with
  | nil => simp at he;omega
  | cons a w ih =>
    by_cases hh : 0≤z+q41 a
    · obtain ⟨u,t,eqn,hs,e⟩:=ih (z+q41 a) hh (by simpa [add_assoc] using he)
      exact ⟨a::u,t,by simp [eqn],⟨hz,hs⟩,by simpa [add_assoc] using e⟩
    · have flag : a=(false,true) := by
        rcases a with ⟨l,r⟩;cases l <;> cases r <;> norm_num [q41] at hh ⊢ <;> omega
      subst a
      have z0 : z=0 := by norm_num [q41] at hh;omega
      exact ⟨[],w,rfl,hz,by simp [z0]⟩

theorem q55 (w : List q40) (hw : q47 w) : ∃ m : q36,m.steps=w := by
  match w with
  | [] => exact ⟨.point,rfl⟩
  | (b,c)::t =>
    obtain ⟨hs,he⟩:=hw
    cases b <;> cases c
    · obtain ⟨m,hm⟩:=q55 t (by simpa [q47,q46,q41] using And.intro hs he)
      exact ⟨.flat false m,by simp [q36.steps,hm]⟩
    · have h:=q48 hs.2;norm_num [q41] at h
    · have e : q42 t = -1 := by simp [q41] at he;omega
      obtain ⟨u,v,et,hu,hb⟩:=q54 0 t le_rfl (by omega)
      have hx : q47 u:=⟨hu,by omega⟩
      have safeTail := (q49 1 u ((false,true)::v)).mp (by simpa [et,q41] using hs.2)
      have hy : q47 v := by
        constructor
        · simpa [q46,q41,hx.2] using safeTail.2.2
        · rw [et,q45,hx.2,q44] at e;simp [q41] at e;omega
      obtain ⟨a,ha⟩:=q55 u hx
      obtain ⟨b,hb⟩:=q55 v hy
      exact ⟨.arch a b,by simp [q36.steps,ha,hb,et]⟩
    · obtain ⟨m,hm⟩:=q55 t (by simpa [q47,q46,q41] using And.intro hs he)
      exact ⟨.flat true m,by simp [q36.steps,hm]⟩
termination_by w.length
decreasing_by all_goals simp_all [List.length_append] <;> omega

end
end Conjectures.Rascoe

/-! # Dyck q144 in run coordinates

A nonempty Dyck path begins with an ascent and ends with a descent.
Its successive positive up- and down-run lengths determine it uniquely.
The lowest vertex of each down-run is its endpoint.
-/
namespace Conjectures.Rascoe
noncomputable section

abbrev q56 := List (ℕ × ℕ)

def q57 (b : Bool) : ℤ := if b then 1 else -1

def q58 (w : List Bool) : ℤ := (w.map q57).sum

@[simp] theorem q59 : q58 []=0 := rfl
@[simp] theorem q60 (b : Bool) (w : List Bool) : q58 (b::w)=q57 b+q58 w := rfl
@[simp] theorem q61 (w t : List Bool) : q58 (w++t)=q58 w+q58 t := by simp [q58]

def q62 (z : ℤ) : List Bool → Prop
  | [] => 0≤z
  | b::w => 0≤z ∧ q62 (z+q57 b) w

theorem q63 {z : ℤ} {w : List Bool} (hw : q62 z w) : 0≤z := by cases w <;> simp_all [q62]

theorem q64 (z : ℤ) (w : List Bool) :
    q62 z w ↔ ∀ i : ℕ, 0 ≤ z+q58 (w.take i) := by
  induction w generalizing z with
  | nil => simp [q62]
  | cons b w ih =>
    rw [q62,ih];constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_assoc] using h i
    · intro h;exact ⟨by simpa using h 0, fun i => by simpa [add_assoc] using h (i+1)⟩

def q65 (z : ℤ) : List Bool → ℤ
  | [] => 0
  | b::w => (if b=true ∧ w.head?=some false then z+1 else 0) + q65 (z+q57 b) w

def q66 (b : Bool) (n : ℕ) := List.replicate n b

def q67 : q56 → List Bool
  | [] => []
  | (u,d)::r => q66 true (u+1) ++ q66 false (d+1) ++ q67 r

def q68 (s : List ℕ) : ℕ := (s.map (·+1)).sum

def q69 (r : q56) : ℤ := (q68 (r.map Prod.fst):ℤ) - (q68 (r.map Prod.snd):ℤ)

@[simp] theorem q70 : q68 []=0 := rfl
@[simp] theorem q71 (a : ℕ) (l : List ℕ) : q68 (a::l) = (a+1)+q68 l := rfl
@[simp] theorem q72 : q69 []=0 := by simp [q69]
@[simp] theorem q73 (u d : ℕ) (r : q56) : q69 ((u,d)::r)=(u:ℤ)-d+q69 r := by
  simp [q69];ring

theorem q74 (b : Bool) (n : ℕ) : q58 (q66 b n)=n*q57 b := by
  induction n with
  | zero => simp [q66]
  | succ n ih => simp [q66,List.replicate_succ,q60] at *;push_cast;linear_combination ih

theorem q75 (r : q56) : q58 (q67 r)=q69 r := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨u,d⟩;simp [q67,q74,q57,ih];ring

theorem q76 (r : q56) : (q67 r).length=q68 (r.map Prod.fst)+q68 (r.map Prod.snd) := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨u,d⟩;simp [q67,q66,ih];omega

def q77 (z : ℤ) : q56 → Prop
  | [] => 0≤z
  | (u,d)::r => 0≤z ∧ q77 (z+u-d) r

theorem q78 (z : ℤ) (r : q56) : q77 z r ↔ ∀ i : ℕ, 0≤z+q69 (r.take i) := by
  induction r generalizing z with
  | nil => simp [q77]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p;rw [q77,ih]
    constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_sub_assoc,add_assoc] using h i
    · intro h
      exact ⟨by simpa using h 0,fun i => by simpa [add_sub_assoc,add_assoc] using h (i+1)⟩

theorem q79 (z : ℤ) (n : ℕ) (w : List Bool) :
    q62 z (q66 true n++w) ↔ 0≤z ∧ q62 (z+n) w := by
  induction n generalizing z with
  | zero => simp [q66];exact fun h => q63 h
  | succ n ih =>
    change (0≤z ∧ q62 (z+1) (q66 true n++w)) ↔ _
    rw [ih]
    have e : z+1+n=z+(n+1:ℕ) := by push_cast;ring
    rw [e];constructor
    · rintro ⟨hz,_,hw⟩;exact ⟨hz,hw⟩
    · rintro ⟨hz,hw⟩;exact ⟨hz,by omega,hw⟩

theorem q80 (z : ℤ) (n : ℕ) (w : List Bool) :
    q62 z (q66 false n++w) ↔ q62 (z-n) w := by
  induction n generalizing z with
  | zero => simp [q66]
  | succ n ih =>
    change (0≤z ∧ q62 (z+q57 false) (q66 false n++w)) ↔ _
    rw [ih];simp [q57,show z+-1-n=z-(n+1) by ring]
    exact fun h => by have := q63 h;omega

theorem q81 (r : q56) (z : ℤ) : q62 z (q67 r) ↔ q77 z r := by
  induction r generalizing z with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    simp only [q67,List.append_assoc,q79,q80,ih,q77]
    push_cast;ring_nf

def q82 (z : ℤ) : q56 → ℤ
  | [] => 0
  | (u,d)::r => (z+u+1) + q82 (z+u-d) r

theorem q83 (z : ℤ) (n : ℕ) (w : List Bool) :
    q65 z (q66 false n++w)=q65 (z-n) w := by
  induction n generalizing z with
  | zero => simp [q66]
  | succ n ih =>
    change 0+q65 (z-1) (q66 false n++w)=_
    rw [zero_add,ih];congr 1;push_cast;ring

theorem q84 (z : ℤ) (n : ℕ) (w : List Bool) :
    q65 z (q66 true (n+1)++false::w)=(z+(n+1))+q65 (z+(n+1)) (false::w) := by
  induction n generalizing z with
  | zero => simp [q66,q65,q57]
  | succ n ih =>
    change (if true=true ∧ (q66 true (n+1)++false::w).head?=some false then _ else _)+ _=_
    have hh : (q66 true (n+1)++false::w).head?=some true := by simp [q66,List.replicate_succ]
    have hn : ¬ (true=true ∧ (q66 true (n+1)++false::w).head?=some false) := by simp [hh]
    rw [if_neg hn,zero_add]
    change q65 (z+1) (q66 true (n+1)++false::w)=_
    rw [ih];push_cast;ring_nf

theorem q85 (r : q56) (z : ℤ) : q65 z (q67 r)=q82 z r := by
  induction r generalizing z with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    rw [q67,List.append_assoc]
    change q65 z (q66 true (u+1)++false::(q66 false d++q67 r))=_
    rw [q84]
    change _ + q65 _ (q66 false (d+1)++q67 r)=_
    rw [q83,ih,q82];push_cast;ring_nf

def q86 (b : Bool) (w : List Bool) := (w.takeWhile (· == b)).length

theorem q87 (b : Bool) (n : ℕ) (w : List Bool) (h : w.head?≠some b) :
    q86 b (q66 b n++w)=n := by
  unfold q86 q66
  rw [List.takeWhile_append_of_pos (by simp_all)]
  cases w <;> simp_all

theorem q88 (r : q56) : (q67 r).head? ≠ some false := by
  cases r with
  | nil => simp [q67]
  | cons p r => rcases p with ⟨u,d⟩;simp [q67,q66,List.replicate_succ]

theorem q89 : Function.Injective q67 := by
  intro r
  induction r with
  | nil => intro s h;cases s with
           | nil => rfl
           | cons p s => rcases p with ⟨u,d⟩;simp [q67,q66,List.replicate_succ] at h
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    intro s h;cases s with
    | nil => simp [q67,q66,List.replicate_succ] at h
    | cons q s =>
      obtain ⟨v,e⟩:=q
      simp only [q67,List.append_assoc] at h
      have hu := congrArg (q86 true) h
      rw [q87 _ _ _ (by simp [q66,List.replicate_succ]),q87 _ _ _ (by simp [q66,List.replicate_succ])] at hu
      have uv : u=v:=by omega
      subst v;have ht:=List.append_cancel_left h
      have hd:=congrArg (q86 false) ht
      rw [q87 _ _ _ (q88 r),q87 _ _ _ (q88 s)] at hd
      have de : d=e:=by omega
      subst e;rw [ih (List.append_cancel_left ht)]

theorem q90 (b : Bool) (w : List Bool) :
    ∃ n r, w=q66 b n++r ∧ r.head?≠some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases e : a=b
    · subst a;obtain ⟨n,r,h,hr⟩:=ih
      exact ⟨n+1,r,by simp [q66,List.replicate_succ,h],hr⟩
    · exact ⟨0,a::w,rfl,by simpa using e⟩

theorem q91 (w : List Bool) (first : w.head?≠some false) (last : w.getLast?≠some true) :
    ∃ r : q56, q67 r=w := by
  match w with
  | [] => exact ⟨[],rfl⟩
  | b::t =>
    have e : b=true := by cases b <;> simp_all
    subst b
    obtain ⟨u,v,et,hv⟩:=q90 true t
    have en : true::t=q66 true (u+1)++v := by simp [et,q66,List.replicate_succ]
    cases ev : v with
    | nil =>
      rw [en,ev] at last;simp [q66,List.replicate_succ'] at last
    | cons c v' =>
      have cf : c=false := by cases c <;> simp_all
      subst c
      obtain ⟨d,s,ev',hs⟩:=q90 false v'
      have eqn : true::t=q66 true (u+1)++q66 false (d+1)++s := by
        rw [en,ev,ev'];simp [q66,List.replicate_succ,List.append_assoc]
      have ends : s.getLast?≠some true := by
        intro q
        have ne : s≠[] := by intro es;simp [es] at q
        apply last;rw [eqn,List.getLast?_append_of_ne_nil _ ne];exact q
      obtain ⟨r,hr⟩:=q91 s hs ends
      exact ⟨(u,d)::r,by simpa [q67,hr] using eqn.symm⟩
termination_by w.length
decreasing_by
  have hl:=congrArg List.length eqn
  simp [q66] at hl;simp only [List.length_cons];omega

theorem q92 (w : List Bool) (hs : q62 0 w) (he : q58 w=0) :
    ∃ r : q56, q67 r=w := by
  apply q91
  · cases w with
    | nil => simp
    | cons b t => cases b with
      | false => have hn:=q63 hs.2;norm_num [q57] at hn
      | true => simp
  · intro h
    obtain ⟨l,eqn⟩ := List.getLast?_eq_some_iff.mp h
    have hp := (q64 0 w).mp hs l.length
    rw [eqn] at hp he
    simp [q57] at hp he;omega

end
end Conjectures.Rascoe

/-! # Encoding ascent and descent run endpoints

A q93 marks the last position of each run. At time t the number of
marks seen is the number of complete runs of that q93. Comparing the
two q93 prefixes is equivalent to comparing every pair of endpoints.
-/
namespace Conjectures.Rascoe
noncomputable section

def q93 : List ℕ → List Bool
  | [] => []
  | n::l => q66 false n++true::q93 l

@[simp] theorem q94 (l : List ℕ) : (q93 l).length=q68 l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [q93,q66,ih,List.count_replicate];omega

@[simp] theorem q95 (l : List ℕ) : (q93 l).count true=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [q93,q66,ih,List.count_replicate]

def q96 (a : ℕ) : List Bool → List ℕ
  | [] => []
  | false::w => q96 (a+1) w
  | true::w => a::q96 0 w

theorem q97 (a n : ℕ) (w : List Bool) : q96 a (q66 false n++w)=q96 (a+n) w := by
  induction n generalizing a with
  | zero => simp [q66]
  | succ n ih => change q96 (a+1) (q66 false n++w)=_;rw [ih];congr 1;omega

theorem q98 (l : List ℕ) : q96 0 (q93 l)=l := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [q93,q97,q96,ih]

theorem q99 : Function.Injective q93 := by
  intro a b h;simpa only [q98] using congrArg (q96 0) h

theorem q100 (a : ℕ) (w : List Bool) : q93 (q96 a (w++[true]))=q66 false a++w++[true] := by
  induction w generalizing a with
  | nil => simp [q96,q93]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [List.cons_append,q96,ih]
      simp [q66,List.replicate_succ',List.append_assoc]
    | true => simp [q96,q93,ih,q66,List.append_assoc]

theorem q101 (l : List ℕ) (h : l≠[]) : (q93 l).getLast?=some true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · simp [e,q93]
    · have endh:=ih e
      have ne : q93 l≠[] := by intro q;simp [q] at endh
      simp [q93,endh,List.getLast?_cons_of_ne_nil ne]

theorem q102 (l : List ℕ) (h : l≠[]) : (q93 l).dropLast++[true]=q93 l := by
  obtain ⟨v,ev⟩:=List.getLast?_eq_some_iff.mp (q101 l h)
  simp [ev]

theorem q103 (l : List ℕ) (i t : ℕ) (hi : i≤l.length) :
    i ≤ ((q93 l).take t).count true ↔ q68 (l.take i) ≤ t := by
  induction l generalizing i t with
  | nil => simp_all
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hl : i≤l.length := by simpa using hi
      by_cases ht : t ≤ a
      · have eqn : (q93 (a::l)).take t=q66 false t := by
          simp [q93,q66,List.take_append,List.take_replicate,min_eq_left ht,Nat.sub_eq_zero_of_le ht]
        simp [eqn,q66,List.count_replicate];omega
      · have hle : a+1≤t := by omega
        obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le hle
        have eqn : (q93 (a::l)).take (a+1+s)=q66 false a++true::(q93 l).take s := by
          simp [q93,q66,List.take_append,List.take_replicate,min_eq_right (by omega : a≤a+1+s),
            show a+1+s-a=s+1 by omega]
        have prior:=ih i s hl
        simp [eqn,q66,List.count_replicate] at *;omega

theorem q104 (u d : List ℕ) (len : u.length=d.length) :
    (∀ t : ℕ, ((q93 u).take t).count true ≤ ((q93 d).take t).count true) ↔
    ∀ j : ℕ, q68 (d.take j) ≤ q68 (u.take j) := by
  constructor
  · intro h j
    let i:=min j u.length
    have hi : i≤u.length:=Nat.min_le_right .. 
    have eu : u.take j=u.take i := by simp [i]
    have ed : d.take j=d.take i := by simp [i,len]
    rw [eu,ed]
    apply (q103 d i _ (len ▸ hi)).mp
    exact ((q103 u i _ hi).mpr le_rfl).trans (h _)
  · intro h t
    let i:=((q93 u).take t).count true
    have hi : i≤u.length := by
      rw [←q95];exact (List.take_sublist ..).count_le true
    apply (q103 d i t (len ▸ hi)).mpr
    exact (h i).trans ((q103 u i t hi).mp le_rfl)

end
end Conjectures.Rascoe

/-! # The peak-endpoint bijection

Pair the descent-run and ascent-run endpoint indicators at each position.
Both lanes end with a mark. Removing that last pair produces a two-colored
Motzkin q47. Prefix dominance is exactly the Dyck path condition.
-/
namespace Conjectures.Rascoe
noncomputable section

def q105 (r : q56) (w : List q40) : Prop :=
  q93 (r.map Prod.snd) = (w.map Prod.fst)++[true] ∧
  q93 (r.map Prod.fst) = (w.map Prod.snd)++[true]

theorem q106 {α β : Type*} {a b : List (α × β)}
    (h : a.map Prod.fst=b.map Prod.fst) (j : a.map Prod.snd=b.map Prod.snd) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨h₁,h₂⟩:=List.cons.inj h;obtain ⟨j₁,j₂⟩:=List.cons.inj j
      rw [Prod.ext h₁ j₁,ih h₂ j₂]

theorem q105.unique_runs {r s : q56} {w : List q40} (h : q105 r w) (j : q105 s w) : r=s :=
  q106 (q99 (h.2.trans j.2.symm)) (q99 (h.1.trans j.1.symm))

theorem q105.unique_word {r : q56} {w v : List q40} (h : q105 r w) (j : q105 r v) : w=v :=
  q106 (List.append_cancel_right (h.1.symm.trans j.1)) (List.append_cancel_right (h.2.symm.trans j.2))

theorem q105.lengths {r : q56} {w : List q40} (h : q105 r w) :
    q68 (r.map Prod.fst)=w.length+1 ∧ q68 (r.map Prod.snd)=w.length+1 := by
  constructor
  · simpa using congrArg List.length h.2
  · simpa using congrArg List.length h.1

theorem q107 (r : q56) (hr : r≠[]) (he : q69 r=0) : ∃ w, q105 r w := by
  let a:=q93 (r.map Prod.fst)
  let b:=q93 (r.map Prod.snd)
  have e : a.length=b.length := by
    simp only [a,b,q94]
    unfold q69 at he;omega
  let u:=a.dropLast
  let d:=b.dropLast
  have l : u.length=d.length := by simp [u,d,e]
  refine ⟨d.zip u,?_,?_⟩
  · rw [List.map_fst_zip l.symm.le];exact (q102 _ (by simpa using hr)).symm
  · rw [List.map_snd_zip l.le];exact (q102 _ (by simpa using hr)).symm

theorem q108 (w : List q40) :
    q42 w=((w.map Prod.fst).count true:ℤ)-((w.map Prod.snd).count true:ℤ) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> simp [q41,ih] <;> ring

theorem q105.balanced {r : q56} {w : List q40} (h : q105 r w) : q42 w=0 := by
  have e₁:=congrArg (List.count true) h.1
  have e₂:=congrArg (List.count true) h.2
  simp at e₁ e₂;rw [q108];omega

theorem q109 (w : List q40) (he : q42 w=0) : ∃ r : q56, q105 r w := by
  let a:=q96 0 (w.map Prod.snd++[true])
  let b:=q96 0 (w.map Prod.fst++[true])
  have ha : q93 a=w.map Prod.snd++[true] := by simpa [a,q66] using q100 0 (w.map Prod.snd)
  have hb : q93 b=w.map Prod.fst++[true] := by simpa [b,q66] using q100 0 (w.map Prod.fst)
  have e₁:=congrArg (List.count true) ha
  have e₂:=congrArg (List.count true) hb
  simp at e₁ e₂;rw [q108] at he
  have eqn : a.length=b.length:=by omega
  exact ⟨a.zip b, by simpa [List.map_snd_zip eqn.symm.le] using hb,
    by simpa [List.map_fst_zip eqn.le] using ha⟩

theorem q110 (z : ℤ) (w : List q40) :
    q46 z w ↔ ∀ i : ℕ, 0 ≤ z+q42 (w.take i) := by
  induction w generalizing z with
  | nil => simp [q46]
  | cons b w ih =>
    rw [q46,ih];constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_assoc] using h i
    · intro h;exact ⟨by simpa using h 0, fun i => by simpa [add_assoc] using h (i+1)⟩

theorem q105.safe_iff {r : q56} {w : List q40} (h : q105 r w) :
    q77 0 r ↔ q46 0 w := by
  let u:=r.map Prod.fst
  let d:=r.map Prod.snd
  let all:=w++[(true,true)]
  have a : q93 u=all.map Prod.snd := by simpa [u,all] using h.2
  have b : q93 d=all.map Prod.fst := by simpa [d,all] using h.1
  have full : q46 0 all ↔ q46 0 w := by simp [all,q49,q46,h.balanced,q41]
  rw [←full,q78,q110]
  have main:=q104 u d (by simp [u,d])
  simp only [a,b,← List.map_take] at main
  simp only [zero_add,q108,sub_nonneg,Int.ofNat_le] 
  simpa [u,d,q69,List.map_take] using main.symm

end
end Conjectures.Rascoe

/-! # Preservation of the peak-q58 statistic

Each completed down-run contributes one to all subsequent Motzkin heights.
Each completed up-run subtracts one. Summing those contributions gives the
sum of the Dyck peak heights minus its q139.
-/
namespace Conjectures.Rascoe
noncomputable section

def q111 (z : ℤ) : List Bool → ℤ
  | [] => 0
  | b::w => z+q111 (z+(if b then 1 else 0)) w

def q112 (z : ℤ) : List q40 → ℤ
  | [] => 0
  | a::w => z+q112 (z+q41 a) w

theorem q113 (u d : ℤ) (w : List q40) :
    q112 (d-u) w=q111 d (w.map Prod.fst)-q111 u (w.map Prod.snd) := by
  induction w generalizing u d with
  | nil => simp [q112,q111]
  | cons p w ih =>
    rcases p with ⟨l,r⟩
    change d-u+q112 (d-u+q41 (l,r)) w = d+q111 _ _-(u+q111 _ _)
    rw [show d-u+q41 (l,r)=(d+(if l then 1 else 0))-(u+(if r then 1 else 0)) by unfold q41;ring,ih];ring

theorem q114 (z : ℤ) (w t : List q40) :
    q112 z (w++t)=q112 z w+q112 (z+q42 w) t := by
  induction w generalizing z with
  | nil => simp [q112]
  | cons p w ih => simp [q112,ih,add_assoc]

theorem q115 (z : ℤ) (n : ℕ) (t : List Bool) :
    q111 z (q66 false n++t)=n*z+q111 z t := by
  induction n with
  | zero => simp [q66]
  | succ n ih => change z+q111 (z+0) (q66 false n++t)=_
                 rw [add_zero,ih];push_cast;ring

def q116 (j : ℤ) : List ℕ → ℤ
  | [] => 0
  | a::l => (a+1:ℕ)*j + q116 (j+1) l

theorem q117 (j : ℤ) (l : List ℕ) : q111 j (q93 l)=q116 j l := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => simp [q93,q115,q111,q116,ih];ring

theorem q118 (r : q56) (z j : ℤ) : q82 z r =
    q68 (r.map Prod.fst) + (q116 j (r.map Prod.snd)-q116 j (r.map Prod.fst)) +
    (r.length:ℤ)*z + (r.length+j-1)*q69 r := by
  induction r generalizing z j with
  | nil => simp [q82,q116]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    simp only [q82,List.map_cons,Prod.fst,Prod.snd,q71,q116,List.length_cons,
      q73,ih (z+u-d) (j+1)]
    push_cast;ring

theorem q36.cost_profile (m : q36) (h : ℕ) :
    (m.cost h:ℤ) = (m.steps.length+1:ℕ)+2*(q112 h m.steps+h) := by
  induction m generalizing h with
  | point => simp [q36.cost,q36.steps,q112];ring
  | flat c m ih => simp [q36.cost,q36.steps,q112,q41,ih];ring
  | arch u t hu ht =>
    simp [q36.cost,q36.steps,q112,q114,q41,u.exc.2,hu (h+1),ht h];ring

theorem q105.peak_cost {r : q56} {m : q36} (h : q105 r m.steps) :
    (m.cost 0:ℤ) = 2*q65 0 (q67 r) - q68 (r.map Prod.fst) := by
  let all:=m.steps++[(true,true)]
  have a : all.map Prod.snd=q93 (r.map Prod.fst) := by simpa [all] using h.2.symm
  have b : all.map Prod.fst=q93 (r.map Prod.snd) := by simpa [all] using h.1.symm
  have area:=q113 0 0 all
  rw [a,b,q117,q117] at area
  have he : q69 r=0 := by simp [q69,h.lengths.1,h.lengths.2]
  simp [all,q114,q112,h.balanced] at area
  have pp:=q118 r 0 0
  rw [q85,he] at *
  have cost:=m.cost_profile 0
  have len:=h.lengths.1
  push_cast at *
  linarith

end
end Conjectures.Rascoe

/-! # The original indexed Boolean definition of a Dyck path

The step function, partial heights, peak-q58 statistic and finite count
are those in the proposed LeftToSolve statement. The comparisons below
connect their finite-index definitions to the run decomposition.
-/
namespace Conjectures.Rascoe
open Finset
noncomputable section

export OMA.S_oeis_a226729 (step ht IsDyck peakSum T)

def q119 (w : List Bool) (i : ℕ) : ℤ := ((w[i]?).map q57).getD 0

theorem q120 {m : ℕ} (w : Fin m → Bool) (i : ℕ) : q119 (List.ofFn w) i=step w i := by
  by_cases h : i < m
  · simp [q119,step,h,List.getElem?_eq_getElem (show i < (List.ofFn w).length by simpa),q57]
  · simp [q119,step,h,List.getElem?_eq_none (show (List.ofFn w).length ≤ i by simpa using Nat.le_of_not_gt h)]

theorem q121 (w : List Bool) (i : ℕ) :
    q58 (w.take (i+1))=q58 (w.take i)+q119 w i := by
  by_cases h : i < w.length
  · rw [List.take_succ_eq_append_getElem h,q61,q119,List.getElem?_eq_getElem h]
    simp
  · have le := Nat.le_of_not_gt h
    simp [List.take_of_length_le le,List.take_of_length_le (by omega : w.length ≤ i+1),
      q119,List.getElem?_eq_none le]

theorem q122 {m : ℕ} (w : Fin m → Bool) (i : ℕ) : ht w i = q58 ((List.ofFn w).take i) := by
  induction i with
  | zero => simp [ht]
  | succ i ih => rw [ht,sum_range_succ,← ht,ih,q121,q120]

theorem q123 {m : ℕ} (w : Fin m → Bool) :
    IsDyck w ↔ q62 0 (List.ofFn w) ∧ q58 (List.ofFn w)=0 := by
  simp only [IsDyck,q122,mem_range,q64,zero_add,List.take_of_length_le (show (List.ofFn w).length ≤ m by simp)]
  constructor
  · rintro ⟨h,e⟩;refine ⟨fun i => ?_,e⟩
    by_cases hi : i < m+1
    · exact h i hi
    · rw [List.take_of_length_le (by simp;omega),e]
  · rintro ⟨h,e⟩;exact ⟨fun i _=>h i,e⟩

theorem q124 (w : List Bool) (z : ℤ) :
    q65 z w = ∑ j∈range w.length,
      if q119 w j=1 ∧ q119 w (j+1)= -1 then z+q58 (w.take (j+1)) else 0 := by
  induction w generalizing z with
  | nil => simp [q65]
  | cons b w ih =>
    rw [List.length_cons,sum_range_succ',q65,ih]
    have head (b : Bool) (w : List Bool) : (q119 (b::w) 0=1 ∧ q119 (b::w) 1= -1) ↔ b=true ∧ w.head?=some false := by
      cases b <;> cases w with
      | nil => decide
      | cons a w => cases a <;> simp [q119,q57]
    simp only [head b w]
    have rest (j : ℕ) : q119 (b::w) (j+1)=q119 w j := rfl
    simp only [rest,List.take_succ_cons,q60]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl;intro i hi
      split_ifs <;> ring
    · split_ifs with h
      · rw [h.1];simp [q57]
      · rfl

theorem q125 {m : ℕ} (w : Fin m → Bool) : peakSum w=q65 0 (List.ofFn w) := by
  simp only [q124,List.length_ofFn,q120,zero_add,← q122,peakSum]

theorem q126 (l : List ℕ) : l.length ≤ q68 l := by
  induction l with
  | nil => simp
  | cons a l ih => simp;omega

theorem q127 (r : q56) (z : ℤ) :
    q82 z r ≤ (r.length:ℤ)*(z+q68 (r.map Prod.fst)-r.length+1) := by
  induction r generalizing z with
  | nil => simp [q82]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    have hr:=ih (z+u-d)
    have hle : (r.length:ℤ) ≤ q68 (r.map Prod.fst) := by
      exact_mod_cast (by simpa only [List.length_map] using q126 (r.map Prod.fst) :
        r.length ≤ q68 (r.map Prod.fst))
    simp only [q82,List.map_cons,Prod.fst,q71,List.length_cons]
    push_cast;nlinarith [mul_nonneg (Int.natCast_nonneg r.length) (Int.natCast_nonneg d)]

theorem q128 (r : q56) :
    4*q65 0 (q67 r) ≤ ((q68 (r.map Prod.fst):ℤ)+1)^2 := by
  have h:=q127 r 0
  rw [q85];nlinarith [sq_nonneg ((q68 (r.map Prod.fst):ℤ)+1-2*r.length)]

theorem q129 (r : q56) (z : ℤ) (hz : q77 z r) :
    q68 (r.map Prod.fst) ≤ q82 z r := by
  induction r generalizing z with
  | nil => simp [q82]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    have h:=ih _ hz.2
    have pos:=hz.1
    simp [q82];omega

end
end Conjectures.Rascoe

/-! # The weight-preserving bijection with ordinary Dyck q144

Each forest produces a unique physical up/down word. Every Dyck word is
obtained exactly once. Its weight is twice the peak-q58 sum minus
the q139; the extremal peak bound recovers Rascoe's q147.
-/
namespace Conjectures.Rascoe
open Finset
noncomputable section

def q130 (m : q36) : q56 := (q109 m.steps m.exc.2).choose

theorem q131 (m : q36) : q105 (q130 m) m.steps :=
  (q109 m.steps m.exc.2).choose_spec

def q132 : q7 → q56
  | .nil => []
  | .node c s => q130 (q37 c s)

def q133 (f : q7) := q67 (q132 f)

theorem q134 (m : q36) : q130 m≠[] := by
  intro h
  have e:=(q131 m).lengths.1
  simp [h] at e

theorem q135 : Function.Injective q130 := by
  intro a b e
  have h : q105 (q130 b) a.steps := e ▸ q131 a
  exact q36.steps_injective (h.unique_word (q131 b))

theorem q136 : Function.Injective q133 := by
  intro f g h
  have eqn := q89 h
  cases f with
  | nil =>
    cases g with
    | nil => rfl
    | node c s => exact False.elim (q134 (q37 c s) eqn.symm)
  | node c s =>
    cases g with
    | nil => exact False.elim (q134 (q37 c s) eqn)
    | node a b =>
      have e : q37 c s=q37 a b:=q135 eqn
      have hh := congrArg q36.pair e
      rw [q38,q38] at hh
      cases hh;rfl

theorem q137 (f : q7) : q62 0 (q133 f) ∧ q58 (q133 f)=0 := by
  cases f with
  | nil => exact ⟨le_rfl,rfl⟩
  | node c s =>
    let m:=q37 c s
    have h:=q131 m
    change q62 0 (q67 (q130 m)) ∧ q58 (q67 (q130 m))=0
    rw [q81,q75]
    exact ⟨h.safe_iff.mpr m.exc.1,by simp [q69,h.lengths.1,h.lengths.2]⟩

theorem q138 (w : List Bool) (hs : q62 0 w) (he : q58 w=0) :
    ∃ f : q7, q133 f=w := by
  obtain ⟨r,rfl⟩:=q92 w hs he
  by_cases hr : r=[]
  · subst r;exact ⟨.nil,rfl⟩
  rw [q75] at he
  obtain ⟨v,hv⟩:=q107 r hr he
  obtain ⟨m,hm⟩:=q55 v ⟨hv.safe_iff.mp ((q81 ..).mp hs),hv.balanced⟩
  have eqr := (q131 m).unique_runs (hm ▸ hv : q105 r m.steps)
  exact ⟨q10 m.pair,by
    change q67 (q130 (q37 m.pair.1 m.pair.2))=q67 r
    rw [q39,eqr]⟩

def q139 (f : q7) := q68 ((q132 f).map Prod.fst)

theorem q140 (f : q7) : (q133 f).length=2*q139 f := by
  have h:=(q137 f).2;change q58 (q67 (q132 f))=0 at h
  rw [q75,q69] at h
  rw [q133,q76,q139];omega

theorem q141 (f : q7) :
    (f.cost q33 0:ℤ)=2*q65 0 (q133 f)-q139 f := by
  cases f with
  | nil => simp [q7.cost,q133,q132,q67,q65,q139]
  | node c s =>
    let m:=q37 c s
    have e : q10 m.pair=.node c s := by rw [show m.pair=(c,s) from q38 c s];rfl
    have co:=m.cost_pair 0
    rw [e] at co
    exact (congrArg (fun n : ℕ => (n:ℤ)) co).trans (q131 m).peak_cost

theorem q142 (f : q7) : (q139 f:ℤ) ≤ q65 0 (q133 f) := by
  have h:=(q81 (q132 f) 0).mp (q137 f).1
  exact (q85 (q132 f) 0) ▸ q129 _ _ h

theorem q143 (f : q7) : 4*q65 0 (q133 f) ≤ ((q139 f:ℤ)+1)^2 :=
  q128 _

open Classical in
def q144 (m k : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin (2*m) → Bool)).filter (fun w => IsDyck w ∧ peakSum w=k)).image List.ofFn

theorem q145 (m k : ℕ) : (q144 m k).card=T m k := by
  rw [q144,card_image_of_injective _ List.ofFn_injective];rfl

theorem q146 {m k : ℕ} {w : List Bool} : w ∈ q144 m k ↔
    w.length=2*m ∧ q62 0 w ∧ q58 w=0 ∧ q65 0 w=k := by
  classical
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    obtain ⟨hd,hp⟩:=(mem_filter.mp hv).2
    obtain ⟨hs,he⟩:=(q123 v).mp hd
    exact ⟨List.length_ofFn,hs,he,q125 v ▸ hp⟩
  · rintro ⟨len,hs,he,hp⟩
    let v : Fin (2*m) → Bool := fun i => w[i.val]'(by simpa only [len] using i.isLt)
    have ex : List.ofFn v=w := by
      apply List.ext_getElem
      · simp [len]
      · intro i hi hj;simp [v]
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(q123 v).mpr ?_,?_⟩,ex⟩
    · simpa [ex] using And.intro hs he
    · simpa [q125,ex] using hp

end
end Conjectures.Rascoe

/-! # A226729 · Compositions, a continued fraction, and sums of Dyck peak heights

Rascoe's continued fraction counts words of positive odd parts in two colors.
A level may rise by at most one and carries weight 1, 1, 3, 3, 5, 5, ...
Pairing levels gives a two-colored Motzkin q47. Pairing the endpoints
of the up-runs and down-runs of an ordinary Dyck path gives the same q47.
The common weight equals twice the sum of the peak heights minus the
q139. Maximizing the peak sum over the number of q65 gives the
square-root q147 in the original formula.

Source: https://oeis.org/A226729
-/
namespace Conjectures.Rascoe
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def q147 (n : ℕ) : ℕ := ⌊((n:ℝ)-Real.sqrt (2*(n:ℝ)-1))/2⌋.toNat

theorem q148 (n i : ℕ) : i ≤ q147 n ↔ 2*i ≤ n ∧ 2*n ≤ (n-2*i)^2+1 := by
  let q:ℝ:=Real.sqrt (2*(n:ℝ)-1)
  have qn : 0 ≤ q:=Real.sqrt_nonneg _
  have qle : q ≤ n:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩
  have non : 0 ≤ ((n:ℝ)-q)/2:=by linarith
  have flo : (q147 n:ℤ)=⌊((n:ℝ)-q)/2⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr non)
  have char : i ≤ q147 n ↔ (i:ℝ) ≤ ((n:ℝ)-q)/2 := by
    rw [← Int.ofNat_le,flo,Int.le_floor];norm_cast
  rw [char]
  constructor
  · intro hi
    have a : (2:ℝ)*i ≤ n:=by linarith
    have b : 2*i ≤ n:=by exact_mod_cast a
    have sq := (Real.sqrt_le_iff.mp (show q ≤ (n:ℝ)-2*i by linarith)).2
    refine ⟨b,?_⟩
    exact_mod_cast (show (2:ℝ)*n ≤ ((n-2*i:ℕ):ℝ)^2+1 by rw [Nat.cast_sub b];push_cast;linarith)
  · rintro ⟨a,b⟩
    have hp : (2:ℝ)*i ≤ n := by exact_mod_cast a
    have qs : q ≤ (n:ℝ)-2*i := by
      apply Real.sqrt_le_iff.mpr;refine ⟨by linarith,?_⟩
      have br : (2:ℝ)*n ≤ ((n-2*i:ℕ):ℝ)^2+1:=by exact_mod_cast b
      rw [Nat.cast_sub a] at br;push_cast at br;linarith
    linarith

theorem q149 (n : ℕ) : (q14 q33 0 n).image q133 =
    (range (q147 n+1)).biUnion (fun i => q144 (n-2*i) (n-i)) := by
  ext w
  rw [mem_image,mem_biUnion]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have co:=q141 f
    rw [q15.mp hf] at co
    let m:=q139 f
    let i:ℕ:=(q65 0 (q133 f)-(m:ℤ)).toNat
    have ei : (i:ℤ)=q65 0 (q133 f)-m:=Int.toNat_of_nonneg (sub_nonneg.mpr (q142 f))
    have eqn : n=m+2*i := by
      exact_mod_cast (show (n:ℤ)=m+2*i by dsimp [m] at *;omega)
    have sub : n-2*i=m:=by omega
    have bound : 2*n ≤ m^2+1 := by
      exact_mod_cast (show 2*(n:ℤ) ≤ (m:ℤ)^2+1 by dsimp [m];nlinarith [q143 f])
    refine ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr ((q148 n i).mpr ⟨by omega,sub ▸ bound⟩)),?_⟩
    rw [sub,q146]
    obtain ⟨hs,he⟩:=q137 f
    exact ⟨q140 f,hs,he,by omega⟩
  · rintro ⟨i,hi,hw⟩
    obtain ⟨len,hs,he,hp⟩:=q146.mp hw
    obtain ⟨f,rfl⟩:=q138 w hs he
    have hle := ((q148 n i).mp (Nat.lt_succ_iff.mp (mem_range.mp hi))).1
    have m:=q140 f
    have co:=q141 f
    exact ⟨f,q15.mpr (by omega),rfl⟩

theorem rascoe_triangle (n : ℕ) :
    a n=∑ i∈range (q147 n+1),(T (n-2*i) (n-i):ℚ) := by
  have hc := congrArg Finset.card (q149 n)
  rw [card_image_of_injective _ q136,card_biUnion] at hc
  · simp only [q145] at hc
    rw [q35,q25,card_image_of_injective _ (q7.word_injective _)]
    exact_mod_cast hc
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have il:=((q148 n i).mp (Nat.lt_succ_iff.mp (mem_range.mp hi))).1
    have jl:=((q148 n j).mp (Nat.lt_succ_iff.mp (mem_range.mp hj))).1
    have a:=(q146.mp wi).1;have b:=(q146.mp wj).1
    apply hne;omega

/-- A level encodes its odd part and its color. Only the second color can
move up to a strictly larger part, which then has the first color. -/
theorem q150 (i j : ℕ) : j ≤ i + 1 ↔ q33 j + 1 ≤ q33 i + 1 ∨
    i % 2 = 1 ∧ j % 2 = 0 ∧ q33 j + 1 = q33 i + 1 + 2 := by unfold q33; omega

end
end Conjectures.Rascoe

theorem OMA.solution : type_of% @OMA.S_oeis_a226729.main := Conjectures.Rascoe.rascoe_triangle
