import OMAReductions.R_oeis_a374242_R1
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# A determinant-one magnitude in dimension 12t+14

Fold the off-diagonal distance into three arithmetic progressions and exchange the
last two values. Stride-three row differences and a unit triangular column operation
leave a ten-by-ten border. We certify its affine dependence on t on the nonnegative
quadrant and exhibit an integral inverse for every t. This eliminates the entire
residue class 2 modulo 12 from the registered even-dimensional reduction.
-/

namespace FoldedToeplitz
open Finset Matrix

/-- Off-diagonal values with the last two distances exchanged. -/
private def weight (t : ℕ) (d : ℕ) : ℤ :=
  let a : ℤ := 8*(t:ℤ)+9
  let q : ℤ := (d/3 : ℕ)
  if d=0 then 1 else if d=12*t+12 then q+1 else if d=12*t+13 then q else
    if d%3=0 then q else if d%3=1 then a-q else a+1+q

private def dist (i j : ℕ) := if i ≤ j then j-i else i-j

private def row (t i j : ℕ) : ℤ :=
  let v := fun s => weight t (dist s j)
  if i<6 then v i else v i-2*v (i-3)+v (i-6)

private def edgeIdx (t b : ℕ) := if b<8 then b else 12*t+b+4

private def twist (j k : ℕ) : ℤ :=
  if k<j then 0 else if (k-j)%12=0 then 1 else if (k-j)%12=6 then -1 else 0

private theorem past (t d : ℕ) (h : d+6 < 12*t+12) :
    weight t (d+6) - 2*weight t (d+3) + weight t d = (if d=0 then 1 else 0) := by
  unfold weight
  simp only [show ¬d+6=0 by omega, show ¬d+3=0 by omega,
    show ¬d+6=12*t+12 by omega, show ¬d+3=12*t+12 by omega,
    show ¬d=12*t+12 by omega, show ¬d+6=12*t+13 by omega,
    show ¬d+3=12*t+13 by omega, show ¬d=12*t+13 by omega, if_false,
    show (d+6)%3=d%3 by omega, show (d+3)%3=d%3 by omega,
    show (d+6)/3=d/3+2 by omega, show (d+3)/3=d/3+1 by omega, Nat.cast_add]
  split_ifs <;> push_cast <;> omega

private theorem center (t a : ℕ) (ha : a ≤ 6) :
    weight t (6-a) - 2*weight t (dist 3 a) + weight t a =
      (if a=6 then 1 else 0) + (if a=0 then 1 else 0) := by
  interval_cases a <;> norm_num [weight,dist] <;> omega

theorem interior (t i k : ℕ) (hi : 8 ≤ i) (he : i < 12*t+12) (hk : k<12*t+14) :
    row t i k = (if k=i then 1 else 0) + (if k=i-6 then 1 else 0) := by
  simp only [row,show ¬i<6 by omega,if_false]
  by_cases hr : i ≤ k
  · have h := past t (k-i) (by omega)
    simp only [dist,if_pos hr,if_pos (show i-3 ≤ k by omega),if_pos (show i-6 ≤ k by omega),
      show k-(i-3)=k-i+3 by omega,show k-(i-6)=k-i+6 by omega]
    split_ifs at * <;> omega
  by_cases hl : k ≤ i-6
  · have h := past t (i-6-k) (by omega)
    have de (a b : ℕ) (h : b ≤ a) : dist a b = a-b := by unfold dist; split <;> omega
    rw [de _ _ (by omega), de _ _ (by omega), de _ _ hl,
      show i-k=(i-6-k)+6 by omega, show i-3-k=(i-6-k)+3 by omega]
    split_ifs at * <;> omega
  · let a := k-(i-6)
    have h := center t a (by dsimp [a]; omega)
    have h₁ : dist i k=6-a := by unfold dist a; split <;> omega
    have h₂ : dist (i-3) k=dist 3 a := by unfold dist a; split_ifs <;> omega
    have h₃ : dist (i-6) k=a := by unfold dist a; split <;> omega
    rw [h₁,h₂,h₃,h]
    dsimp [a]; split_ifs <;> omega

theorem cancelTwist (j i : ℕ) (h : 6 ≤ i) :
    twist j i + twist j (i-6) = (if i=j then 1 else 0) := by
  unfold twist
  split_ifs <;> omega

private def raw (t : ℕ) : Matrix (Fin (12*t+14)) (Fin (12*t+14)) ℤ :=
  fun i j => weight t (dist i.val j.val)

private def compressed (t : ℕ) (i j : ℕ) : ℤ :=
  ∑ k ∈ range (12*t+14), row t i k * twist j k

theorem interior_id (t i j : ℕ) (hi : 8 ≤ i) (he : i < 12*t+12) :
    compressed t i j = (if i=j then 1 else 0) := by
  unfold compressed
  have eq (k : ℕ) (hk : k ∈ range (12*t+14)) := interior t i k hi he (mem_range.mp hk)
  simp_rw [sum_congr rfl (fun k hk => congrArg (· * twist j k) (eq k hk)),
    add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  simp only [sum_ite_eq',mem_range,show i<12*t+14 by omega,show i-6<12*t+14 by omega,if_true]
  exact cancelTwist j i (by omega)

private theorem rowOp (t : ℕ) :
    ∃ L : Matrix (Fin (12*t+14)) (Fin (12*t+14)) ℤ,
      ∀ i j, (L * raw t) i j = row t i.val j.val := by
  let sub (i : Fin (12*t+14)) (k : ℕ) : Fin (12*t+14) := ⟨i.val-k,by have := i.isLt; omega⟩
  let L : Matrix (Fin (12*t+14)) (Fin (12*t+14)) ℤ := fun i k =>
    (if k=i then 1 else 0) + (if i.val<6 then 0 else
      (if k=sub i 3 then -2 else 0) + (if k=sub i 6 then 1 else 0))
  refine ⟨L,?_⟩
  intro i j
  rw [Matrix.mul_apply]
  by_cases h : i.val<6 <;>
    simp [L,h,row,add_mul,Finset.sum_add_distrib,ite_mul,raw,sub] <;> ring

/-- A unimodular ten-by-ten border makes the original matrix unimodular. -/
theorem det_of_border (t : ℕ)
    (border : Matrix (Fin 10) (Fin 10) ℤ)
    (cert : ∀ i j : Fin 10, compressed t (edgeIdx t i.val) (edgeIdx t j.val) = border i j)
    (hu : IsUnit border.det) : IsUnit (raw t).det := by
  classical
  let n := 12*t+14
  let e : Fin 10 ↪ Fin n := ⟨fun i => ⟨edgeIdx t i.val,by
    dsimp [edgeIdx,n]; have := i.isLt; split_ifs <;> omega⟩, by
    intro i j h
    have hh := congrArg Fin.val h
    change edgeIdx t i.val=edgeIdx t j.val at hh
    apply Fin.ext
    dsimp [edgeIdx] at hh
    split_ifs at hh <;> omega⟩
  let P (i : Fin n) := i∈Set.range e
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => compressed t i.val j.val
  have idrow (i : Fin n) (hi : ¬P i) (j : Fin n) : M i j = if i=j then 1 else 0 := by
    have hv := i.isLt
    change i.val<12*t+14 at hv
    have h₁ : 8 ≤ i.val := by
      by_contra! h
      apply hi
      exact ⟨⟨i.val,by omega⟩,Fin.ext (if_pos h)⟩
    have h₂ : i.val<12*t+12 := by
      by_contra! h
      apply hi
      refine ⟨⟨i.val-12*t-4,by omega⟩,?_⟩
      apply Fin.ext
      change edgeIdx t (i.val-12*t-4)=i.val
      simp [edgeIdx,show ¬i.val-12*t-4<8 by omega]; omega
    simpa [M,Fin.ext_iff] using interior_id t i.val j.val h₁ h₂
  have tri := Matrix.twoBlockTriangular_det M P (fun i hi j hj => by
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    rw [idrow i hi,if_neg hn])
  have bottom : M.toSquareBlockProp (fun i => ¬P i) = 1 := by
    ext i j
    change M i.val j.val = _
    simp [idrow _ i.property,Matrix.one_apply,Subtype.ext_iff]
  let eqv : Fin 10 ≃ {i : Fin n // P i} := Equiv.ofInjective e e.injective
  have top : (M.toSquareBlockProp P).submatrix eqv eqv = border := by
    ext i j
    exact cert i j
  have hdet : IsUnit M.det := by
    rw [tri,bottom,Matrix.det_one,mul_one]
    letI : Fintype {i : Fin n // P i} := Subtype.fintype P
    have ht := Matrix.det_submatrix_equiv_self eqv (M.toSquareBlockProp P)
    rw [top] at ht
    exact (congrArg IsUnit ht).mp hu
  obtain ⟨L,hl⟩ := rowOp t
  let Q : Matrix (Fin n) (Fin n) ℤ := fun i j => twist j.val i.val
  have fac : (L * raw t) * Q = M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hl]
    exact Fin.sum_univ_eq_sum_range (fun k => row t i.val k * twist j.val k) _
  rw [← fac,Matrix.det_mul,Matrix.det_mul] at hdet
  exact isUnit_of_dvd_unit ⟨L.det * Q.det, by ring⟩ hdet

end FoldedToeplitz

namespace FoldedToeplitz
open OMA.S_oeis_a374242

private def label (t k : ℕ) : ℕ :=
  if k%3=0 then 8*t+8-k/3 else if k%3=1 then 8*t+9+k/3 else k/3

private noncomputable def unswapped (t : ℕ) : Equiv.Perm (Fin (12*t+13)) :=
  Equiv.ofBijective (fun k => ⟨label t k.val, by
    have := k.isLt
    unfold label
    split_ifs <;> omega⟩) (Finite.injective_iff_bijective.mp (by
      intro i j h
      have h' := congrArg Fin.val h
      change label t i.val = label t j.val at h'
      have := i.isLt
      have := j.isLt
      apply Fin.ext
      unfold label at h'
      split_ifs at h' <;> omega))

private noncomputable def witness (t : ℕ) : Equiv.Perm (Fin (12*t+13)) :=
  (Equiv.swap ⟨12*t+11,by omega⟩ ⟨12*t+12,by omega⟩).trans (unswapped t)

private theorem witness_weight (t d : ℕ) (hd : 0 < d) (hi : d < 12*t+14) :
    ((witness t ⟨d-1,by omega⟩).val : ℤ) + 1 = weight t d := by
  simp only [witness, Equiv.trans_apply, unswapped, Equiv.ofBijective_apply, Equiv.swap_apply_def]
  have e₁ : (⟨d-1,by omega⟩ : Fin (12*t+13)) = ⟨12*t+11,by omega⟩ ↔ d=12*t+12 := by
    rw [Fin.ext_iff]; dsimp; omega
  have e₂ : (⟨d-1,by omega⟩ : Fin (12*t+13)) = ⟨12*t+12,by omega⟩ ↔ d=12*t+13 := by
    rw [Fin.ext_iff]; dsimp; omega
  by_cases h₁ : d=12*t+12
  · rw [if_pos (e₁.mpr h₁)]
    change (label t (12*t+12) : ℤ)+1=weight t d
    dsimp only [label,weight]
    split_ifs <;> omega
  by_cases h₂ : d=12*t+13
  · rw [if_neg (mt e₁.mp h₁),if_pos (e₂.mpr h₂)]
    change (label t (12*t+11) : ℤ)+1=weight t d
    dsimp only [label,weight]
    split_ifs <;> omega
  · rw [if_neg (mt e₁.mp h₁),if_neg (mt e₂.mp h₂)]
    change (label t (d-1) : ℤ)+1=weight t d
    dsimp only [label,weight]
    split_ifs <;> omega

theorem has_toeplitz_witness (t : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((12*t+14)-1)), toep (n := 12*t+14) σ = raw t := by
  refine ⟨witness t,?_⟩
  ext i j
  have hk : ((i.val : ℤ) - j.val).natAbs = dist i.val j.val := by
    unfold dist
    split <;> omega
  have bound : dist i.val j.val < 12*t+14 := by
    have := i.isLt
    have := j.isLt
    unfold dist
    split <;> omega
  simp only [toep,Matrix.of_apply,hk,raw]
  split_ifs with h h'
  · simp [h,weight]
  · exact witness_weight t _ (by omega) bound
  · omega

end FoldedToeplitz

namespace FoldedToeplitz

/-- The linear form c + a*x + b*y on the nonnegative quadrant. -/
private structure Form where
  c : ℤ
  a : ℤ
  b : ℤ
deriving DecidableEq, Repr, Inhabited

namespace Form
private def val (v : Form) (x y : ℕ) : ℤ := v.c + v.a*x + v.b*y
private def lit (c : ℤ) : Form := ⟨c,0,0⟩
private def add (u v : Form) : Form := ⟨u.c+v.c,u.a+v.a,u.b+v.b⟩
private def scale (m : ℤ) (u : Form) : Form := ⟨m*u.c,m*u.a,m*u.b⟩
private def quo (v : Form) (k : ℕ) : Form := ⟨v.c/k,v.a/k,v.b/k⟩
private def validQuo (v : Form) (k : ℕ) : Prop := 0 < k ∧ v.a = (v.a/k)*k ∧ v.b = (v.b/k)*k
private instance (v : Form) (k : ℕ) : Decidable (validQuo v k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private def sign (v : Form) : Option Bool :=
  if 0 ≤ v.c ∧ 0 ≤ v.a ∧ 0 ≤ v.b then some true else
  if v.c < 0 ∧ v.a ≤ 0 ∧ v.b ≤ 0 then some false else none

theorem sign_ok (v : Form) (x y : ℕ) (p : Bool) (h : sign v = some p) :
    decide (0 ≤ v.val x y) = p := by
  unfold sign at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    subst p
    simp only [decide_eq_true_eq]
    unfold val
    exact add_nonneg (add_nonneg hs.1 (mul_nonneg hs.2.1 (by positivity)))
      (mul_nonneg hs.2.2 (by positivity))
  · split at h
    · rename_i hs
      simp only [Option.some.injEq] at h
      subst p
      simp only [decide_eq_false_iff_not,not_le]
      unfold val
      have h₁ := mul_nonpos_of_nonpos_of_nonneg hs.2.1 (Nat.cast_nonneg x)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hs.2.2 (Nat.cast_nonneg y)
      linarith [hs.1]
    · contradiction

theorem divide_ok (v : Form) (k x y : ℕ) (h : v.validQuo k) :
    v.val x y / k = (v.quo k).val x y ∧ v.val x y % k = v.c % k := by
  obtain ⟨hk,ha,hb⟩ := h
  have he : v.val x y = v.c + ((v.a/k)*x+(v.b/k)*y)*(k:ℤ) := by
    unfold val
    conv_lhs => rw [ha,hb]
    ring
  have hn : (k:ℤ) ≠ 0 := by omega
  rw [he]
  constructor
  · rw [Int.add_mul_ediv_right _ _ hn]
    unfold quo val
    ring
  · exact Int.add_mul_emod_self_right _ _ _
end Form

private inductive Term where
  | literal (f : Form)
  | plus (u v : Term)
  | times (m : ℤ) (u : Term)
  | div (k : ℕ) (u : Term)
  | mod (k : ℕ) (u : Term)
  | branch (test yes no : Term)
deriving Inhabited

namespace Term
private def value (x y : ℕ) : Term → ℤ
  | .literal f => f.val x y
  | .plus u v => value x y u + value x y v
  | .times m u => m * value x y u
  | .div k u => value x y u / k
  | .mod k u => value x y u % k
  | .branch test yes no => if 0 ≤ value x y test then value x y yes else value x y no

private def check : Term → Option Form
  | .literal f => some f
  | .plus u v => return (← check u).add (← check v)
  | .times m u => return (← check u).scale m
  | .div k u => do
    let f ← check u
    if f.validQuo k then some (f.quo k) else none
  | .mod k u => do
    let f ← check u
    if f.validQuo k then some (.lit (f.c % k)) else none
  | .branch test yes no => do
    let f ← check test
    let b ← f.sign
    if b then check yes else check no

theorem check_ok (x y : ℕ) (e : Term) (f : Form) (h : e.check = some f) :
    e.value x y = f.val x y := by
  induction e generalizing f with
  | literal v => simpa [check,value] using congrArg (fun q : Form => q.val x y) (Option.some.inj h)
  | plus u v hu hv =>
    cases h₁ : u.check with
    | none => simp [check,h₁] at h
    | some a =>
      cases h₂ : v.check with
      | none => simp [check,h₁,h₂] at h
      | some b =>
        simp [check,h₁,h₂] at h
        subst f
        simp [value,hu _ h₁,hv _ h₂,Form.add,Form.val]; ring
  | times m u hu =>
    cases h₁ : u.check with
    | none => simp [check,h₁] at h
    | some a =>
      simp [check,h₁] at h
      subst f
      simp [value,hu _ h₁,Form.scale,Form.val]; ring
  | div k u hu =>
    cases h₁ : u.check with
    | none => simp [check,h₁] at h
    | some a =>
      by_cases h₂ : a.validQuo k
      · simp [check,h₁,h₂] at h
        subst f
        exact (congrArg (fun z : ℤ => z/k) (hu _ h₁)).trans (a.divide_ok k x y h₂).1
      · simp [check,h₁,h₂] at h
  | mod k u hu =>
    cases h₁ : u.check with
    | none => simp [check,h₁] at h
    | some a =>
      by_cases h₂ : a.validQuo k
      · simp [check,h₁,h₂] at h
        subst f
        simpa [value,hu _ h₁,Form.lit,Form.val] using (a.divide_ok k x y h₂).2
      · simp [check,h₁,h₂] at h
  | branch u v w hu hv hw =>
    cases h₁ : u.check with
    | none => simp [check,h₁] at h
    | some a =>
      cases h₂ : a.sign with
      | none => simp [check,h₁,h₂] at h
      | some b =>
        have hs := a.sign_ok x y b h₂
        cases b <;> simp_all [check,value]
end Term
end FoldedToeplitz

namespace FoldedToeplitz
open Finset
namespace Term

private def num (n : ℤ) := literal (Form.lit n)
private def sub (u v : Term) := plus u (times (-1) v)
private def eqCase (u v yes no : Term) := branch (sub u v) (branch (sub v u) yes no) no
private def absDiff (u v : Term) := branch (sub u v) (sub u v) (sub v u)

@[simp] theorem num_val (x y : ℕ) (z : ℤ) : (num z).value x y = z := by
  simp [num,value,Form.val,Form.lit]
@[simp] theorem sub_val (x y : ℕ) (u v : Term) :
    (sub u v).value x y = u.value x y-v.value x y := by simp [sub,value]; ring
@[simp] theorem eqCase_val (x y : ℕ) (u v a b : Term) :
    (eqCase u v a b).value x y = if u.value x y=v.value x y then a.value x y else b.value x y := by
  simp only [eqCase,value,sub_val]; split_ifs <;> omega
theorem absDiff_val (x y i k : ℕ) (u v : Term) (hu : u.value x y=i) (hv : v.value x y=k) :
    (absDiff u v).value x y = (dist i k : ℕ) := by
  simp only [absDiff,value,sub_val,hu,hv,dist]
  split_ifs <;> omega

private def weightTerm (t d : Term) : Term :=
  let r := plus (times 8 t) (num 9)
  let q := div 3 d
  let m := mod 3 d
  eqCase d (num 0) (num 1)
    (eqCase d (plus (times 12 t) (num 12)) (plus q (num 1))
      (eqCase d (plus (times 12 t) (num 13)) q
        (eqCase m (num 0) q (eqCase m (num 1) (sub r q) (plus (plus r (num 1)) q)))))

theorem weightTerm_val (x y t d : ℕ) (T D : Term) (ht : T.value x y=t) (hd : D.value x y=d) :
    (weightTerm T D).value x y = weight t d := by
  simp only [weightTerm,eqCase_val,num_val,sub_val,value,ht,hd,weight]
  push_cast
  split_ifs <;> omega

private def rowTerm (T I K : Term) : Term :=
  let atDist := fun s => weightTerm T (absDiff s K)
  branch (sub I (num 6))
    (plus (sub (atDist I) (times 2 (atDist (sub I (num 3))))) (atDist (sub I (num 6))))
    (atDist I)

theorem rowTerm_val (x y t i k : ℕ) (T I K : Term)
    (ht : T.value x y=t) (hi : I.value x y=i) (hk : K.value x y=k) :
    (rowTerm T I K).value x y = row t i k := by
  have v (u : Term) (s : ℕ) (h : u.value x y = s) :
      (weightTerm T (absDiff u K)).value x y = weight t (dist s k) :=
    weightTerm_val _ _ _ _ _ _ ht (absDiff_val _ _ _ _ _ _ h hk)
  unfold rowTerm row
  simp only [value,sub_val,num_val,hi]
  by_cases h : i<6
  · rw [if_neg (by omega),if_pos h,v I i hi]
  · rw [if_pos (by omega),if_neg h,v I i hi,v _ (i-3) (by simp [hi]; omega),
      v _ (i-6) (by simp [hi]; omega)]

private def termAt (T I J K : Term) : Term :=
  let v := rowTerm T I K
  let z := sub K J
  let m := mod 12 z
  branch z (eqCase m (num 0) v (eqCase m (num 6) (times (-1) v) (num 0))) (num 0)

theorem termAt_val (x y t i j k : ℕ) (T I J K : Term)
    (ht : T.value x y=t) (hi : I.value x y=i) (hj : J.value x y=j) (hk : K.value x y=k) :
    (termAt T I J K).value x y = row t i k * twist j k := by
  simp only [termAt,value,sub_val,eqCase_val,num_val,hj,hk,rowTerm_val _ _ _ _ _ _ _ _ ht hi hk,twist]
  split_ifs <;> omega

private def edge (T : Term) (i : ℕ) : Term :=
  if i<8 then num i else plus (times 12 T) (num (i+4))
theorem edge_val (x y t i : ℕ) (T : Term) (ht : T.value x y=t) :
    (edge T i).value x y=(edgeIdx t i : ℕ) := by
  unfold edge edgeIdx
  split <;> simp [value,ht,num,Form.lit,Form.val] <;> omega

private def sumTerms (f : ℕ → Term) : ℕ → Term
  | 0 => num 0
  | n+1 => plus (sumTerms f n) (f n)
theorem sumTerms_val (x y n : ℕ) (f : ℕ → Term) :
    (sumTerms f n).value x y = ∑ k ∈ range n, (f k).value x y := by
  induction n with
  | zero => simp [sumTerms]
  | succ n ih => simp [sumTerms,value,ih,sum_range_succ]

private def block (T K : Term) (len i j : ℕ) : Term :=
  sumTerms (fun d => termAt T (edge T i) (edge T j) (plus K (num d))) len

theorem block_val (x y t k len i j : ℕ) (T K : Term) (ht : T.value x y=t) (hk : K.value x y=k) :
    (block T K len i j).value x y =
      ∑ d ∈ range len, row t (edgeIdx t i) (k+d) * twist (edgeIdx t j) (k+d) := by
  rw [block,sumTerms_val]
  apply sum_congr rfl
  intro d _
  apply termAt_val <;> first | exact ht | exact edge_val _ _ _ _ T ht | simp [value,hk,num,Form.val,Form.lit]
end Term
end FoldedToeplitz

namespace FoldedToeplitz
open Matrix

private def base : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![4, 6, -2, -2, 2, -2, -3, 3, 5, 4],
    ![11, 4, 2, -2, -2, 2, -2, -3, 13, 5],
    ![8, 11, -1, 2, -2, -2, 2, -2, 6, 13],
    ![3, 8, -2, -1, 2, -2, -2, 2, 3, 6],
    ![10, 3, 2, -2, -1, 2, -2, -2, 12, 3],
    ![9, 10, 0, 2, -2, -1, 2, -2, 7, 12],
    ![1, -1, 0, 0, 0, 0, 0, 1, 1, -1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 1]]

private def slope : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![2, 6, -2, -2, 2, -2, -2, 2, 4, 4],
    ![10, 2, 2, -2, -2, 2, -2, -2, 12, 4],
    ![6, 10, -2, 2, -2, -2, 2, -2, 4, 12],
    ![2, 6, -2, -2, 2, -2, -2, 2, 4, 4],
    ![10, 2, 2, -2, -2, 2, -2, -2, 12, 4],
    ![6, 10, -2, 2, -2, -2, 2, -2, 4, 12],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def inv0 : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![-2, -1, 2, 2, 2, -2, 3, -4, -8, 0],
    ![2, -2, -1, -2, 2, 2, -2, -5, -8, 0],
    ![-2, 2, -2, 3, -2, 2, 2, -12, -5, 2],
    ![2, 0, -2, -2, -1, 2, -4, 5, 10, 0],
    ![-2, 2, 0, 2, -2, -1, 2, 6, 7, 0],
    ![1, -2, 2, -2, 2, -2, -1, 10, 6, -1],
    ![0, 0, 0, 0, 0, 0, 1, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1, 1],
    ![2, 1, -2, -2, -2, 2, -3, 5, 8, 0]]

private def inv1 : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, -2, 2, 2, 2, -2, 2, -4, -6, 0],
    ![2, -2, -2, -2, 2, 2, -2, -4, -6, 0],
    ![-2, 2, -2, 2, -2, 2, 2, -8, -6, 0],
    ![2, 2, -2, -2, -2, 2, -2, 4, 6, 0],
    ![-2, 2, 2, 2, -2, -2, 2, 4, 6, 0],
    ![2, -2, 2, -2, 2, -2, -2, 8, 6, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, -2, -2, -2, 2, -2, 4, 6, 0]]

private def boundary (t : ℕ) : Matrix (Fin 10) (Fin 10) ℤ := base + (t : ℤ) • slope

theorem boundary_unit (t : ℕ) : IsUnit (boundary t).det := by
  have h₀ : base * inv0 = 1 := by decide +kernel
  have h₁ : slope * inv0 + base * inv1 = 0 := by decide +kernel
  have h₂ : slope * inv1 = 0 := by decide +kernel
  let inv := inv0 + (t : ℤ) • inv1
  have h : boundary t * inv = 1 := by
    dsimp [boundary,inv]
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, h₀, h₂, smul_zero, add_zero]
    rw [add_assoc, ← smul_add, h₁, smul_zero, add_zero]
  apply IsUnit.of_mul_eq_one inv.det
  rw [← det_mul,h,det_one]

end FoldedToeplitz

namespace FoldedToeplitz
open Finset Term
private def middle : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![-2, 2, -2, -2, 2, -2, 2, -2, 0, 0],
    ![-2, -2, 2, -2, -2, 2, 2, 2, 0, 0],
    ![2, -2, -2, 2, -2, -2, -2, 2, 0, 0],
    ![-2, 2, -2, -2, 2, -2, 2, -2, 0, 0],
    ![-2, -2, 2, -2, -2, 2, 2, 2, 0, 0],
    ![2, -2, -2, 2, -2, -2, -2, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def endBlocks (i j : Fin 10) : Term :=
  let T := Term.literal ⟨3,1,0⟩
  let first := block T (num 0) 12 i.val j.val
  let pen := block T (.literal ⟨24,12,0⟩) 12 i.val j.val
  let last := block T (.literal ⟨36,12,0⟩) 14 i.val j.val
  .plus (.plus first pen) last

private def middleBlock (i j : Fin 10) : Term :=
  block (.literal ⟨3,1,1⟩) (.literal ⟨12,12,0⟩) 12 i.val j.val

private def endsForm (i j : Fin 10) : Form :=
  ⟨base i j+3*slope i j-middle i j,slope i j-middle i j,0⟩

set_option maxRecDepth 8192 in
private theorem checkedMiddle : ∀ i j : Fin 10,
    (middleBlock i j).check = some (.lit (middle i j)) := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checkedEnds : ∀ i j : Fin 10,
    (endBlocks i j).check = some (endsForm i j) := by decide +kernel

private def chunk (f : ℕ → ℤ) (k l : ℕ) := ∑ d ∈ range l, f (k+d)

private theorem prefixBlocks (f : ℕ → ℤ) (m : ℕ) (a : ℤ)
    (h : ∀ u, 1 ≤ u → u ≤ m → chunk f (12*u) 12 = a) :
    (∑ k ∈ range (12*(m+1)), f k) = chunk f 0 12 + (m:ℤ)*a := by
  induction m with
  | zero => simp [chunk]
  | succ m ih =>
    rw [show 12*(m+1+1)=12*(m+1)+12 by omega,sum_range_add,
      ih (fun u lo hi => h u lo (by omega))]
    change _ + chunk f (12*(m+1)) 12 = _
    rw [h _ (by omega) (by omega)]
    push_cast; ring

private theorem large_border (x : ℕ) (i j : Fin 10) :
    compressed (x+3) (edgeIdx (x+3) i.val) (edgeIdx (x+3) j.val) = boundary (x+3) i j := by
  let t := x+3
  let f := fun k => row t (edgeIdx t i.val) k * twist (edgeIdx t j.val) k
  have mid (u : ℕ) (lo : 1 ≤ u) (hi : u ≤ x+1) : chunk f (12*u) 12 = middle i j := by
    have ht : (Term.literal ⟨3,1,1⟩).value (u-1) (x+1-u) = (t:ℤ) := by
      simp [Term.value,Form.val,t]; omega
    have hk : (Term.literal ⟨12,12,0⟩).value (u-1) (x+1-u) = ((12*u:ℕ):ℤ) := by
      simp [Term.value,Form.val]; omega
    have hm := check_ok (u-1) (x+1-u) _ _ (checkedMiddle i j)
    rw [middleBlock,block_val _ _ _ _ _ _ _ _ _ ht hk] at hm
    simpa [chunk,f,Form.val,Form.lit] using hm
  have ht : (Term.literal ⟨3,1,0⟩).value x 0 = (t:ℤ) := by simp [Term.value,Form.val,t]; omega
  have hk : (Term.literal ⟨24,12,0⟩).value x 0 = ((12*(x+2):ℕ):ℤ) := by
    simp [Term.value,Form.val]; omega
  have hl : (Term.literal ⟨36,12,0⟩).value x 0 = ((12*(x+3):ℕ):ℤ) := by
    simp [Term.value,Form.val]; omega
  have he := check_ok x 0 _ _ (checkedEnds i j)
  simp only [endBlocks,Term.value] at he
  rw [block_val _ _ _ 0 _ _ _ _ _ ht (by simp),
      block_val _ _ _ _ _ _ _ _ _ ht hk,block_val _ _ _ _ _ _ _ _ _ ht hl] at he
  change chunk f 0 12 + chunk f (12*(x+2)) 12 + chunk f (12*(x+3)) 14 = _ at he
  change (∑ k ∈ range (12*(x+3)+14), f k) = _
  rw [sum_range_add,show 12*(x+3)=12*(x+2)+12 by omega,sum_range_add,prefixBlocks f (x+1) _ mid]
  change chunk f 0 12 + ((x+1:ℕ):ℤ)*middle i j + chunk f (12*(x+2)) 12 +
    chunk f (12*(x+2)+12) 14 = _
  rw [show 12*(x+2)+12=12*(x+3) by omega]
  change _ = base i j + ((x+3:ℕ):ℤ)*slope i j
  simp [endsForm,Form.val] at he
  push_cast
  linear_combination he

set_option maxRecDepth 8192 in
private theorem small_border : ∀ t : Fin 3, ∀ i j : Fin 10,
    compressed t.val (edgeIdx t.val i.val) (edgeIdx t.val j.val) = boundary t.val i j := by
  have h : ((List.finRange 3).all fun t => (List.finRange 10).all fun i =>
      (List.finRange 10).all fun j =>
        compressed t.val (edgeIdx t.val i.val) (edgeIdx t.val j.val) ==
          base i j + (t.val:ℤ)*slope i j) = true := by decide +kernel
  change ∀ t : Fin 3, ∀ i j : Fin 10,
    compressed t.val (edgeIdx t.val i.val) (edgeIdx t.val j.val) = base i j + (t.val:ℤ)*slope i j
  simpa using h

theorem actual_border (t : ℕ) (i j : Fin 10) :
    compressed t (edgeIdx t i.val) (edgeIdx t j.val) = boundary t i j := by
  by_cases h : t<3
  · exact small_border ⟨t,h⟩ i j
  · obtain ⟨x,rfl⟩ : ∃ x, t=x+3 := ⟨t-3,by omega⟩
    exact large_border x i j

end FoldedToeplitz

namespace OMA.R_oeis_a374242_R1_H2_R1
open OMA.S_oeis_a374242 FoldedToeplitz

/-- The folded permutation attains the smallest possible nonzero magnitude. -/
theorem unit_progression (t : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((12*t+14)-1)), (toep (n := 12*t+14) σ).det.natAbs = 1 := by
  obtain ⟨σ,hσ⟩ := has_toeplitz_witness t
  refine ⟨σ,?_⟩
  rw [hσ]
  exact Int.isUnit_iff_natAbs_eq.mp
    (det_of_border t (boundary t) (actual_border t) (boundary_unit t))

/-- Dimension 6 modulo 12 remains in the even branch. -/
def H1 : Prop := ∀ n : ℕ, 14 ≤ n → n % 12 = 6 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

/-- Dimension 10 modulo 12 remains in the even branch. -/
def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n % 12 = 10 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a374242_R1.H2 := by
  intro h₆ h₁₀ n hn hmod σ hσ
  by_cases six : n%12=6
  · exact h₆ n hn six σ hσ
  by_cases ten : n%12=10
  · exact h₁₀ n hn ten σ hσ
  obtain ⟨t,rfl⟩ : ∃ t, n=12*t+14 := ⟨(n-14)/12,by omega⟩
  obtain ⟨τ,hτ⟩ := unit_progression t
  refine ⟨τ,?_,?_⟩ <;> rw [hτ]
  · decide
  · omega

end OMA.R_oeis_a374242_R1_H2_R1
