import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1

import Mathlib.Data.Fintype.Fin

namespace U1ModularCertificate

abbrev Row (K : Type*) := List (Nat × K)

def eval {K : Type*} [Semiring K] : Row K → (Nat → K) → K
  | [], _ => 0
  | (i,c)::xs, v => c*v i + eval xs v

lemma eval_append {K : Type*} [Semiring K] (x y : Row K) (v : Nat → K) :
    eval (x++y) v=eval x v+eval y v := by
  induction x with
  | nil => simp [eval]
  | cons h xs ih => rcases h with ⟨i,c⟩; simp only [List.cons_append,eval,ih,add_assoc]

def merge {K : Type*} [DecidableEq K] [AddMonoid K] : Nat → Row K → Row K → Row K
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | f+1,(i,a)::xs,(j,b)::ys =>
    if i < j then (i,a)::merge f xs ((j,b)::ys)
    else if j < i then (j,b)::merge f ((i,a)::xs) ys
    else if a+b=0 then merge f xs ys else (i,a+b)::merge f xs ys

end U1ModularCertificate

namespace U1ModularLift

open U1ModularCertificate

def coeff {K : Type*} [AddMonoid K] : Row K → Nat → K
  | [], _ => 0
  | (i,c)::xs, j => (if i=j then c else 0)+coeff xs j

def pad {K : Type*} [Zero K] {N : Nat} (v : Fin N → K) (i : Nat) : K :=
  if hi : i < N then v ⟨i,hi⟩ else 0

lemma eval_fin {K : Type*} [CommSemiring K] {N : Nat}
    (x : Row K) (v : Fin N → K) :
    eval x (pad v)=∑ j : Fin N, coeff x j.val*v j := by
  induction x with
  | nil => simp [eval,coeff]
  | cons h xs ih =>
    rcases h with ⟨i,c⟩
    simp only [eval,coeff,add_mul,Finset.sum_add_distrib,← ih]
    congr 1
    by_cases hi : i < N
    · have eq (j : Fin N) : i=j.val ↔ j=⟨i,hi⟩ := by
        simp only [Fin.ext_iff]; omega
      simp only [eq,ite_mul,zero_mul]
      simp [pad,hi]
    · have eq (j : Fin N) : i≠j.val := by have := j.isLt; omega
      simp [eq,pad,hi]

lemma eval_congr {K : Type*} [Semiring K] (x : Row K) (v w : Nat → K)
    (he : ∀ e∈x, v e.1=w e.1) : eval x v=eval x w := by
  induction x with
  | nil => rfl
  | cons e xs ih =>
    rw [eval,eval,he e (by simp),ih]
    exact fun a ha => he a (by simp [ha])

lemma coeff_map {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L]
    (f : K →+* L) (x : Row K) (j : Nat) :
    coeff (x.map (fun e => (e.1,f e.2))) j=f (coeff x j) := by
  induction x with
  | nil => simp [coeff]
  | cons e xs ih =>
    simp only [List.map_cons,coeff,ih,map_add]
    by_cases he : e.1=j <;> simp [he]

lemma int_matrix_lift {N : Nat} (A : Matrix (Fin N) (Fin N) Int)
    (injective : Function.Injective ((A.map (fun x : Int => (x : ZMod 101))).mulVec)) :
    Function.Injective ((A.map (fun x : Int => (x : ℂ))).mulVec) := by
  have hp : Fact (Nat.Prime 101) := ⟨by decide⟩
  letI := hp
  have hu : IsUnit (A.map (fun x : Int => (x : ZMod 101))) :=
    Matrix.mulVec_injective_iff_isUnit.mp injective
  have hd : (A.map (fun x : Int => (x : ZMod 101))).det≠0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  have hi : A.det≠0 := by
    intro he
    apply hd
    rw [← Int.cast_det,he,Int.cast_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hi)

lemma rows_lift {N : Nat} (A : Fin N → Row Int)
    (bounded : ∀ i (e : Nat × Int), e∈A i → e.1 < N)
    (modular : ∀ v : Nat → ZMod 101,
      (∀ i : Fin N, eval ((A i).map (fun e => (e.1,(e.2 : ZMod 101)))) v=0) →
      ∀ i < N, v i=0) :
    ∀ v : Nat → ℂ,
      (∀ i : Fin N, eval ((A i).map (fun e => (e.1,(e.2 : ℂ)))) v=0) →
      ∀ i < N, v i=0 := by
  let M : Matrix (Fin N) (Fin N) Int := fun i j => coeff (A i) j.val
  have row (K : Type) [CommRing K] (i : Fin N) (v : Fin N → K) :
      (M.map (fun x : Int => (x : K))).mulVec v i=
      eval ((A i).map (fun e => (e.1,(e.2 : K)))) (pad v) := by
    rw [eval_fin]
    change (∑ j : Fin N, ((coeff (A i) j.val : Int) : K)*v j)=_
    apply Finset.sum_congr rfl
    intro j _
    have h := coeff_map (Int.castRingHom K) (A i) j.val
    simp only [Int.coe_castRingHom] at h
    exact congrArg (fun a => a*v j) h.symm
  have hm : Function.Injective (M.map (fun x : Int => (x : ZMod 101))).mulVec := by
    intro v w he
    have hz : (M.map (fun x : Int => (x : ZMod 101))).mulVec (v-w)=0 := by
      rw [Matrix.mulVec_sub,he,sub_self]
    have h := modular (pad (v-w)) (fun i => (row _ i (v-w)).symm.trans (congrFun hz i))
    apply sub_eq_zero.mp
    funext i
    simpa [pad,i.isLt] using h i.val i.isLt
  have hc := int_matrix_lift M hm
  intro v hv i hi
  let w : Fin N → ℂ := fun j => v j.val
  have hz : (M.map (fun x : Int => (x : ℂ))).mulVec w=0 := by
    funext j
    rw [row]
    rw [eval_congr _ (pad w) v]
    · exact hv j
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      simp [pad,w,bounded j a ha]
  have zero : w=0 := hc (hz.trans (Matrix.mulVec_zero _).symm)
  exact congrFun zero ⟨i,hi⟩

end U1ModularLift

namespace U1FiniteCyclic

open scoped BigOperators

variable {G I U V : Type*} [AddCommGroup G] [Fintype I]

def mixed (a b c : G) (F : G → G → ℂ) (k u : G) : ℂ :=
  (F k (u+a)-F k u) +
  (F (k+b-a) (u+b)-F (k+b-a) u) +
  (F (k+c-a) (u+c)-F (k+c-a) u)

end U1FiniteCyclic

namespace U1FiniteGeometry

open U1ModularCertificate

lemma eval_hom_merge {K L : Type*} [CommRing K] [CommRing L] [DecidableEq K]
    (f : K →+* L) (fuel : Nat) (x y : Row K) (v : Nat → L) :
    eval ((merge fuel x y).map (fun e => (e.1,f e.2))) v=
      eval (x.map (fun e => (e.1,f e.2))) v+eval (y.map (fun e => (e.1,f e.2))) v := by
  induction fuel generalizing x y with
  | zero => simp only [merge,List.map_append,eval_append]
  | succ fuel ih =>
    cases x with
    | nil => simp [merge,eval]
    | cons hx xs =>
      cases y with
      | nil => simp [merge,eval]
      | cons hy ys =>
        rcases hx with ⟨i,a⟩; rcases hy with ⟨j,b⟩
        by_cases hij : i < j
        · simp only [merge,if_pos hij,List.map_cons,eval,ih]; ring
        · by_cases hji : j < i
          · simp only [merge,if_neg hij,if_pos hji,List.map_cons,eval,ih]; ring
          · have he : i=j := by omega
            subst j
            by_cases hab : a+b=0
            · have hc : f a+f b=0 := by rw [← map_add,hab,map_zero]
              simp only [merge,lt_self_iff_false,if_false,if_pos hab,ih,List.map_cons,eval]
              linear_combination -(v i)*hc
            · simp only [merge,lt_self_iff_false,if_false,if_neg hab,List.map_cons,eval,ih,map_add]; ring

def normalize : Row Int → Row Int
  | [] => []
  | e::xs => let y := normalize xs; merge (y.length+2) [e] y

lemma eval_normalize {K : Type*} [CommRing K] (f : Int →+* K)
    (x : Row Int) (v : Nat → K) :
    eval ((normalize x).map (fun e => (e.1,f e.2))) v=
    eval (x.map (fun e => (e.1,f e.2))) v := by
  induction x with
  | nil => rfl
  | cons e xs ih =>
    simp only [normalize,eval_hom_merge,ih,List.map_cons,List.map_nil,eval,add_zero]

variable {r : Nat} [NeZero r]

abbrev Edge (P Q : Finset (ZMod r)) (k u v : ZMod r) : Prop :=
  (v=u+1 ∧ (u∈P ∨ k-u-1∈Q)) ∨ (u=v+1 ∧ (v∈P ∨ k-v-1∈Q))

lemma edge_eq (P Q : Finset (ZMod r)) (F : ZMod r → ZMod r → ℂ)
    (left : ∀ k u, u∈P → F k (u+1)=F k u)
    (right : ∀ k v, v∈Q → F k (k-v-1)=F k (k-v))
    (k u v : ZMod r) (edge : Edge P Q k u v) : F k u=F k v := by
  have forward (s : ZMod r) (hm : s∈P ∨ k-s-1∈Q) : F k s=F k (s+1) := by
    rcases hm with hm | hm
    · exact (left k s hm).symm
    · have h := right k (k-s-1) hm
      have h2 : k-(k-s-1)=s+1 := by ring
      simpa only [h2,add_sub_cancel_right] using h
  rcases edge with ⟨rfl,h⟩ | ⟨h,hm⟩
  · exact forward u h
  · rw [h]
    exact (forward v hm).symm

def representative (tree : ZMod r → ZMod r → Nat) (k u : ZMod r) : ZMod r :=
  (tree k u % r : Nat)

def predecessor (tree : ZMod r → ZMod r → Nat) (k u : ZMod r) : ZMod r :=
  ((tree k u / r)%r : Nat)

def depth (tree : ZMod r → ZMod r → Nat) (k u : ZMod r) : Nat :=
  tree k u / (r*r)

def treeCheck (P Q : Finset (ZMod r)) (tree : ZMod r → ZMod r → Nat)
    (k u : ZMod r) : Bool :=
  if predecessor tree k u=u then decide (representative tree k u=u)
  else decide (depth tree k (predecessor tree k u) < depth tree k u ∧
    representative tree k (predecessor tree k u)=representative tree k u ∧
    Edge P Q k u (predecessor tree k u))

lemma tree_eq (P Q : Finset (ZMod r)) (tree : ZMod r → ZMod r → Nat)
    (valid : ∀ k u, treeCheck P Q tree k u=true)
    (F : ZMod r → ZMod r → ℂ)
    (left : ∀ k u, u∈P → F k (u+1)=F k u)
    (right : ∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) :
    ∀ k u, F k u=F k (representative tree k u) := by
  have go (d : Nat) : ∀ k u, depth tree k u=d →
      F k u=F k (representative tree k u) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k u hd
      have h := valid k u
      by_cases he : predecessor tree k u=u
      · have hr : representative tree k u=u := by
          simpa only [treeCheck,if_pos he,decide_eq_true_eq] using h
        rw [hr]
      · have ht : depth tree k (predecessor tree k u) < depth tree k u ∧
            representative tree k (predecessor tree k u)=representative tree k u ∧
            Edge P Q k u (predecessor tree k u) := by
          simpa only [treeCheck,if_neg he,decide_eq_true_eq] using h
        exact (edge_eq P Q F left right k u _ ht.2.2).trans
          ((ih _ (by omega) k _ rfl).trans (congrArg (F k) ht.2.1))
  exact fun k u => go _ k u rfl

def coordinateCheck (N : Nat) (tree : ZMod r → ZMod r → Nat)
    (coord : ZMod r → ZMod r → Nat) (columns : Nat → ZMod r × ZMod r)
    (k u : ZMod r) : Bool :=
  if coord k u=0 then decide (representative tree k u=0)
  else decide (coord k u≤N ∧ columns (coord k u-1)=(k,representative tree k u))

lemma coordinates (N : Nat) (P Q : Finset (ZMod r))
    (tree : ZMod r → ZMod r → Nat) (coord : ZMod r → ZMod r → Nat)
    (columns : Nat → ZMod r × ZMod r)
    (treeValid : ∀ k u, treeCheck P Q tree k u=true)
    (coordValid : ∀ k u, coordinateCheck N tree coord columns k u=true)
    (F : ZMod r → ZMod r → ℂ)
    (left : ∀ k u, u∈P → F k (u+1)=F k u)
    (right : ∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) :
    let v (j : Nat) := F (columns j).1 (columns j).2-F (columns j).1 0
    ∀ k u, F k u-F k 0=if coord k u=0 then 0 else v (coord k u-1) := by
  intro v k u
  have norm := tree_eq P Q tree treeValid F left right k u
  have hc := coordValid k u
  by_cases hz : coord k u=0
  · have hr : representative tree k u=0 := by
      simpa only [coordinateCheck,if_pos hz,decide_eq_true_eq] using hc
    rw [if_pos hz]
    rw [hr] at norm
    exact sub_eq_zero.mpr norm
  · have he : coord k u≤N ∧ columns (coord k u-1)=(k,representative tree k u) := by
      simpa only [coordinateCheck,if_neg hz,decide_eq_true_eq] using hc
    rw [if_neg hz]
    dsimp only [v]
    rw [he.2]
    exact congrArg (fun a => a-F k 0) norm

def atom (j : Nat) (c : Int) : Row Int := if j=0 then [] else [(j-1,c)]

def rawRow (coord : ZMod r → ZMod r → Nat) (k u : ZMod r) : Row Int :=
  atom (coord k (u+2)) 1 ++ atom (coord k u) (-1) ++
  atom (coord (k+1) (u+3)) 1 ++ atom (coord (k+1) u) (-1) ++
  atom (coord (k-3) (u-1)) 1 ++ atom (coord (k-3) u) (-1)

lemma row_equation (coord : ZMod r → ZMod r → Nat)
    (F : ZMod r → ZMod r → ℂ) (v : Nat → ℂ)
    (normal : ∀ k u, F k u-F k 0=if coord k u=0 then 0 else v (coord k u-1))
    (k u : ZMod r) :
    eval ((normalize (rawRow coord k u)).map (fun e => (e.1,(e.2 : ℂ)))) v=
      U1FiniteCyclic.mixed 2 3 (-1) F k u := by
  have atom_eq (k u : ZMod r) (c : Int) :
      eval ((atom (coord k u) c).map (fun e => (e.1,(e.2 : ℂ)))) v=
        (c : ℂ)*(F k u-F k 0) := by
    rw [normal]
    by_cases hz : coord k u=0 <;> simp [atom,hz,eval]
  have hn := eval_normalize (Int.castRingHom ℂ) (rawRow coord k u) v
  simp only [Int.coe_castRingHom] at hn
  rw [hn]
  simp only [rawRow,List.map_append,eval_append,atom_eq]
  have h1 : k+3-2=k+1 := by ring
  have h2 : k+(-1)-2=k-3 := by ring
  have h3 : u+(-1)=u-1 := by ring
  simp only [U1FiniteCyclic.mixed,h1,h2,h3]
  push_cast
  ring

end U1FiniteGeometry

namespace U1FiniteGeometry

open U1ModularCertificate

variable {r : Nat} [NeZero r]

def rowMode (origin : Nat → Nat) (i : Nat) : ZMod r := ((origin i/2/r : Nat) : ZMod r)

def rowMark (origin : Nat → Nat) (i : Nat) : ZMod r := (((origin i/2)%r : Nat) : ZMod r)

def rowBase (origin : Nat → Nat) (i : Nat) : ZMod r :=
  if origin i%2=0 then rowMark origin i else rowMode origin i-rowMark origin i-2

def sourceCheck (P Q : Finset (ZMod r)) (coord : ZMod r → ZMod r → Nat)
    (origin : Nat → Nat) (I : Nat → Row Int) (i : Nat) : Bool :=
  (if origin i%2=0 then decide (rowMark origin i∈P) else decide (rowMark origin i∈Q)) &&
  decide (normalize (rawRow coord (rowMode origin i) (rowBase origin i))=I i)

end U1FiniteGeometry

namespace U1FiniteGeometry

open U1ModularCertificate

variable {r : Nat} [NeZero r]

lemma all_range {N : Nat} (f : Nat → Bool) (h : (List.range N).all f=true) :
    ∀ i < N, f i=true := fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

end U1FiniteGeometry

namespace U1PackedRows

def unpack : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | f+1,n => if n=0 then [] else ((n/128)%1024-1,n%128)::unpack f (n/131072)

def signed (n : Nat) : Int := if n%2=0 then (n/2 : Nat) else -((n/2 : Nat) : Int)

def integers (fuel n : Nat) : List (Nat × Int) :=
  (unpack fuel n).map (fun e => (e.1,signed e.2))

end U1PackedRows

namespace U1NaturalCertificate

abbrev Row := List (Nat × Nat)

def eval : Row → (Nat → ZMod 101) → ZMod 101
  | [],_ => 0
  | (i,c)::xs,v => (c : ZMod 101)*v i+eval xs v

def add : Nat → Row → Row → Row
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | f+1,(i,a)::xs,(j,b)::ys =>
    if i < j then (i,a)::add f xs ((j,b)::ys)
    else if j < i then (j,b)::add f ((i,a)::xs) ys
    else let c := (a+b)%101
         if c=0 then add f xs ys else (i,c)::add f xs ys

def scale (c : Nat) : Row → Row
  | [] => []
  | (i,a)::xs => let b := (c*a)%101
                 if b=0 then scale c xs else (i,b)::scale c xs

def neg (c : Nat) := 101-c%101

lemma cast_neg (c : Nat) : (neg c : ZMod 101)=-(c : ZMod 101) := by
  unfold neg
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt c (by decide : 0 < 101))),ZMod.natCast_mod]
  have hz : ((101 : Nat) : ZMod 101)=0 := ZMod.natCast_self 101
  rw [hz,zero_sub]

lemma eval_append (x y : Row) (v : Nat → ZMod 101) : eval (x++y) v=eval x v+eval y v := by
  induction x with
  | nil => simp [eval]
  | cons e xs ih => rcases e with ⟨i,c⟩; simp only [List.cons_append,eval,ih,add_assoc]

lemma eval_add (fuel : Nat) (x y : Row) (v : Nat → ZMod 101) :
    eval (add fuel x y) v=eval x v+eval y v := by
  induction fuel generalizing x y with
  | zero => exact eval_append x y v
  | succ f ih =>
    cases x with
    | nil => simp [add,eval]
    | cons hx xs =>
      cases y with
      | nil => simp [add,eval]
      | cons hy ys =>
        rcases hx with ⟨i,a⟩; rcases hy with ⟨j,b⟩
        by_cases hij : i < j
        · simp only [add,if_pos hij,eval,ih]; ring
        · by_cases hji : j < i
          · simp only [add,if_neg hij,if_pos hji,eval,ih]; ring
          · have he : i=j := by omega
            subst j
            by_cases hab : (a+b)%101=0
            · have hc : (a : ZMod 101)+(b : ZMod 101)=0 := by
                rw [← Nat.cast_add,← ZMod.natCast_mod (a+b) 101,hab,Nat.cast_zero]
              simp only [add,lt_self_iff_false,if_false,if_pos hab,eval,ih]
              linear_combination -(v i)*hc
            · simp only [add,lt_self_iff_false,if_false,if_neg hab,eval,ih,ZMod.natCast_mod,Nat.cast_add]
              ring

lemma eval_scale (c : Nat) (x : Row) (v : Nat → ZMod 101) :
    eval (scale c x) v=(c : ZMod 101)*eval x v := by
  induction x with
  | nil => simp [scale,eval]
  | cons e xs ih =>
    rcases e with ⟨i,a⟩
    by_cases hz : (c*a)%101=0
    · have hc : (c : ZMod 101)*(a : ZMod 101)=0 := by
        rw [← Nat.cast_mul,← ZMod.natCast_mod (c*a) 101,hz,Nat.cast_zero]
      simp only [scale,if_pos hz,ih,eval]
      linear_combination -(v i)*hc
    · simp only [scale,if_neg hz,eval,ih,ZMod.natCast_mod,Nat.cast_mul]
      ring

def combine (U : Nat → Row) : Row → Row → Row
  | [],x => x
  | (j,c)::rs,x =>
    let y := scale (neg c) (U j)
    combine U rs (add (x.length+y.length+1) x y)

lemma eval_combine (U : Nat → Row) (rs x : Row) (v : Nat → ZMod 101)
    (hz : ∀ e∈rs, eval (U e.1) v=0) : eval (combine U rs x) v=eval x v := by
  induction rs generalizing x with
  | nil => rfl
  | cons h rs ih =>
    rcases h with ⟨j,c⟩
    have hj : eval (U j) v=0 := hz (j,c) (by simp)
    have hr : ∀ e∈rs, eval (U e.1) v=0 := fun e he => hz e (by simp [he])
    simp only [combine]
    rw [ih _ hr,eval_add,eval_scale,hj,mul_zero,add_zero]

lemma eval_zero (x : Row) (v : Nat → ZMod 101)
    (hz : ∀ e∈x, v e.1=0) : eval x v=0 := by
  induction x with
  | nil => rfl
  | cons h xs ih =>
    rw [eval,hz h (by simp),mul_zero,zero_add,ih]
    exact fun e he => hz e (by simp [he])

def checkRow (N i : Nat) (A U R : Nat → Row) : Bool :=
  (R i).all (fun e => decide (e.1 < i)) &&
  (combine U (R i) (A i) == U i) &&
  (match U i with
    | [] => false
    | (j,c)::xs => decide (j=i ∧ c%101≠0) && xs.all (fun e => decide (i < e.1 ∧ e.1 < N)))

lemma kernel (N : Nat) (A U R : Nat → Row)
    (valid : ∀ i < N, checkRow N i A U R=true)
    (v : Nat → ZMod 101) (vanish : ∀ i < N, eval (A i) v=0) : ∀ i < N, v i=0 := by
  letI : Fact (Nat.Prime 101) := ⟨by decide⟩
  have data (i : Nat) (hi : i < N) :
      (∀ e∈R i, e.1 < i) ∧ combine U (R i) (A i)=U i ∧
      ∃ c xs, U i=(i,c)::xs ∧ c%101≠0 ∧ ∀ e∈xs, i < e.1 ∧ e.1 < N := by
    have h := valid i hi
    simp only [checkRow,Bool.and_eq_true] at h
    have refs : ∀ e∈R i, e.1 < i := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1.1
    have eq : combine U (R i) (A i)=U i := by
      simpa only [beq_iff_eq] using h.1.2
    refine ⟨refs,eq,?_⟩
    cases hu : U i with
    | nil => simp [hu] at h
    | cons e xs =>
      rcases e with ⟨j,c⟩
      have ht : j=i ∧ c%101≠0 := by
        have hh := h.2
        simp only [hu,Bool.and_eq_true] at hh
        exact of_decide_eq_true hh.1
      obtain ⟨rfl,hc⟩ := ht
      refine ⟨c,xs,rfl,hc,?_⟩
      have hh : c%101≠0 ∧ ∀ e∈xs, j < e.1 ∧ e.1 < N := by
        simpa only [hu,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,true_and] using h.2
      exact hh.2
  have upper (i : Nat) : i < N → eval (U i) v=0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hd := data i hi
      rw [← hd.2.1,eval_combine]
      · exact vanish i hi
      · intro e he
        exact ih e.1 (hd.1 e he) (by have := hd.1 e he; omega)
  have backward (d : Nat) : ∀ i < N, N-i=d → v i=0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi hd
      obtain ⟨c,xs,he,hc,ht⟩ := (data i hi).2.2
      have hx : eval xs v=0 := by
        apply eval_zero
        intro e he
        have hb := ht e he
        exact ih (N-e.1) (by omega) e.1 hb.2 rfl
      have h := upper i hi
      rw [he,eval,hx,add_zero] at h
      have nc : (c : ZMod 101)≠0 := by
        intro hz
        apply hc
        have hval := congrArg ZMod.val hz
        simpa only [ZMod.val_natCast,ZMod.val_zero] using hval
      exact (mul_eq_zero.mp h).resolve_left nc
  exact fun i hi => backward (N-i) i hi rfl

lemma eval_cast (x : Row) (v : Nat → ZMod 101) :
    eval x v=U1ModularCertificate.eval (x.map (fun e => (e.1,(e.2 : ZMod 101)))) v := by
  induction x with
  | nil => rfl
  | cons e xs ih => simp only [eval,List.map_cons,U1ModularCertificate.eval,ih]

end U1NaturalCertificate

namespace U1PackedRows

def signedResidue (n : Nat) : Nat :=
  if n%2=0 then n/2 else U1NaturalCertificate.neg (n/2)

def natural (fuel n : Nat) : U1NaturalCertificate.Row :=
  (unpack fuel n).map (fun e => (e.1,signedResidue e.2))

lemma signedResidue_cast (n : Nat) : (signedResidue n : ZMod 101)=(signed n : ZMod 101) := by
  by_cases he : n%2=0
  · simp only [signedResidue,signed,if_pos he,Int.cast_natCast]
  · simp only [signedResidue,signed,if_neg he,U1NaturalCertificate.cast_neg,Int.cast_neg,Int.cast_natCast]

lemma natural_cast (fuel n : Nat) :
    (natural fuel n).map (fun e => (e.1,(e.2 : ZMod 101)))=
    (integers fuel n).map (fun e => (e.1,(e.2 : ZMod 101))) := by
  simp only [natural,integers,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  exact Prod.ext rfl (signedResidue_cast e.2)

end U1PackedRows

namespace U1FiniteGeometry

open U1ModularCertificate

variable {r : Nat} [NeZero r]

lemma finite_kernel_of_injective (N : Nat) (P Q : Finset (ZMod r))
    (tree : ZMod r → ZMod r → Nat) (coord : ZMod r → ZMod r → Nat)
    (columns : Nat → ZMod r × ZMod r) (origin : Nat → Nat)
    (I : Nat → Row Int)
    (modular : ∀ w : Nat → ZMod 101,
      (∀ i : Fin N, eval ((I i.val).map (fun e => (e.1,(e.2 : ZMod 101)))) w=0) →
      ∀ i < N, w i=0)
    (treeValid : ∀ k u, treeCheck P Q tree k u=true)
    (coordValid : ∀ k u, coordinateCheck N tree coord columns k u=true)
    (sourceValid : ∀ i < N, sourceCheck P Q coord origin I i=true)
    (boundValid : ∀ i < N, ∀ e∈I i, e.1 < N)
    (F : ZMod r → ZMod r → ℂ)
    (left : ∀ k u, u∈P → F k (u+1)=F k u)
    (right : ∀ k v, v∈Q → F k (k-v-1)=F k (k-v))
    (leftMixed : ∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0)
    (rightMixed : ∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) :
    ∀ k i j, F k i=F k j := by
  let v (i : Nat) := F (columns i).1 (columns i).2-F (columns i).1 0
  have normal := coordinates N P Q tree coord columns treeValid coordValid F left right
  have orig (i : Fin N) : eval ((I i.val).map (fun e => (e.1,(e.2 : ℂ)))) v=0 := by
    have hs := sourceValid i.val i.isLt
    simp only [sourceCheck,Bool.and_eq_true] at hs
    have he : normalize (rawRow coord (rowMode origin i.val) (rowBase origin i.val))=I i.val :=
      of_decide_eq_true hs.2
    rw [← he,row_equation coord F v normal]
    by_cases hz : origin i.val%2=0
    · have hm : rowMark origin i.val∈P := by simpa only [if_pos hz,decide_eq_true_eq] using hs.1
      simpa only [rowBase,if_pos hz] using leftMixed (rowMode origin i.val) (rowMark origin i.val) hm
    · have hm : rowMark origin i.val∈Q := by simpa only [if_neg hz,decide_eq_true_eq] using hs.1
      simpa only [rowBase,if_neg hz] using rightMixed (rowMode origin i.val) (rowMark origin i.val) hm
  have zero : ∀ i < N, v i=0 :=
    U1ModularLift.rows_lift (fun i : Fin N => I i.val)
      (fun i e he => boundValid i.val i.isLt e he) modular v orig
  have constant (k u : ZMod r) : F k u=F k 0 := by
    apply sub_eq_zero.mp
    rw [normal k u]
    by_cases hz : coord k u=0
    · rw [if_pos hz]
    · rw [if_neg hz]
      have hb : coord k u≤N ∧ columns (coord k u-1)=(k,representative tree k u) := by
        have h := coordValid k u
        simpa only [coordinateCheck,if_neg hz,decide_eq_true_eq] using h
      exact zero _ (by omega)
  exact fun k i j => (constant k i).trans (constant k j).symm

end U1FiniteGeometry

namespace U1FiniteGeometry

open U1ModularCertificate

variable {r : Nat} [NeZero r]

end U1FiniteGeometry

namespace U1CertificateChunks

def check (f : Nat → Bool) (N width block : Nat) : Bool :=
  (List.range width).all (fun t => if block*width+t < N then f (block*width+t) else true)

lemma sound (f : Nat → Bool) (N width : Nat) (positive : 0 < width)
    (blocks : ∀ j : Fin (N/width+1), check f N width j.val=true) :
    ∀ i < N, f i=true := by
  intro i hi
  have hb : i/width < N/width+1 := by
    have h := Nat.div_le_div_right (c:=width) (Nat.le_of_lt hi)
    omega
  let j : Fin (N/width+1) := ⟨i/width,hb⟩
  have h := U1FiniteGeometry.all_range _ (blocks j) (i%width) (Nat.mod_lt _ positive)
  have he : j.val*width+i%width=i := Nat.div_add_mod' i width
  simpa only [he,if_pos hi] using h

end U1CertificateChunks

namespace U1NaturalGeometry

open U1FiniteGeometry

variable {r : Nat} [NeZero r]

def rep (t : Nat → Nat → Nat) (k u : Nat) := t k u%r

def pred (t : Nat → Nat → Nat) (k u : Nat) := (t k u/r)%r

def dep (t : Nat → Nat → Nat) (k u : Nat) := t k u/(r*r)

abbrev Edge (P Q : Finset Nat) (k u v : Nat) : Prop :=
  (v=(u+1)%r ∧ (u∈P ∨ (k+r-u-1)%r∈Q)) ∨
  (u=(v+1)%r ∧ (v∈P ∨ (k+r-v-1)%r∈Q))

def treeCheck (P Q : Finset Nat) (t : Nat → Nat → Nat) (k u : Nat) : Bool :=
  if pred (r:=r) t k u=u then decide (rep (r:=r) t k u=u)
  else decide (dep (r:=r) t k (pred (r:=r) t k u) < dep (r:=r) t k u ∧
    rep (r:=r) t k (pred (r:=r) t k u)=rep (r:=r) t k u ∧
    Edge (r:=r) P Q k u (pred (r:=r) t k u))

def coordinateCheck (N : Nat) (t c : Nat → Nat → Nat) (C : Nat → Nat × Nat) (k u : Nat) : Bool :=
  if c k u=0 then decide (rep (r:=r) t k u=0)
  else decide (c k u≤N ∧ C (c k u-1)=(k,rep (r:=r) t k u))

def fieldTree (t : Nat → Nat → Nat) (k u : ZMod r) := t k.val u.val

def fieldCoord (c : Nat → Nat → Nat) (k u : ZMod r) := c k.val u.val

def fieldColumns (C : Nat → Nat × Nat) (i : Nat) : ZMod r × ZMod r :=
  ((C i).1,(C i).2)

lemma cast_diff (k u : Nat) (hu : u < r) :
    ((k+r-u-1 : Nat) : ZMod r)=(k : ZMod r)-(u : ZMod r)-1 := by
  have he : k+r-u-1=k+r-(u+1) := by omega
  rw [he,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_self]
  ring

lemma edge_cast (PN QN : Finset Nat) (P Q : Finset (ZMod r))
    (pc : ∀ u∈PN, (u : ZMod r)∈P) (qc : ∀ u∈QN, (u : ZMod r)∈Q)
    (k u v : Nat) (hu : u < r) (hv : v < r) (h : Edge (r:=r) PN QN k u v) :
    U1FiniteGeometry.Edge P Q (k : ZMod r) (u : ZMod r) (v : ZMod r) := by
  have one (a b : Nat) (ha : a < r) (he : b=(a+1)%r)
      (hm : a∈PN ∨ (k+r-a-1)%r∈QN) :
      (b : ZMod r)=(a : ZMod r)+1 ∧
        ((a : ZMod r)∈P ∨ (k : ZMod r)-(a : ZMod r)-1∈Q) := by
    constructor
    · rw [he,ZMod.natCast_mod,Nat.cast_add,Nat.cast_one]
    · rcases hm with hm | hm
      · exact Or.inl (pc a hm)
      · have hq := qc _ hm
        rw [ZMod.natCast_mod,cast_diff k a ha] at hq
        exact Or.inr hq
  rcases h with ⟨he,hm⟩ | ⟨he,hm⟩
  · exact Or.inl (one u v hu he hm)
  · exact Or.inr (one v u hv he hm)

lemma tree_cast (PN QN : Finset Nat) (P Q : Finset (ZMod r))
    (pc : ∀ u∈PN, (u : ZMod r)∈P) (qc : ∀ u∈QN, (u : ZMod r)∈Q)
    (t : Nat → Nat → Nat) (k u : ZMod r)
    (h : treeCheck (r:=r) PN QN t k.val u.val=true) :
    U1FiniteGeometry.treeCheck P Q (fieldTree t) k u=true := by
  let p := pred (r:=r) t k.val u.val
  have hp : p < r := Nat.mod_lt _ (NeZero.pos r)
  have peq : predecessor (fieldTree t) k u=(p : ZMod r) := rfl
  have pval : (predecessor (fieldTree t) k u).val=p := by
    rw [peq,ZMod.val_natCast_of_lt hp]
  by_cases hz : p=u.val
  · have he : predecessor (fieldTree t) k u=u := by rw [peq,hz,ZMod.natCast_zmod_val]
    rw [U1FiniteGeometry.treeCheck,if_pos he,decide_eq_true_eq]
    have hn : rep (r:=r) t k.val u.val=u.val := by
      simpa only [treeCheck,show pred (r:=r) t k.val u.val=u.val from hz,if_pos,decide_eq_true_eq] using h
    change ((rep (r:=r) t k.val u.val : Nat) : ZMod r)=u
    rw [hn,ZMod.natCast_zmod_val]
  · have he : predecessor (fieldTree t) k u≠u := by
      intro eq
      have hv := congrArg ZMod.val eq
      rw [pval] at hv
      exact hz hv
    rw [U1FiniteGeometry.treeCheck,if_neg he,decide_eq_true_eq]
    have hn : dep (r:=r) t k.val p < dep (r:=r) t k.val u.val ∧
        rep (r:=r) t k.val p=rep (r:=r) t k.val u.val ∧ Edge (r:=r) PN QN k.val u.val p := by
      have hnz : pred (r:=r) t k.val u.val≠u.val := hz
      unfold treeCheck at h
      rw [if_neg hnz] at h
      exact of_decide_eq_true h
    refine ⟨?_,?_,?_⟩
    · simpa only [depth,fieldTree,pval,dep] using hn.1
    · have hr := congrArg (fun n : Nat => (n : ZMod r)) hn.2.1
      simpa only [representative,fieldTree,pval,rep] using hr
    · have hEdge := edge_cast PN QN P Q pc qc k.val u.val p (ZMod.val_lt u) hp hn.2.2
      simpa only [ZMod.natCast_zmod_val,← peq] using hEdge

lemma coordinate_cast (N : Nat) (t c : Nat → Nat → Nat) (C : Nat → Nat × Nat)
    (k u : ZMod r) (h : coordinateCheck (r:=r) N t c C k.val u.val=true) :
    U1FiniteGeometry.coordinateCheck N (fieldTree t) (fieldCoord c) (fieldColumns C) k u=true := by
  by_cases hz : c k.val u.val=0
  · have hn : rep (r:=r) t k.val u.val=0 := by
      simpa only [coordinateCheck,if_pos hz,decide_eq_true_eq] using h
    have he : fieldCoord c k u=0 := hz
    rw [U1FiniteGeometry.coordinateCheck,if_pos he,decide_eq_true_eq]
    change ((rep (r:=r) t k.val u.val : Nat) : ZMod r)=0
    rw [hn,Nat.cast_zero]
  · have hn : c k.val u.val≤N ∧ C (c k.val u.val-1)=(k.val,rep (r:=r) t k.val u.val) := by
      simpa only [coordinateCheck,if_neg hz,decide_eq_true_eq] using h
    have he : fieldCoord c k u≠0 := hz
    rw [U1FiniteGeometry.coordinateCheck,if_neg he,decide_eq_true_eq]
    refine ⟨hn.1,?_⟩
    have heq := congrArg (fun e : Nat × Nat => ((e.1 : ZMod r),(e.2 : ZMod r))) hn.2
    simpa only [fieldColumns,representative,fieldTree,fieldCoord,rep,ZMod.natCast_zmod_val] using heq

def mode (origin : Nat → Nat) (i : Nat) := origin i/2/r

def mark (origin : Nat → Nat) (i : Nat) := (origin i/2)%r

def base (origin : Nat → Nat) (i : Nat) :=
  if origin i%2=0 then mark (r:=r) origin i else
    (mode (r:=r) origin i+2*r-mark (r:=r) origin i-2)%r

def rawRow (c : Nat → Nat → Nat) (k u : Nat) : U1ModularCertificate.Row Int :=
  atom (c k ((u+2)%r)) 1 ++ atom (c k u) (-1) ++
  atom (c ((k+1)%r) ((u+3)%r)) 1 ++ atom (c ((k+1)%r) u) (-1) ++
  atom (c ((k+r-3)%r) ((u+r-1)%r)) 1 ++ atom (c ((k+r-3)%r) u) (-1)

lemma raw_cast (hr : 3≤r) (c : Nat → Nat → Nat) (k u : Nat) (hk : k < r) (hu : u < r) :
    U1FiniteGeometry.rawRow (fieldCoord c) (k : ZMod r) (u : ZMod r)=rawRow (r:=r) c k u := by
  have m0 : (k : ZMod r).val=k := ZMod.val_natCast_of_lt hk
  have u0 : (u : ZMod r).val=u := ZMod.val_natCast_of_lt hu
  have m1 : ((k : ZMod r)+1).val=(k+1)%r := by
    simpa only [Nat.cast_add,Nat.cast_one] using ZMod.val_natCast r (k+1)
  have u2 : ((u : ZMod r)+2).val=(u+2)%r := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ZMod.val_natCast r (u+2)
  have u3 : ((u : ZMod r)+3).val=(u+3)%r := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ZMod.val_natCast r (u+3)
  have m3 : ((k : ZMod r)-3).val=(k+r-3)%r := by
    have he : ((k+r-3 : Nat) : ZMod r)=(k : ZMod r)-3 := by
      rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,Nat.cast_ofNat,add_zero]
    simpa only [he] using ZMod.val_natCast r (k+r-3)
  have u1 : ((u : ZMod r)-1).val=(u+r-1)%r := by
    have he : ((u+r-1 : Nat) : ZMod r)=(u : ZMod r)-1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,Nat.cast_one,add_zero]
    simpa only [he] using ZMod.val_natCast r (u+r-1)
  simp only [U1FiniteGeometry.rawRow,rawRow,fieldCoord,m0,u0,m1,u1,u2,u3,m3]

def sourceCheck (PN QN : Finset Nat) (c : Nat → Nat → Nat) (origin : Nat → Nat)
    (I : Nat → U1ModularCertificate.Row Int) (i : Nat) : Bool :=
  decide (mode (r:=r) origin i < r) &&
  (if origin i%2=0 then decide (mark (r:=r) origin i∈PN) else decide (mark (r:=r) origin i∈QN)) &&
  decide (normalize (rawRow (r:=r) c (mode (r:=r) origin i) (base (r:=r) origin i))=I i)

lemma source_cast (hr : 3≤r) (PN QN : Finset Nat) (P Q : Finset (ZMod r))
    (pc : ∀ u∈PN, (u : ZMod r)∈P) (qc : ∀ u∈QN, (u : ZMod r)∈Q)
    (c : Nat → Nat → Nat) (origin : Nat → Nat) (I : Nat → U1ModularCertificate.Row Int) (i : Nat)
    (h : sourceCheck (r:=r) PN QN c origin I i=true) :
    U1FiniteGeometry.sourceCheck P Q (fieldCoord c) origin I i=true := by
  simp only [sourceCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm : mark (r:=r) origin i < r := Nat.mod_lt _ (NeZero.pos r)
  have hb : base (r:=r) origin i < r := by
    unfold base
    split
    · exact hm
    · exact Nat.mod_lt _ (NeZero.pos r)
  have castBase : (base (r:=r) origin i : ZMod r)=rowBase origin i := by
    unfold base rowBase rowMode rowMark mode mark
    split
    · rfl
    · rw [ZMod.natCast_mod]
      have he : origin i/2/r+2*r-(origin i/2)%r-2=origin i/2/r+2*r-((origin i/2)%r+2) := by omega
      have hs : (origin i/2)%r+2≤origin i/2/r+2*r := by
        have hl : (origin i/2)%r+2≤2*r := by
          have hm0 := Nat.mod_lt (origin i/2) (NeZero.pos r)
          omega
        exact hl.trans (Nat.le_add_left _ _)
      rw [he,Nat.cast_sub hs,Nat.cast_add,Nat.cast_mul,
        Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self,mul_zero,add_zero]
      ring
  simp only [U1FiniteGeometry.sourceCheck,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · by_cases hz : origin i%2=0
    · have hh : mark (r:=r) origin i∈PN := by simpa only [if_pos hz,decide_eq_true_eq] using h.1.2
      rw [if_pos hz]
      exact decide_eq_true (pc _ hh)
    · have hh : mark (r:=r) origin i∈QN := by simpa only [if_neg hz,decide_eq_true_eq] using h.1.2
      rw [if_neg hz]
      exact decide_eq_true (qc _ hh)
  · change normalize (U1FiniteGeometry.rawRow (fieldCoord c) (mode (r:=r) origin i : ZMod r) (rowBase origin i))=I i
    rw [← castBase,raw_cast hr c _ _ h.1.1 hb]
    exact h.2

end U1NaturalGeometry

namespace U1NaturalGeometry

open U1ModularCertificate

variable {r : Nat} [NeZero r]

lemma kernel (hr : 3≤r) (N : Nat) (PN QN : Finset Nat) (P Q : Finset (ZMod r))
    (pc : ∀ u∈PN, (u : ZMod r)∈P) (qc : ∀ u∈QN, (u : ZMod r)∈Q)
    (t c : Nat → Nat → Nat) (C : Nat → Nat × Nat) (origin : Nat → Nat)
    (I : Nat → Row Int) (A U R : Nat → U1NaturalCertificate.Row)
    (compatible : ∀ i < N, (A i).map (fun e => (e.1,(e.2 : ZMod 101)))=
      (I i).map (fun e => (e.1,(e.2 : ZMod 101))))
    (nodesValid : ∀ k < r, ∀ u < r,
      (treeCheck (r:=r) PN QN t k u && coordinateCheck (r:=r) N t c C k u)=true)
    (sourcesValid : ∀ i < N, sourceCheck (r:=r) PN QN c origin I i=true)
    (modularValid : ∀ i < N, (U1NaturalCertificate.checkRow N i A U R &&
      (I i).all (fun e => decide (e.1 < N)))=true) :
    ∀ (F : ZMod r → ZMod r → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  have hm (i : Nat) (hi : i < N) : U1NaturalCertificate.checkRow N i A U R=true ∧
      ∀ e∈I i, e.1 < N := by
    simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using modularValid i hi
  have logical (w : Nat → ZMod 101)
      (vanish : ∀ i : Fin N, eval ((I i.val).map (fun e => (e.1,(e.2 : ZMod 101)))) w=0) :
      ∀ i < N, w i=0 := by
    apply U1NaturalCertificate.kernel N A U R (fun i hi => (hm i hi).1) w
    intro i hi
    rw [U1NaturalCertificate.eval_cast,compatible i hi]
    exact vanish ⟨i,hi⟩
  apply U1FiniteGeometry.finite_kernel_of_injective N P Q (fieldTree t) (fieldCoord c) (fieldColumns C)
    origin I logical
  · intro k u
    have h : treeCheck (r:=r) PN QN t k.val u.val=true ∧
        coordinateCheck (r:=r) N t c C k.val u.val=true := by
      simpa only [Bool.and_eq_true] using nodesValid k.val (ZMod.val_lt k) u.val (ZMod.val_lt u)
    exact tree_cast PN QN P Q pc qc t k u h.1
  · intro k u
    have h : treeCheck (r:=r) PN QN t k.val u.val=true ∧
        coordinateCheck (r:=r) N t c C k.val u.val=true := by
      simpa only [Bool.and_eq_true] using nodesValid k.val (ZMod.val_lt k) u.val (ZMod.val_lt u)
    exact coordinate_cast N t c C k u h.2
  · exact fun i hi => source_cast hr PN QN P Q pc qc c origin I i (sourcesValid i hi)
  · exact fun i hi => (hm i hi).2

end U1NaturalGeometry

namespace U1CertificateTable

inductive Table (α : Type)
  | v (value : α)
  | b (left right : Table α)

def get {α : Type} : Table α → Nat → α
  | .v value,_ => value
  | .b left right,i => if i%2=0 then get left (i/2) else get right (i/2)

end U1CertificateTable

namespace U1CertificateChunks

lemma of_fin (f : Nat → Bool) (N width block : Nat)
    (h : ∀ t : Fin width, (if block*width+t.val < N then f (block*width+t.val) else true)=true) :
    check f N width block=true := by
  exact List.all_eq_true.mpr (fun i hi => h ⟨i,List.mem_range.mp hi⟩)

end U1CertificateChunks

namespace U1ModularLift
open U1ModularCertificate
lemma int_matrix_lift_two {N : Nat} (A : Matrix (Fin N) (Fin N) Int)
    (injective : Function.Injective ((A.map (fun x : Int => (x : ZMod 2))).mulVec)) :
    Function.Injective ((A.map (fun x : Int => (x : ℂ))).mulVec) := by
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI := hp
  have hu : IsUnit (A.map (fun x : Int => (x : ZMod 2))) :=
    Matrix.mulVec_injective_iff_isUnit.mp injective
  have hd : (A.map (fun x : Int => (x : ZMod 2))).det≠0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  have hi : A.det≠0 := by
    intro he
    apply hd
    rw [← Int.cast_det,he,Int.cast_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hi)

lemma rows_lift_two {N : Nat} (A : Fin N → Row Int)
    (bounded : ∀ i (e : Nat × Int), e∈A i → e.1 < N)
    (modular : ∀ v : Nat → ZMod 2,
      (∀ i : Fin N, eval ((A i).map (fun e => (e.1,(e.2 : ZMod 2)))) v=0) →
      ∀ i < N, v i=0) :
    ∀ v : Nat → ℂ,
      (∀ i : Fin N, eval ((A i).map (fun e => (e.1,(e.2 : ℂ)))) v=0) →
      ∀ i < N, v i=0 := by
  let M : Matrix (Fin N) (Fin N) Int := fun i j => coeff (A i) j.val
  have row (K : Type) [CommRing K] (i : Fin N) (v : Fin N → K) :
      (M.map (fun x : Int => (x : K))).mulVec v i=
      eval ((A i).map (fun e => (e.1,(e.2 : K)))) (pad v) := by
    rw [eval_fin]
    change (∑ j : Fin N, ((coeff (A i) j.val : Int) : K)*v j)=_
    apply Finset.sum_congr rfl
    intro j _
    have h := coeff_map (Int.castRingHom K) (A i) j.val
    simp only [Int.coe_castRingHom] at h
    exact congrArg (fun a => a*v j) h.symm
  have hm : Function.Injective (M.map (fun x : Int => (x : ZMod 2))).mulVec := by
    intro v w he
    have hz : (M.map (fun x : Int => (x : ZMod 2))).mulVec (v-w)=0 := by
      rw [Matrix.mulVec_sub,he,sub_self]
    have h := modular (pad (v-w)) (fun i => (row _ i (v-w)).symm.trans (congrFun hz i))
    apply sub_eq_zero.mp
    funext i
    simpa [pad,i.isLt] using h i.val i.isLt
  have hc := int_matrix_lift_two M hm
  intro v hv i hi
  let w : Fin N → ℂ := fun j => v j.val
  have hz : (M.map (fun x : Int => (x : ℂ))).mulVec w=0 := by
    funext j
    rw [row]
    rw [eval_congr _ (pad w) v]
    · exact hv j
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      simp [pad,w,bounded j a ha]
  have zero : w=0 := hc (hz.trans (Matrix.mulVec_zero _).symm)
  exact congrFun zero ⟨i,hi⟩
end U1ModularLift
namespace U1NaturalCertificateTwo

abbrev Row := List (Nat × Nat)

def eval : Row → (Nat → ZMod 2) → ZMod 2
  | [],_ => 0
  | (i,c)::xs,v => (c : ZMod 2)*v i+eval xs v

def add : Nat → Row → Row → Row
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | f+1,(i,a)::xs,(j,b)::ys =>
    if i < j then (i,a)::add f xs ((j,b)::ys)
    else if j < i then (j,b)::add f ((i,a)::xs) ys
    else let c := (a+b)%2
         if c=0 then add f xs ys else (i,c)::add f xs ys

def scale (c : Nat) : Row → Row
  | [] => []
  | (i,a)::xs => let b := (c*a)%2
                 if b=0 then scale c xs else (i,b)::scale c xs

def neg (c : Nat) := 2-c%2

lemma cast_neg (c : Nat) : (neg c : ZMod 2)=-(c : ZMod 2) := by
  unfold neg
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt c (by decide : 0 < 2))),ZMod.natCast_mod]
  have hz : ((2 : Nat) : ZMod 2)=0 := ZMod.natCast_self 2
  rw [hz,zero_sub]

lemma eval_append (x y : Row) (v : Nat → ZMod 2) : eval (x++y) v=eval x v+eval y v := by
  induction x with
  | nil => simp [eval]
  | cons e xs ih => rcases e with ⟨i,c⟩; simp only [List.cons_append,eval,ih,add_assoc]

lemma eval_add (fuel : Nat) (x y : Row) (v : Nat → ZMod 2) :
    eval (add fuel x y) v=eval x v+eval y v := by
  induction fuel generalizing x y with
  | zero => exact eval_append x y v
  | succ f ih =>
    cases x with
    | nil => simp [add,eval]
    | cons hx xs =>
      cases y with
      | nil => simp [add,eval]
      | cons hy ys =>
        rcases hx with ⟨i,a⟩; rcases hy with ⟨j,b⟩
        by_cases hij : i < j
        · simp only [add,if_pos hij,eval,ih]; ring
        · by_cases hji : j < i
          · simp only [add,if_neg hij,if_pos hji,eval,ih]; ring
          · have he : i=j := by omega
            subst j
            by_cases hab : (a+b)%2=0
            · have hc : (a : ZMod 2)+(b : ZMod 2)=0 := by
                rw [← Nat.cast_add,← ZMod.natCast_mod (a+b) 2,hab,Nat.cast_zero]
              simp only [add,lt_self_iff_false,if_false,if_pos hab,eval,ih]
              linear_combination -(v i)*hc
            · simp only [add,lt_self_iff_false,if_false,if_neg hab,eval,ih,ZMod.natCast_mod,Nat.cast_add]
              ring

lemma eval_scale (c : Nat) (x : Row) (v : Nat → ZMod 2) :
    eval (scale c x) v=(c : ZMod 2)*eval x v := by
  induction x with
  | nil => simp [scale,eval]
  | cons e xs ih =>
    rcases e with ⟨i,a⟩
    by_cases hz : (c*a)%2=0
    · have hc : (c : ZMod 2)*(a : ZMod 2)=0 := by
        rw [← Nat.cast_mul,← ZMod.natCast_mod (c*a) 2,hz,Nat.cast_zero]
      simp only [scale,if_pos hz,ih,eval]
      linear_combination -(v i)*hc
    · simp only [scale,if_neg hz,eval,ih,ZMod.natCast_mod,Nat.cast_mul]
      ring

def combine (U : Nat → Row) : Row → Row → Row
  | [],x => x
  | (j,c)::rs,x =>
    let y := scale (neg c) (U j)
    combine U rs (add (x.length+y.length+1) x y)

lemma eval_combine (U : Nat → Row) (rs x : Row) (v : Nat → ZMod 2)
    (hz : ∀ e∈rs, eval (U e.1) v=0) : eval (combine U rs x) v=eval x v := by
  induction rs generalizing x with
  | nil => rfl
  | cons h rs ih =>
    rcases h with ⟨j,c⟩
    have hj : eval (U j) v=0 := hz (j,c) (by simp)
    have hr : ∀ e∈rs, eval (U e.1) v=0 := fun e he => hz e (by simp [he])
    simp only [combine]
    rw [ih _ hr,eval_add,eval_scale,hj,mul_zero,add_zero]

lemma eval_zero (x : Row) (v : Nat → ZMod 2)
    (hz : ∀ e∈x, v e.1=0) : eval x v=0 := by
  induction x with
  | nil => rfl
  | cons h xs ih =>
    rw [eval,hz h (by simp),mul_zero,zero_add,ih]
    exact fun e he => hz e (by simp [he])

def checkRow (N i : Nat) (A U R : Nat → Row) : Bool :=
  (R i).all (fun e => decide (e.1 < i)) &&
  (combine U (R i) (A i) == U i) &&
  (match U i with
    | [] => false
    | (j,c)::xs => decide (j=i ∧ c%2≠0) && xs.all (fun e => decide (i < e.1 ∧ e.1 < N)))

lemma kernel (N : Nat) (A U R : Nat → Row)
    (valid : ∀ i < N, checkRow N i A U R=true)
    (v : Nat → ZMod 2) (vanish : ∀ i < N, eval (A i) v=0) : ∀ i < N, v i=0 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have data (i : Nat) (hi : i < N) :
      (∀ e∈R i, e.1 < i) ∧ combine U (R i) (A i)=U i ∧
      ∃ c xs, U i=(i,c)::xs ∧ c%2≠0 ∧ ∀ e∈xs, i < e.1 ∧ e.1 < N := by
    have h := valid i hi
    simp only [checkRow,Bool.and_eq_true] at h
    have refs : ∀ e∈R i, e.1 < i := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1.1
    have eq : combine U (R i) (A i)=U i := by
      simpa only [beq_iff_eq] using h.1.2
    refine ⟨refs,eq,?_⟩
    cases hu : U i with
    | nil => simp [hu] at h
    | cons e xs =>
      rcases e with ⟨j,c⟩
      have ht : j=i ∧ c%2≠0 := by
        have hh := h.2
        simp only [hu,Bool.and_eq_true] at hh
        exact of_decide_eq_true hh.1
      obtain ⟨rfl,hc⟩ := ht
      refine ⟨c,xs,rfl,hc,?_⟩
      have hh : c%2≠0 ∧ ∀ e∈xs, j < e.1 ∧ e.1 < N := by
        simpa only [hu,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,true_and] using h.2
      exact hh.2
  have upper (i : Nat) : i < N → eval (U i) v=0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hd := data i hi
      rw [← hd.2.1,eval_combine]
      · exact vanish i hi
      · intro e he
        exact ih e.1 (hd.1 e he) (by have := hd.1 e he; omega)
  have backward (d : Nat) : ∀ i < N, N-i=d → v i=0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi hd
      obtain ⟨c,xs,he,hc,ht⟩ := (data i hi).2.2
      have hx : eval xs v=0 := by
        apply eval_zero
        intro e he
        have hb := ht e he
        exact ih (N-e.1) (by omega) e.1 hb.2 rfl
      have h := upper i hi
      rw [he,eval,hx,add_zero] at h
      have nc : (c : ZMod 2)≠0 := by
        intro hz
        apply hc
        have hval := congrArg ZMod.val hz
        simpa only [ZMod.val_natCast,ZMod.val_zero] using hval
      exact (mul_eq_zero.mp h).resolve_left nc
  exact fun i hi => backward (N-i) i hi rfl

lemma eval_cast (x : Row) (v : Nat → ZMod 2) :
    eval x v=U1ModularCertificate.eval (x.map (fun e => (e.1,(e.2 : ZMod 2)))) v := by
  induction x with
  | nil => rfl
  | cons e xs ih => simp only [eval,List.map_cons,U1ModularCertificate.eval,ih]

end U1NaturalCertificateTwo
namespace U1PackedRows

def signedResidueTwo (n : Nat) : Nat :=
  if n%2=0 then n/2 else U1NaturalCertificateTwo.neg (n/2)

def naturalTwo (fuel n : Nat) : U1NaturalCertificateTwo.Row :=
  (unpack fuel n).map (fun e => (e.1,signedResidueTwo e.2))

lemma signedResidueTwo_cast (n : Nat) : (signedResidueTwo n : ZMod 2)=(signed n : ZMod 2) := by
  by_cases he : n%2=0
  · simp only [signedResidueTwo,signed,if_pos he,Int.cast_natCast]
  · simp only [signedResidueTwo,signed,if_neg he,U1NaturalCertificateTwo.cast_neg,Int.cast_neg,Int.cast_natCast]

lemma naturalTwo_cast (fuel n : Nat) :
    (naturalTwo fuel n).map (fun e => (e.1,(e.2 : ZMod 2)))=
    (integers fuel n).map (fun e => (e.1,(e.2 : ZMod 2))) := by
  simp only [naturalTwo,integers,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  exact Prod.ext rfl (signedResidueTwo_cast e.2)
end U1PackedRows

namespace U1FiniteGeometry
open U1ModularCertificate
variable {r : Nat} [NeZero r]

lemma finite_kernel_of_injective_two (N : Nat) (P Q : Finset (ZMod r))
    (tree : ZMod r → ZMod r → Nat) (coord : ZMod r → ZMod r → Nat)
    (columns : Nat → ZMod r × ZMod r) (origin : Nat → Nat)
    (I : Nat → Row Int)
    (modular : ∀ w : Nat → ZMod 2,
      (∀ i : Fin N, eval ((I i.val).map (fun e => (e.1,(e.2 : ZMod 2)))) w=0) →
      ∀ i < N, w i=0)
    (treeValid : ∀ k u, treeCheck P Q tree k u=true)
    (coordValid : ∀ k u, coordinateCheck N tree coord columns k u=true)
    (sourceValid : ∀ i < N, sourceCheck P Q coord origin I i=true)
    (boundValid : ∀ i < N, ∀ e∈I i, e.1 < N)
    (F : ZMod r → ZMod r → ℂ)
    (left : ∀ k u, u∈P → F k (u+1)=F k u)
    (right : ∀ k v, v∈Q → F k (k-v-1)=F k (k-v))
    (leftMixed : ∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0)
    (rightMixed : ∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) :
    ∀ k i j, F k i=F k j := by
  let v (i : Nat) := F (columns i).1 (columns i).2-F (columns i).1 0
  have normal := coordinates N P Q tree coord columns treeValid coordValid F left right
  have orig (i : Fin N) : eval ((I i.val).map (fun e => (e.1,(e.2 : ℂ)))) v=0 := by
    have hs := sourceValid i.val i.isLt
    simp only [sourceCheck,Bool.and_eq_true] at hs
    have he : normalize (rawRow coord (rowMode origin i.val) (rowBase origin i.val))=I i.val :=
      of_decide_eq_true hs.2
    rw [← he,row_equation coord F v normal]
    by_cases hz : origin i.val%2=0
    · have hm : rowMark origin i.val∈P := by simpa only [if_pos hz,decide_eq_true_eq] using hs.1
      simpa only [rowBase,if_pos hz] using leftMixed (rowMode origin i.val) (rowMark origin i.val) hm
    · have hm : rowMark origin i.val∈Q := by simpa only [if_neg hz,decide_eq_true_eq] using hs.1
      simpa only [rowBase,if_neg hz] using rightMixed (rowMode origin i.val) (rowMark origin i.val) hm
  have zero : ∀ i < N, v i=0 :=
    U1ModularLift.rows_lift_two (fun i : Fin N => I i.val)
      (fun i e he => boundValid i.val i.isLt e he) modular v orig
  have constant (k u : ZMod r) : F k u=F k 0 := by
    apply sub_eq_zero.mp
    rw [normal k u]
    by_cases hz : coord k u=0
    · rw [if_pos hz]
    · rw [if_neg hz]
      have hb : coord k u≤N ∧ columns (coord k u-1)=(k,representative tree k u) := by
        have h := coordValid k u
        simpa only [coordinateCheck,if_neg hz,decide_eq_true_eq] using h
      exact zero _ (by omega)
  exact fun k i j => (constant k i).trans (constant k j).symm
end U1FiniteGeometry
namespace U1NaturalGeometry
open U1ModularCertificate
variable {r : Nat} [NeZero r]

lemma kernel_two (hr : 3≤r) (N : Nat) (PN QN : Finset Nat) (P Q : Finset (ZMod r))
    (pc : ∀ u∈PN, (u : ZMod r)∈P) (qc : ∀ u∈QN, (u : ZMod r)∈Q)
    (t c : Nat → Nat → Nat) (C : Nat → Nat × Nat) (origin : Nat → Nat)
    (I : Nat → Row Int) (A U R : Nat → U1NaturalCertificateTwo.Row)
    (compatible : ∀ i < N, (A i).map (fun e => (e.1,(e.2 : ZMod 2)))=
      (I i).map (fun e => (e.1,(e.2 : ZMod 2))))
    (nodesValid : ∀ k < r, ∀ u < r,
      (treeCheck (r:=r) PN QN t k u && coordinateCheck (r:=r) N t c C k u)=true)
    (sourcesValid : ∀ i < N, sourceCheck (r:=r) PN QN c origin I i=true)
    (modularValid : ∀ i < N, (U1NaturalCertificateTwo.checkRow N i A U R &&
      (I i).all (fun e => decide (e.1 < N)))=true) :
    ∀ (F : ZMod r → ZMod r → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  have hm (i : Nat) (hi : i < N) : U1NaturalCertificateTwo.checkRow N i A U R=true ∧
      ∀ e∈I i, e.1 < N := by
    simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using modularValid i hi
  have logical (w : Nat → ZMod 2)
      (vanish : ∀ i : Fin N, eval ((I i.val).map (fun e => (e.1,(e.2 : ZMod 2)))) w=0) :
      ∀ i < N, w i=0 := by
    apply U1NaturalCertificateTwo.kernel N A U R (fun i hi => (hm i hi).1) w
    intro i hi
    rw [U1NaturalCertificateTwo.eval_cast,compatible i hi]
    exact vanish ⟨i,hi⟩
  apply U1FiniteGeometry.finite_kernel_of_injective_two N P Q (fieldTree t) (fieldCoord c) (fieldColumns C)
    origin I logical
  · intro k u
    have h : treeCheck (r:=r) PN QN t k.val u.val=true ∧
        coordinateCheck (r:=r) N t c C k.val u.val=true := by
      simpa only [Bool.and_eq_true] using nodesValid k.val (ZMod.val_lt k) u.val (ZMod.val_lt u)
    exact tree_cast PN QN P Q pc qc t k u h.1
  · intro k u
    have h : treeCheck (r:=r) PN QN t k.val u.val=true ∧
        coordinateCheck (r:=r) N t c C k.val u.val=true := by
      simpa only [Bool.and_eq_true] using nodesValid k.val (ZMod.val_lt k) u.val (ZMod.val_lt u)
    exact coordinate_cast N t c C k u h.2
  · exact fun i hi => source_cast hr PN QN P Q pc qc c origin I i (sourcesValid i hi)
  · exact fun i hi => (hm i hi).2
end U1NaturalGeometry

namespace Seed14_18_23
open U1PackedRows
def PN : Finset Nat := {0,2,5,7,10,12,15,17,20}
def QN : Finset Nat := {0,4,9,13,18}
def P : Finset (ZMod 23) := PN.image (fun u : Nat => (u : ZMod 23))
def Q : Finset (ZMod 23) := QN.image (fun u : Nat => (u : ZMod 23))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def certificate : U1CertificateTable.Table (Nat × Nat × Nat) := (.b (.b (.b (.b (.b (.b (.b (.b (.v (3406037122,3405906049,0)) (.v (50735660096838451330,50731156462851211393,0))) (.b (.v (777509572276371710698053835523,861651337951333928308387750017,1057102593)) (.v (846833534754762607706966984706,8462837280995717203255425,35440721966934602071127102342141929545601708309002455041)))) (.b (.b (.v (57076657986067632258,57072154369260130433,0)) (.v (64570687346954342402,8462833822204814784876673,5629396061861054303571969))) (.b (.v (53327494876479369347,53325243042305814657,0)) (.v (841921480260773800646900196226,28801,2484417392614522362417362438262682062013183053227114764322314212252662815097426164843717099940450398935320250530936302523015665689473))))) (.b (.b (.b (.v (3758360706,3758229633,0)) (.v (64859054065265690755,64854550448458320001,0))) (.b (.v (211159131367426,3405916289,10241)) (.v (46988658592415235331,2497789461000133980770218764284175875708184705,3454447623724927171116068889288654612632416878526886537289002588914149227713097413486464693583105)))) (.b (.b (.v (747836299128318533340693399682,8122824876482327857993857,805439617)) (.v (1020146953350317321948498368514,19396906866045071419618801390913874712705,856697651052526326002797910017))) (.v (64859005686351542402,64854502069544040577,0))))) (.b (.b (.b (.b (.v (472827732165762,472810552165505,0)) (.v (1084558369918933513687657613058,1049819168400620038419455820929,233114534283009))) (.b (.v (1089510772315322746006975947906,1089433400767715000943634424961,0)) (.v (65144973283847181698,25729,129813403234484447888843192766961025)))) (.b (.b (.v (3070497922,3070366849,0)) (.v (1119181740922012588097709413379,1119144981757865429605051159681,5478271399300550503830529))) (.v (1084559541070142467003730237954,8273942333408773532693633,197930246085121)))) (.b (.b (.b (.v (47851095738542328962,47848843904368643201,0)) (.v (64282584516013730178,8576176958892748335893633,10625))) (.b (.v (58517915419254467587,446422172445825,11265)) (.v (1094421202302559287385646305282,65142798417030966401,8116918374372356104287044288847334448317490808405786262413767303360366110075397860751547960602932002118344773633)))) (.b (.b (.v (51312151618858130562,51307648002050628737,0)) (.v (8614541290926801867244546,2531240663868521630861819953433337348191575169,114885485393465880391609313143161857))) (.v (63994253002089446530,63989749368102206593,0)))))) (.b (.b (.b (.b (.b (.v (3305374338,3305243265,0)) (.v (64859038670945403522,64854535054137901697,0))) (.b (.v (950861148205307201964954886786,950783776362553803504894485121,0)) (.v (59094332190337930114,19056620604916344599962111795904462873217,15653761238378852389151330607501028758401)))) (.b (.b (.v (55921596849650537090,55919345015476851329,0)) (.v (1124133161082028332423684954370,43486373247904153101480070672474011080741169678342312577,5818286686071521022187777))) (.b (.v (55923679323549348226,55919364807055258241,12673)) (.v (7934225081203041501580418,29313,145257702402213724246842601815142060199524347266092771489473543447733942197837486761794432670904305857398429012996441377921))))) (.b (.b (.b (.v (3439594114,3439463041,0)) (.v (63994338746632115458,63989839528726776449,5377))) (.b (.v (433260547287554,3607243393,10753)) (.v (886487396930845696488104137602,1134000262230442938598189853313,2351328147290553238656588801277168470538033523624692259897395919654404788489835235302729263375110721534970149802695252347968936874881)))) (.b (.b (.v (1084518022282279379765098317570,8273942333430762943158913,872548097)) (.v (63127424423382363394,8273942621680931243711105,11521))) (.v (64282584516349278850,64278080899541777025,0))))) (.b (.b (.b (.b (.v (193549161465474,193531981465217,0)) (.v (63127393637056792194,63125141802883106433,0))) (.b (.v (1094462608321726523966493173378,1094385236478973125523612509825,0)) (.v (6914462837596745848196738,2542391291682158291469223141656724248606172801,11534506057829866495759357749242817475349595829793355484865869780297457995393)))) (.b (.b (.v (3439597186,3439466113,0)) (.v (1025136945786504142501051631746,147986655167045402933305385771226753,43525267315142822017))) (.v (61398004783026288259,61395752948852733569,0)))) (.b (.b (.b (.v (54192148620582981250,54189896786409295489,0)) (.v (60245074481856658307,60242822648001875585,15233))) (.b (.v (1084559049940859939817263598082,8576175805938257843334785,1459751425)) (.v (1069665537493896876476074298754,499199250689665,1078676590219138674822745663873540558583439383333732989465692728120627176905558927879328032977652341021135753665711489)))) (.b (.b (.v (1044905149684356181768060411522,1044866463762976104821129617025,0)) (.v (1069663875196106871909187323778,43486384940017605782664783138455119348931469807192268417,856699502222493482500254467969))) (.v (61686263729803902595,61684011912810086017,0))))))) (.b (.b (.b (.b (.b (.b (.v (3271819650,3271688577,0)) (.v (54768637943847730691,62548665657567887745,15873))) (.b (.v (851786579411730817927558203394,1000300735689533277441687167361,2049)) (.v (52753248521854258434,1099337374441574403760529236353,45831215877405674753)))) (.b (.b (.v (64570654379657662850,64566150745670422913,0)) (.v (8463424122356060228293122,148635662563876872554377125900210561,4798255813966868697453057))) (.b (.v (55059175094958305666,55054671478150803841,0)) (.v (1010281703404721606221342449666,29057,1113153608680906692897886931805723565992862189970174332983165830069963783567134556175512901996998015566865463769178113))))) (.b (.b (.b (.v (2248411522,2248280449,0)) (.v (1089509072259063128543774249218,325928736291666393696206588749886385155806872095105,270499036926209))) (.b (.v (182553676220675,499199049345409,386009345)) (.v (1074655265165983463560463130754,19311833029154059360288413639832875723137,11817204607754509037839081964721656694255973511893877361624143959091123986561)))) (.b (.b (.v (762652251741475847221195180674,8576168888310272780016001,838994561)) (.v (886446822360333021485245796098,1674887226991323160273815711714521928831694844761155859092220390427031853441636737,1884514204046515281707961174719818612611354369))) (.v (63415621813094726018,63413369978921040257,0))))) (.b (.b (.b (.b (.v (189151098176898,189133918176641,0)) (.v (61976728329974465922,61972224695987225985,0))) (.b (.v (1025097429325262147193525373314,1104288416785463586644673308033,1241647489)) (.v (57364969743662197634,331774798595234995139203468713746757444218468328833,55919314228916398977)))) (.b (.b (.v (3758364034,3758232961,0)) (.v (62264894934619533186,8160603808437644902421889,12161))) (.v (47853343124069037443,47848839507261666689,0)))) (.b (.b (.b (.v (49582723181838732674,49578219565031230849,0)) (.v (53041494310193993218,8538395721120810457517441,2248283649))) (.b (.v (41224011486610075011,41219507869802704257,0)) (.v (792402291676192366318116409474,503597213314433,3638010155463916418003289499831480881130879853681586940572171032542165158852720800340450379698305)))) (.b (.b (.v (17010117834434806019,492601996352897,12396179981833732353)) (.v (990474246909586642753580047362,2553541664280125543680599983496299191080213889,6120528229132902296853505))) (.v (48429797279437045122,48425293662629543297,0)))))) (.b (.b (.b (.b (.b (.v (211141280400258,211124100400001,0)) (.v (66009739179260658563,66007487345087103873,0))) (.b (.v (1074615521719573212124798127875,950783738583621914159252382593,1140985601)) (.v (960725869557145686517066507778,19311834976285188464815000687774028424065,124621136087228365408917661195314689)))) (.b (.b (.v (663617124155930429795193983747,56207401666761331585,4865)) (.v (1104328198592744902018363302658,1104289512388899221370724045697,1946297089))) (.v (56211969056182643459,433228032914305,11009)))) (.b (.b (.b (.v (3590720387,3590458241,0)) (.v (1025136114659224231501600525186,8576174941273518204144513,43236990760056392577))) (.b (.v (499231278500355,499199015791489,2561)) (.v (63994165023207724162,66007507137722477441,27246556761994012600722262133675675931407519629604481628830743427498836525563155034845353089)))) (.b (.b (.v (60247361449147898754,60242857832340396929,0)) (.v (5176335961397878287892994,8273942333428564859444097,1917965747196620756208340381610738840418517505))) (.v (48718034252608060291,48713530635800689537,0))))) (.b (.b (.b (.b (.v (3456501635,3456239489,0)) (.v (41798222655286293378,7442800932447947281549185,1795306369))) (.b (.v (1134075744814449502709948491650,1133998373266844009429240784769,0)) (.v (985484065572978070327533113986,146688571049042499488203820331329409,1519261584805158915468406764073515000927870471744165416756381315584302767663092353)))) (.b (.b (.v (6951952388323669421987203,492601476257665,738334081)) (.v (1134037172508588149070046305411,2553541834417414717132784096217033501436958593,5213815129271557603597441))) (.v (55633309297937757955,51307648001731868545,14081)))) (.b (.b (.b (.v (61976730527940743042,61972226893953503105,0)) (.v (594292935309763132697751194626,7933927046714769046392705,94765082524873121401333567748967425))) (.b (.v (208941938509699,453019208658817,369231745)) (.v (63706055593838264323,3791810433,28265082520888699798527416979806922619187316795205537080988892948400453116344472955990982657)))) (.b (.b (.v (822114250449320312294726705026,822036878901712567214205443969,0)) (.v (40356782700870632067,146688521531025356940163548503498625,693290170310742578272254689921))) (.v (66009739179713773442,66007487345540087681,0)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (3607363842,3607232769,0)) (.v (53906244794694648066,53901741177887146241,0))) (.b (.v (1114231114451324006240426008834,1114192428234796024131322257665,0)) (.v (29115800229893243267,1114192466018051421897241026817,124621136084168239357726139548303745)))) (.b (.b (.v (64282549332262392066,64278045715454890241,0)) (.v (1119222088826720998213114275586,1119144830642137968980344852737,2114070273))) (.b (.v (49003993054581108995,49001741220407554305,0)) (.v (8085617221526226079057154,28929,64507378284434635299832673379328127389435224940379033565528605152992330519514722005797098113090899996181761))))) (.b (.b (.b (.v (3808823555,3808561409,0)) (.v (931013797439149337186589347074,18461114780057540571844434181279998691585,4533794644006088541867265))) (.b (.v (453051706248067,470611612805377,2945)) (.v (3816586103601811274728962,2553541579210831897564175920657010865576503553,5219798318769802248395343739103862824324763967547703516820386224652955996558814945304974833781338474319592438516419712000791260464325051998837802497)))) (.b (.b (.v (3816571977942849934459266,8576171770704194384828673,46196970357121)) (.v (8010048405138377000879746,12947995356438392092530849628803685337567953305230152239898172244030134573313,1951415418759309094873018473010990090176038529))) (.v (43818025498448377858,60531081610549934337,14337))))) (.b (.b (.b (.b (.v (433242662765826,433225482765569,0)) (.v (65721486813212067074,65719234979038381313,0))) (.b (.v (1104327707474412993890606123394,1104289021257885011765329274113,2433)) (.v (970627727577383579391009105666,146688571049118057351912142384817409,84550401227667444661855238741121578743071134770785126763516932676265729)))) (.b (.b (.v (3389265154,3389134081,0)) (.v (1119218953177105759440661124098,19056608922164232293902868247791150454017,1884513778687715232195694778144318827329098753))) (.v (51023765128010276098,7669474235432697914864897,1711414529)))) (.b (.b (.b (.v (1015193719806472028092472101891,58513383216319171841,419564545)) (.v (782499980592097882800547694850,8160605249624710637047041,757663694623094295081047427329))) (.b (.v (466245979998979,466213348191489,2817)) (.v (831979198761825140054107104770,490403057003777,3621323393326326312920724724631663009143328102713237880824116508595312829772329492376868171687425)))) (.b (.b (.v (16721880861196550275,446421971115265,11819712632443764865)) (.v (1054847847052181923973747189634,1069626926837538485264315473153,114236468092207408463909852587108225))) (.v (63415621813212036355,63413369979038481665,0)))))) (.b (.b (.b (.b (.b (.v (446437557273346,446420377273089,0)) (.v (708184098949979828774521672066,497000042873601,38048868178631725441))) (.b (.v (1035002384933431772048848722819,1030012052213613736567999963905,1157766017)) (.v (802267428595700286687680008323,2542390440969101551231791476773048267938358017,36015415102323247634448596132723024678943641731397193857)))) (.b (.b (.v (56211973471207691010,56207469837220451073,0)) (.v (47853321133417180290,8198381875613871923942145,2013408385))) (.v (55923848632435356418,55919345015627854593,0)))) (.b (.b (.b (.v (3238398723,3238136577,0)) (.v (49870940380695111938,8160606114320237105138433,1979853057))) (.b (.v (433261335816963,433226975947521,0)) (.v (980530454535829146723355599746,147986645263827323275718573877783297,11986822357325798840746015485266218209470127068143004139547819081096019190657)))) (.b (.b (.v (50159212521763248898,50154708904955747073,0)) (.v (1054808745845883885786616957698,8273942333437360969243393,6838321305122684119681793))) (.v (62264980679380318978,62260477062572817153,0))))) (.b (.b (.b (.b (.v (3070494466,3070363393,0)) (.v (63705983043217140354,63701637738921084673,10881))) (.b (.v (990434843466071345167916735491,1094384745356606009722622060289,1291983873)) (.v (1035041788372625835005103579394,19396904269906545899198049542956625585921,2285930850325268630107850694555954573197058305)))) (.b (.b (.v (8387571398779420826539139,488203412969217,704779393)) (.v (1119220804356582297337736863362,2508939748526860406218352106468960269051778817,14122486043964975358647361874481356349057))) (.v (55633357660376938243,55631105843383121665,0)))) (.b (.b (.b (.v (62553169274207604482,62548665657400102657,0)) (.v (985523507085961216916178871426,331774742843371999461618348818130963675685383720705,37760661991769384065))) (.b (.v (41221673941834536834,8462828922163074538024705,6017)) (.v (1134077369311692351825019936514,503597263646465,3688073242829323166306250593775051304490179736296081286646777567862655700784702557895851675623169)))) (.b (.b (.v (1069703240860401928809547570946,1069625869017646278566853353217,0)) (.v (945870740196548586067380806402,1089433816348935935167037595393,6309424041327410884518657))) (.v (57650906538105388803,57648654703931834113,0))))))) (.b (.b (.b (.b (.b (.b (.v (1610875394,1610744321,0)) (.v (65144973283964502531,65142721449790947841,0))) (.b (.v (931053162800226073576514920962,930975791252620580295807214081,0)) (.v (970627803144761221074211186306,43103261054756531907536951719481495869912466786625937921,638486174753225873501139098096919338211875963888480926301235062401)))) (.b (.b (.v (63703744436586811906,63701492602413126145,0)) (.v (1035040164174568295550492615298,43677946882625841464605319796412577325122518710076199425,5780507754215160863138433))) (.b (.v (53906244795550151171,53901741178742780417,0)) (.v (777547955972633562961959853954,29185,1118078897032424021069554453534067731698080176878262248629815325982803229602457757021657415127806713195142685348994945))))) (.b (.b (.b (.v (3557165571,3556903425,0)) (.v (54194439986759477378,58513431595015358977,10369))) (.b (.v (472844845066754,472810485066241,0)) (.v (1039953805092294548690896822402,19226764384554953886728088925261711698433,91020837793296946060077233243927482452376443205663228788459283176104065)))) (.b (.b (.v (2192078484294245194006658,8009487216272695655275009,43997879992449)) (.v (1114229263267521743309460871938,1114193070484131765548419799553,14803055321076507099423315103414350912257))) (.v (54480440569989708291,54478188735816153601,0))))) (.b (.b (.b (.b (.v (428845337675266,428828157675009,0)) (.v (61686224163424190083,60242857832743060993,16001))) (.b (.v (1089471784456484820607970971907,1104288681247498253946916578817,1224872193)) (.v (3854363303793345530561282,8500619383395011107382785,87569915254564076699956004527349262600117778698600547954097926556484353)))) (.b (.b (.v (2248414722,2248283649,0)) (.v (7292251293721018327368578,2442037087577011791598726831554148231033280001,1906814098526147657332983538591710985366668161))) (.v (53327494875992962562,53325243041819276801,0)))) (.b (.b (.b (.v (58229693856425971202,58225190222438731265,0)) (.v (31998095195350893059,139549048977355686009300898415791617,549687690153651206662387794433))) (.b (.v (42662904987396740866,8387270770217779783151105,5889)) (.v (901304331792770400154280137347,3724701185,3654698445391116240322625240061232418548579492415739403194655145995654256461365416600842147074689)))) (.b (.b (.v (8614499206925733838849154,8613956178959693269573121,129759820514433)) (.v (926063170656883617554353234946,1134000375566085590571720793601,273314186728892454335770809750586176878348140160001))) (.v (62550917491322011139,62548665657148456449,0)))))) (.b (.b (.b (.b (.b (.v (442038739010562,442021559010305,0)) (.v (52176831769309627394,52172328135322387457,0))) (.b (.v (1099375682856387418019206669314,1099336996639861687692736734209,0)) (.v (1109275198286551179887462715779,145390481978939424191332510150583297,911168183934888261831813632385)))) (.b (.b (.v (62841217130221147138,62836713513413645313,0)) (.v (960764139611085376258941651586,1084481905073761125826700661761,204527198407297))) (.v (65721486812339641730,8613956178988280689341441,7553)))) (.b (.b (.b (.v (59094428966252186626,59089925332264946689,0)) (.v (906252956284732165185935379971,8387276246682888334101505,101172736298497))) (.b (.v (428864077835267,428829717965825,0)) (.v (5705249366166784071565954,64854574637982575617,12156441832360003288668042613035810949996504608711709457914920379531697193601)))) (.b (.b (.v (53903940235720793090,53901688401547107329,0)) (.v (60535484090138507394,8538397450560242727410689,395843966482561))) (.v (62550908694926998531,62548656860753443841,0))))) (.b (.b (.b (.b (.v (3389261826,3389130753,0)) (.v (61398004783177418754,61395752949003732993,0))) (.b (.v (446454871500802,446420511500289,0)) (.v (1074654434317998842027467743746,8613955890771098811394049,89295388042537738711295488384812746464745561221570664113400776816206337)))) (.b (.b (.v (2229856263229100695879938,8462837857443272967985153,37400827003137)) (.v (1134075971491787701731774045314,1129048275395674979304573392897,6611657513878886149135489))) (.v (60535468696254289538,60531081611170691073,5761)))) (.b (.b (.b (.v (1000338174885118541459498602371,61972088354615988225,3969)) (.v (797355487440524689927599164930,8387276534944050442293249,202328678469121))) (.b (.v (442057915379715,442023555510273,0)) (.v (8576743335832630530934146,503597330755585,18700751748649013254169688444169359086881201283856437129308106357744150964219940616298100976636614085991753627134451806241949057)))) (.b (.b (.v (916197580093313628739129974786,916120208545705883675788451841,0)) (.v (1044944591188978448425822854018,1114193032703470526931669245953,48137043494664543105))) (.v (50733375311642378243,50731123477468823553,0)))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def geometry : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 0) (.v 27525769)) (.v 1633)) (.b (.v 15598385) (.v 23855993))) (.b (.b (.v 20448169) (.v 2360305)) (.b (.v 15860409) (.v 18613521)))) (.b (.b (.b (.v 8257752) (.v 21234985)) (.b (.v 1180176) (.v 11272240))) (.b (.b (.v 5375081) (.v 28967080)) (.b (.v 10879384) (.v 13370329))))) (.b (.b (.b (.b (.b (.v 28312441) (.v 1836569)) (.v 9699784)) (.b (.v 10617481) (.v 5243096))) (.b (.b (.v 23593729) (.v 18482521)) (.b (.v 529) (.v 5111904)))) (.b (.b (.b (.v 1081) (.v 16515192)) (.b (.v 13631848) (.v 28705705))) (.b (.b (.v 1966560) (.v 0)) (.b (.v 22282985) (.v 22808401)))))) (.b (.b (.b (.b (.b (.b (.v 14025401) (.v 3539280)) (.v 17040129)) (.b (.v 27001841) (.v 529))) (.b (.b (.v 23986753) (.v 11011225)) (.b (.v 29229945) (.v 11797969)))) (.b (.b (.b (.v 14418328) (.v 2490848)) (.b (.v 12059825) (.v 17694960))) (.b (.b (.v 15335712) (.v 24380257)) (.b (.v 28180528) (.v 20840568))))) (.b (.b (.b (.b (.v 529) (.v 4718688)) (.b (.v 9044304) (.v 22939041))) (.b (.b (.v 7864776) (.v 1442320)) (.b (.v 20972769) (.v 14287136)))) (.b (.b (.b (.v 12714224) (.v 16909105)) (.b (.v 0) (.v 25559617))) (.b (.b (.v 10486385) (.v 12322521)) (.b (.v 16384937) (.v 7603185))))))) (.b (.b (.b (.b (.b (.b (.b (.v 23461984) (.v 29491440)) (.v 12846257)) (.b (.v 10748312) (.v 13238752))) (.b (.b (.v 524816) (.v 25821232)) (.b (.v 28836128) (.v 27919201)))) (.b (.b (.b (.v 22151985) (.v 20710265)) (.b (.v 26477121) (.v 17302681))) (.b (.b (.v 15073977) (.v 18875137)) (.b (.v 3015665) (.v 529))))) (.b (.b (.b (.b (.v 2884064) (.v 0)) (.b (.v 28442864) (.v 30016305))) (.b (.b (.v 21889384) (.v 11404201)) (.b (.v 21103217) (.v 11929305)))) (.b (.b (.b (.v 19137161) (.v 16647393)) (.b (.v 6422984) (.v 529))) (.b (.b (.v 529) (.v 6160480)) (.b (.v 21627216) (.v 13895073)))))) (.b (.b (.b (.b (.b (.b (.v 27656480) (.v 22414249)) (.v 24904040)) (.b (.v 1081) (.v 24117368))) (.b (.b (.v 14680232) (.v 23069417)) (.b (.v 2228704) (.v 0)))) (.b (.b (.b (.v 25298433) (.v 529)) (.b (.v 21496577) (.v 17827161))) (.b (.b (.v 22676345) (.v 12976584)) (.b (.v 18219657) (.v 7078104))))) (.b (.b (.b (.b (.v 11665528) (.v 26215097)) (.b (.v 27263913) (.v 2753521))) (.b (.b (.v 0) (.v 1633)) (.b (.v 16122673) (.v 23331705)))) (.b (.b (.b (.v 8651088) (.v 20185496)) (.b (.v 5506153) (.v 18743464))) (.b (.b (.v 19267800) (.v 13108521)) (.b (.v 1311248) (.v 5898288)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 11534384) (.v 14811833)) (.v 12845176)) (.b (.v 19661665) (.v 25428905))) (.b (.b (.v 14549472) (.v 0)) (.b (.v 25952496) (.v 25690929)))) (.b (.b (.b (.v 20579073) (.v 9961808)) (.b (.v 529) (.v 17301600))) (.b (.b (.v 14942857) (.v 10092760)) (.b (.v 10880465) (.v 786960))))) (.b (.b (.b (.b (.v 12452777) (.v 18351089)) (.b (.v 24642233) (.v 28574465))) (.b (.b (.v 24773425) (.v 26084217)) (.b (.v 26346049) (.v 11928201)))) (.b (.b (.b (.v 3407968) (.v 16646312)) (.b (.v 13632929) (.v 2621920))) (.b (.b (.v 529) (.v 17563696)) (.b (.v 16253216) (.v 13893992)))))) (.b (.b (.b (.b (.b (.b (.v 19006185) (.v 22545273)) (.v 17171249)) (.b (.v 0) (.v 5767745))) (.b (.b (.v 19923064) (.v 16777913)) (.b (.v 27132841) (.v 27788273)))) (.b (.b (.b (.v 25297352) (.v 2491929)) (.b (.v 9306328) (.v 17826080))) (.b (.b (.v 15336793) (.v 13762968)) (.b (.v 4063328) (.v 20316328))))) (.b (.b (.b (.b (.v 26608193) (.v 19530377)) (.b (.v 27394937) (.v 12190152))) (.b (.b (.v 2098161) (.v 529)) (.b (.v 15991553) (.v 8126800)))) (.b (.b (.b (.v 12715305) (.v 22020456)) (.b (.v 5505072) (.v 13500536))) (.b (.b (.v 15728808) (.v 13107440)) (.b (.v 28050393) (.v 0))))))) (.b (.b (.b (.b (.b (.b (.b (.v 23463065) (.v 26738976)) (.v 9437400)) (.b (.v 10749393) (.v 393744))) (.b (.b (.v 529) (.v 11010144)) (.b (.v 4456784) (.v 11796888)))) (.b (.b (.b (.v 24249185) (.v 20711369)) (.b (.v 12058744) (.v 17433273))) (.b (.b (.v 15204592) (.v 24511281)) (.b (.v 0) (.v 26870337))))) (.b (.b (.b (.b (.v 529) (.v 29360176)) (.b (.v 25166112) (.v 22937960))) (.b (.b (.v 21890465) (.v 29753824)) (.b (.v 20971688) (.v 14156016)))) (.b (.b (.b (.v 19138265) (.v 21365505)) (.b (.v 7734257) (.v 529))) (.b (.b (.v 12583489) (.v 12321417)) (.b (.v 21628297) (.v 6947272)))))) (.b (.b (.b (.b (.b (.b (.v 27657561) (.v 1835488)) (.v 25035160)) (.b (.v 3670112) (.v 29622440))) (.b (.b (.v 3932376) (.v 18481440)) (.b (.v 2229785) (.v 1081)))) (.b (.b (.b (.v 0) (.v 5636673)) (.b (.v 21497681) (.v 23724921))) (.b (.b (.v 15467433) (.v 12977665)) (.b (.v 19399353) (.v 22807297))))) (.b (.b (.b (.b (.v 21758120) (.v 21233904)) (.b (.v 29885401) (.v 0))) (.b (.b (.v 5374000) (.v 11141240)) (.b (.v 20054376) (.v 23200681)))) (.b (.b (.b (.v 18088825) (.v 6554056)) (.b (.v 29098633) (.v 18612440))) (.b (.b (.v 19268881) (.v 10355024)) (.b (.v 529) (.v 5899369))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 529) (.v 14811304)) (.v 4194400)) (.b (.v 19661136) (.v 25428376))) (.b (.b (.v 8782280) (.v 529)) (.b (.v 4325592) (.v 25690400)))) (.b (.b (.b (.v 20578544) (.v 21235537)) (.b (.v 0) (.v 11272769))) (.b (.b (.v 14942328) (.v 28967609)) (.b (.v 10879913) (.v 13370881))))) (.b (.b (.b (.b (.v 12452248) (.v 18350560)) (.b (.v 24641704) (.v 28573936))) (.b (.b (.v 24772896) (.v 26083688)) (.b (.v 26345520) (.v 11927672)))) (.b (.b (.b (.v 1633) (.v 16515721)) (.b (.v 13632377) (.v 6816200))) (.b (.b (.v 1967089) (.v 529)) (.b (.v 22283537) (.v 8388944)))))) (.b (.b (.b (.b (.b (.b (.v 19005656) (.v 22544744)) (.v 17170720)) (.b (.v 1049104) (.v 5767216))) (.b (.b (.v 3801184) (.v 16777384)) (.b (.v 27132312) (.v 27787744)))) (.b (.b (.b (.v 14418857) (.v 2491377)) (.b (.v 12060377) (.v 17695489))) (.b (.b (.v 15336241) (.v 24380809)) (.b (.v 28181057) (.v 20841097))))) (.b (.b (.b (.b (.v 26607664) (.v 19529848)) (.b (.v 27394408) (.v 22939593))) (.b (.b (.v 2097632) (.v 0)) (.b (.v 15991024) (.v 14287665)))) (.b (.b (.b (.v 12714753) (.v 4850000)) (.b (.v 529) (.v 4980832))) (.b (.b (.v 10486937) (.v 10223832)) (.b (.v 28049864) (.v 131600))))))) (.b (.b (.b (.b (.b (.b (.b (.v 23462513) (.v 29491969)) (.v 12846809)) (.b (.v 10748841) (.v 13239281))) (.b (.b (.v 0) (.v 25821761)) (.b (.v 28836657) (.v 27919753)))) (.b (.b (.b (.v 24248656) (.v 20710817)) (.b (.v 6029408) (.v 17432744))) (.b (.b (.v 15074529) (.v 24510752)) (.b (.v 529) (.v 26869808))))) (.b (.b (.b (.b (.v 2884593) (.v 529)) (.b (.v 28443393) (.v 7471440))) (.b (.b (.v 21889913) (.v 11404753)) (.b (.v 21103769) (.v 7995608)))) (.b (.b (.b (.v 19137713) (.v 21364976)) (.b (.v 7733728) (.v 0))) (.b (.b (.v 12582960) (.v 12320888)) (.b (.v 21627745) (.v 13895625)))))) (.b (.b (.b (.b (.b (.b (.v 27657009) (.v 17957320)) (.v 24904569)) (.b (.v 1633) (.v 24117897))) (.b (.b (.v 14680761) (.v 23069969)) (.b (.v 2229233) (.v 529)))) (.b (.b (.b (.v 918032) (.v 5636144)) (.b (.v 21497129) (.v 23724392))) (.b (.b (.v 15466904) (.v 12977113)) (.b (.v 19398824) (.v 22806768))))) (.b (.b (.b (.b (.v 11666057) (.v 7340248)) (.b (.v 29884872) (.v 2754073))) (.b (.b (.v 529) (.v 4587616)) (.b (.v 16123225) (.v 23200152)))) (.b (.b (.b (.v 18088296) (.v 20186025)) (.b (.v 29098104) (.v 18743993))) (.b (.b (.v 19268329) (.v 13109073)) (.b (.v 0) (.v 5898817)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 11534913) (.v 14812385)) (.v 12845705)) (.b (.v 19662217) (.v 6685128))) (.b (.b (.v 14550001) (.v 529)) (.b (.v 25953025) (.v 27918672)))) (.b (.b (.b (.v 22151456) (.v 20709736)) (.b (.v 26476592) (.v 17302129))) (.b (.b (.v 15073448) (.v 18874608)) (.b (.v 3015136) (.v 0))))) (.b (.b (.b (.b (.v 12453329) (.v 655888)) (.b (.v 8913112) (.v 30015776))) (.b (.b (.v 7209296) (.v 11403672)) (.b (.v 21102688) (.v 11928753)))) (.b (.b (.b (.v 19136632) (.v 16646841)) (.b (.v 13633481) (.v 2622449))) (.b (.b (.v 0) (.v 17564225)) (.b (.v 16253745) (.v 13894521)))))) (.b (.b (.b (.b (.b (.b (.v 19006737) (.v 22413720)) (.v 9568592)) (.b (.v 529) (.v 5768297))) (.b (.b (.v 19923593) (.v 23068888)) (.b (.v 19792328) (.v 1704464)))) (.b (.b (.b (.v 25297881) (.v 0)) (.b (.v 21496048) (.v 17826609))) (.b (.b (.v 22675816) (.v 13763497)) (.b (.v 18219128) (.v 20316857))))) (.b (.b (.b (.b (.v 3145824) (.v 26214568)) (.b (.v 27263384) (.v 2752992))) (.b (.b (.v 2098713) (.v 1081)) (.b (.v 16122144) (.v 23331176)))) (.b (.b (.b (.v 12715857) (.v 22020985)) (.b (.v 5505601) (.v 13501065))) (.b (.b (.v 15729337) (.v 13107969)) (.b (.v 28050945) (.v 529))))))) (.b (.b (.b (.b (.b (.b (.b (.v 14024872) (.v 26739505)) (.v 17039600)) (.b (.v 27001312) (.v 0))) (.b (.b (.v 23986224) (.v 11010673)) (.b (.v 29229416) (.v 11797417)))) (.b (.b (.b (.v 24249737) (.v 9830856)) (.b (.v 12059273) (.v 17433825))) (.b (.b (.v 15205121) (.v 24379728)) (.b (.v 529) (.v 3276896))))) (.b (.b (.b (.b (.v 0) (.v 29360705)) (.b (.v 25166641) (.v 22938489))) (.b (.b (.v 21891017) (.v 29754353)) (.b (.v 20972217) (.v 14156545)))) (.b (.b (.b (.v 8519896) (.v 16908576)) (.b (.v 262672) (.v 25559088))) (.b (.b (.v 10485856) (.v 12321969)) (.b (.v 16384408) (.v 7602656)))))) (.b (.b (.b (.b (.b (.b (.v 28311912) (.v 1836017)) (.v 25035689)) (.b (.v 10616952) (.v 29622969))) (.b (.b (.v 23593200) (.v 18481969)) (.b (.v 0) (.v 1633)))) (.b (.b (.b (.v 529) (.v 5637225)) (.b (.v 9175376) (.v 28705176))) (.b (.b (.v 6291912) (.v 1573392)) (.b (.v 22282456) (.v 22807849))))) (.b (.b (.b (.b (.v 21758649) (.v 21234433)) (.b (.v 29885953) (.v 529))) (.b (.b (.v 5374529) (.v 11141769)) (.b (.v 20054905) (.v 13369800)))) (.b (.b (.b (.v 20447640) (.v 2359776)) (.b (.v 15859880) (.v 18612969))) (.b (.b (.v 15597856) (.v 23855464)) (.b (.v 1081) (.v 27525240))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def metadata : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.v 94713) (.v 1265975)) (.b (.v 149559) (.v 206890))) (.b (.b (.v 1077441) (.v 1044691)) (.b (.v 143416) (.v 983556)))) (.b (.b (.b (.v 1036492) (.v 2113545)) (.b (.v 479375) (.v 1171609))) (.b (.b (.v 698548) (.v 446941)) (.v 229889)))) (.b (.b (.b (.b (.v 848032) (.v 2048525)) (.b (.v 1085707) (.v 1528017))) (.b (.b (.v 282718) (.v 1923107)) (.v 1765738))) (.b (.b (.b (.v 115175) (.v 815326)) (.b (.v 8220) (.v 1339540))) (.b (.b (.v 1946005) (.v 552997)) (.v 774335))))) (.b (.b (.b (.b (.b (.v 1319187) (.v 2019749)) (.b (.v 614552) (.v 1892676))) (.b (.b (.v 1569081) (.v 1294580)) (.b (.v 1483140) (.v 1986963)))) (.b (.b (.b (.v 1884571) (.v 1057049)) (.b (.v 1327454) (.v 20931))) (.b (.b (.v 1980918) (.v 1757613)) (.v 721000)))) (.b (.b (.b (.b (.v 2073035) (.v 1663310)) (.b (.v 1442146) (.v 291301))) (.b (.b (.v 1978876) (.v 729195)) (.v 1839576))) (.b (.b (.b (.v 585801) (.v 520225)) (.b (.v 1671578) (.v 2122080))) (.b (.b (.v 41429) (.v 352337)) (.v 917751)))))) (.b (.b (.b (.b (.b (.b (.v 1790342) (.v 991497)) (.b (.v 258113) (.v 197047))) (.b (.b (.v 1421661) (.v 1138997)) (.b (.v 1388908) (.v 2027862)))) (.b (.b (.b (.v 1413416) (.v 802940)) (.b (.v 1212640) (.v 512012))) (.b (.b (.v 1583491) (.v 311300)) (.v 700515)))) (.b (.b (.b (.b (.v 1601880) (.v 856299)) (.b (.v 1091879) (.v 1286169))) (.b (.b (.v 1130797) (.v 2134539)) (.v 28679))) (.b (.b (.b (.v 250376) (.v 1905130)) (.b (.v 1819089) (.v 782767))) (.b (.b (.v 981173) (.v 1159525)) (.v 1192155))))) (.b (.b (.b (.b (.b (.v 376877) (.v 1642920)) (.b (.v 641194) (.v 1474897))) (.b (.b (.v 1845712) (.v 708692)) (.v 1704378))) (.b (.b (.b (.v 930019) (.v 823499)) (.b (.v 1683795) (.v 680168))) (.b (.b (.v 626771) (.v 270407)) (.v 426111)))) (.b (.b (.b (.b (.v 458864) (.v 2101692)) (.b (.v 1556862) (.v 1274057))) (.b (.b (.v 1515892) (.v 1902998)) (.v 163906))) (.b (.b (.b (.v 950506) (.v 397800)) (.b (.v 364561) (.v 1347783))) (.b (.b (.v 122912) (.v 1374478)) (.v 1548594))))))) (.b (.b (.b (.b (.b (.b (.b (.v 942263) (.v 1368327)) (.b (.v 237628) (.v 1866113))) (.b (.b (.v 1097926) (.v 1536286)) (.b (.v 971010) (.v 1024398)))) (.b (.b (.b (.v 1306943) (.v 491571)) (.b (.v 835716) (.v 1495551))) (.b (.b (.v 1589566) (.v 1872347)) (.v 303201)))) (.b (.b (.b (.b (.v 1224956) (.v 540733)) (.b (.v 1106192) (.v 1831075))) (.b (.b (.v 659642) (.v 1630447)) (.v 1954290))) (.b (.b (.b (.v 170034) (.v 1200444)) (.b (.v 2154950) (.v 1180049))) (.b (.b (.v 96759) (.v 1851751)) (.v 794841))))) (.b (.b (.b (.b (.b (.v 482) (.v 1716594)) (.b (.v 620719) (.v 1038530))) (.b (.b (.v 1798585) (.v 405534)) (.v 1860063))) (.b (.b (.b (.v 81940) (.v 438401)) (.b (.v 1610144) (.v 688377))) (.b (.b (.v 135660) (.v 2142591)) (.v 344173)))) (.b (.b (.b (.b (.v 188942) (.v 1724862)) (.b (.v 1431929) (.v 532615))) (.b (.b (.v 667813) (.v 1913325)) (.v 69672))) (.b (.b (.b (.v 606286) (.v 1380643)) (.b (.v 1810805) (.v 1933501))) (.b (.b (.v 61914) (.v 1003788)) (.v 1151280)))))) (.b (.b (.b (.b (.b (.b (.v 471108) (.v 1622434)) (.b (.v 594067) (.v 1737153))) (.b (.b (.v 1433880) (.v 909483)) (.b (.v 1462650) (.v 417949)))) (.b (.b (.b (.v 1778098) (.v 876781)) (.b (.v 1233222) (.v 217545))) (.b (.b (.v 2060721) (.v 2007119)) (.v 323686)))) (.b (.b (.b (.b (.v 1696111) (.v 1011985)) (.b (.v 1112354) (.v 1966598))) (.b (.b (.v 1507721) (.v 176649)) (.v 49622))) (.b (.b (.b (.v 573582) (.v 489535)) (.b (.v 962726) (.v 1509572))) (.b (.b (.v 647256) (.v 1360017)) (.v 897266))))) (.b (.b (.b (.b (.b (.v 753801) (.v 2040234)) (.b (.v 1065222) (.v 1452315))) (.b (.b (.v 1925520) (.v 1577274)) (.v 635056))) (.b (.b (.b (.v 102427) (.v 567370)) (.b (.v 2080770) (.v 1118223))) (.b (.b (.v 1454365) (.v 1999244)) (.v 499834)))) (.b (.b (.b (.b (.v 565337) (.v 1745251)) (.b (.v 385143) (.v 888987))) (.b (.b (.v 741487) (.v 1651019)) (.v 208972))) (.b (.b (.b (.v 960769) (.v 868566)) (.b (.v 761973) (.v 1401110))) (.b (.b (.v 156145) (.v 331926)) (.v 1253705))))))))
def initial (i : Nat) := (U1CertificateTable.get certificate i).1
def upper (i : Nat) := (U1CertificateTable.get certificate i).2.1
def refs (i : Nat) := (U1CertificateTable.get certificate i).2.2
def treeN (k u : Nat) := (U1CertificateTable.get geometry (k*23+u))%131072
def coordN (k u : Nat) := (U1CertificateTable.get geometry (k*23+u))/131072
def columnsN (i : Nat) : Nat × Nat :=
  let co := (U1CertificateTable.get metadata i)%2048
  (co/23,co%23)
def origin (i : Nat) := (U1CertificateTable.get metadata i)/2048
def I (i : Nat) := integers 229 (initial i)
def A (i : Nat) := naturalTwo 229 (initial i)
def U (i : Nat) := unpack 229 (upper i)
def R (i : Nat) := unpack 229 (refs i)
def nodeCheck (i : Nat) := U1NaturalGeometry.treeCheck (r:=23) PN QN treeN (i/23) (i%23) &&
  U1NaturalGeometry.coordinateCheck (r:=23) 229 treeN coordN columnsN (i/23) (i%23)
def sourceCheck (i : Nat) := U1NaturalGeometry.sourceCheck (r:=23) PN QN coordN origin I i
def modCheck (i : Nat) := U1NaturalCertificateTwo.checkRow 229 i A U R &&
  (I i).all (fun e => decide (e.1 < 229))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node0 : U1CertificateChunks.check nodeCheck 529 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node1 : U1CertificateChunks.check nodeCheck 529 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node2 : U1CertificateChunks.check nodeCheck 529 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node3 : U1CertificateChunks.check nodeCheck 529 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node4 : U1CertificateChunks.check nodeCheck 529 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node5 : U1CertificateChunks.check nodeCheck 529 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node6 : U1CertificateChunks.check nodeCheck 529 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node7 : U1CertificateChunks.check nodeCheck 529 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node8 : U1CertificateChunks.check nodeCheck 529 64 8=true := by
  decide +kernel
lemma nodeChecked : ∀ j : Fin 9, U1CertificateChunks.check nodeCheck 529 64 j.val=true := by
  intro j
  fin_cases j
  · exact Node0
  · exact Node1
  · exact Node2
  · exact Node3
  · exact Node4
  · exact Node5
  · exact Node6
  · exact Node7
  · exact Node8
lemma nodeValid : ∀ i < 529, nodeCheck i=true :=
  U1CertificateChunks.sound nodeCheck 529 64 (by decide) nodeChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source0 : U1CertificateChunks.check sourceCheck 229 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source1 : U1CertificateChunks.check sourceCheck 229 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source2 : U1CertificateChunks.check sourceCheck 229 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source3 : U1CertificateChunks.check sourceCheck 229 64 3=true := by
  decide +kernel
lemma sourceChecked : ∀ j : Fin 4, U1CertificateChunks.check sourceCheck 229 64 j.val=true := by
  intro j
  fin_cases j
  · exact Source0
  · exact Source1
  · exact Source2
  · exact Source3
lemma sourceValid : ∀ i < 229, sourceCheck i=true :=
  U1CertificateChunks.sound sourceCheck 229 64 (by decide) sourceChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod0 : U1CertificateChunks.check modCheck 229 16 0=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod1 : U1CertificateChunks.check modCheck 229 16 1=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod2 : U1CertificateChunks.check modCheck 229 16 2=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod3 : U1CertificateChunks.check modCheck 229 16 3=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod4 : U1CertificateChunks.check modCheck 229 16 4=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod5 : U1CertificateChunks.check modCheck 229 16 5=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod6 : U1CertificateChunks.check modCheck 229 16 6=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod7 : U1CertificateChunks.check modCheck 229 16 7=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod8 : U1CertificateChunks.check modCheck 229 16 8=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod9 : U1CertificateChunks.check modCheck 229 16 9=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod10 : U1CertificateChunks.check modCheck 229 16 10=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod11 : U1CertificateChunks.check modCheck 229 16 11=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod12 : U1CertificateChunks.check modCheck 229 16 12=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod13 : U1CertificateChunks.check modCheck 229 16 13=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod14 : U1CertificateChunks.check modCheck 229 16 14=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
lemma modChecked : ∀ j : Fin 15, U1CertificateChunks.check modCheck 229 16 j.val=true := by
  intro j
  fin_cases j
  · exact Mod0
  · exact Mod1
  · exact Mod2
  · exact Mod3
  · exact Mod4
  · exact Mod5
  · exact Mod6
  · exact Mod7
  · exact Mod8
  · exact Mod9
  · exact Mod10
  · exact Mod11
  · exact Mod12
  · exact Mod13
  · exact Mod14
lemma modValid : ∀ i < 229, modCheck i=true :=
  U1CertificateChunks.sound modCheck 229 16 (by decide) modChecked
lemma kernel : ∀ (F : ZMod 23 → ZMod 23 → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  refine U1NaturalGeometry.kernel_two (r:=23) (by decide) 229 PN QN P Q
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    treeN coordN columnsN origin I A U R
    (fun i _ => U1PackedRows.naturalTwo_cast 229 (initial i)) ?_ sourceValid modValid
  intro k hk u hu
  have h := nodeValid (k*23+u) (by omega)
  have hd : (k*23+u)/23=k := by omega
  have hr : (k*23+u)%23=u := by omega
  simpa only [nodeCheck,hd,hr] using h
end Seed14_18_23
namespace Seed24_37_43
open U1PackedRows
def PN : Finset Nat := {0,2,4,6,9,11,13,15,18,20,22,24,27,29,31,33,36,38,40}
def QN : Finset Nat := {0,7,14,21,28,35}
def P : Finset (ZMod 43) := PN.image (fun u : Nat => (u : ZMod 43))
def Q : Finset (ZMod 43) := QN.image (fun u : Nat => (u : ZMod 43))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def certificate : U1CertificateTable.Table (Nat × Nat × Nat) := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v (3691249794,3691118721,0)) (.v (233763358518140010627,233758854901332639873,0))) (.b (.v (218484793446848823427,218482541612675268737,0)) (.v (237221494108340005378,363641865514886397884346636026668122918039917740954112757740335425355905,3634658333427260545351349873153)))) (.b (.b (.v (1306275447324803,1306241087455361,0)) (.v (3931841881094252692213978281859,228858861542885769345,176400504268974634881))) (.v (240390057940851540098,240387806106677854337,0)))) (.b (.b (.b (.v (2956330320954608860748941893762,2956252949111855462288881492097,0)) (.v (4001160063034915664576611906307,240964667084636364929,963194919219969))) (.b (.v (220790594674369142914,220788342840195457153,0)) (.v (3496082982604771812410051007362,9411073046572073474231064753440549476384350337,794729257586544190792500179909871281472995242008955646055577572527645971843426686132038556693813231239284875576947466207711748690240635113485878711670829221612818608749726047268945140895038672069642834323113862104343024235451320313401956443726744322896591721345)))) (.b (.b (.v (1876808600781590617913781794563,3481150406209320213109222301825,3221370625)) (.v (4030871568746497516033379014402,47380570635017173402133005044469174910658662609029235401906371997766584066177,11748147044019713247740830756791248277059871180625799141584147539464058552093431577194858742421249))) (.v (3530708280718742947388553748611,3530669594502214965279450128513,0))))) (.b (.b (.b (.b (.v (13858377859,13858115713,0)) (.v (3456425909224668600389542903555,71460498430060330443893880194431960944769,152188640297564143361))) (.b (.v (226267072973402050691,226264821139228496001,0)) (.v (3827854502195766240823180970371,363210535987595322611398671190884599950031126145040509625873270426538113,516458934716780393025469370438566076262258507047580999366652444656355689863256853358933377583704645780574217432393786247553)))) (.b (.b (.v (3005853816079746712610013462147,1334831141245057,2684501633)) (.v (16737048820986490399361922,4090223139106737415106160971905,3045387918726786068682956213121))) (.v (31206403361643910203311362,540008034113162056416609479554158721,40066577569589363969)))) (.b (.b (.b (.v (180438056136750805122,180435804302577119361,0)) (.v (4060589307414599568690847862403,69759072965745709265937044329568464482433,1233676457397889))) (.v (239525696662864703619,239523444828691148929,0))) (.b (.b (.v (1761479804350595,1761445444481153,0)) (.v (3545564618949528136625823310210,69929209605857294879095991826376456106113,56317778630251712321077489142566475686273))) (.v (3862518221138720219394440753283,3862440849591112474331099361409,0)))))) (.b (.b (.b (.b (.b (.v (494817276856450,494800096856193,0)) (.v (219350814958821983234,3971380064194804643414518466689,743290748158977))) (.b (.v (232033921284255811715,232029417667448440961,0)) (.v (2921636643422167157214405729794,4156981697187708753464615767509134451407491478275444913246561387617692975244337472870501558672641958497391936314509441,149383172679709985262801984006620624146107850989139791569685117270835324517896409589512607291252641071915555039720594051964657061256707805683201)))) (.b (.b (.v (190527966458375718914,1614107363133569,18433)) (.v (3996211438546412620076684835970,4164500372606414107332403480705,22176696769476861928569985))) (.v (242984509558267234434,242982257724093548673,0)))) (.b (.b (.b (.v (3476277000104502299723037026434,3476199628261748901280156362881,0)) (.v (30299819390167561703539203,3971379081893288458163610396801,3993125377))) (.v (236355153729086072963,236352901894912518273,0))) (.b (.b (.v (242410282995824355458,242405779379016853633,0)) (.v (4035791783528103537809086120962,1229143382685158916894112085921615159534543205263489,1409595717354497))) (.v (3867460196481027582331911016834,3867391098533332885141306140801,4481))))) (.b (.b (.b (.b (.v (2981059465003257993301816907906,2981020779081877916354886113409,0)) (.v (3827855824450887322616224719106,236929393439363242113,21156642838911334412886273))) (.b (.v (237796002145960892546,237793750311787206785,0)) (.v (3154410587307733652345517937026,161872568686810373599364484191386819811220787526222715009,785480784849610191695096663765754623413001585757159052602293968833485034824079348104700224763309630980926995441252407433612210558270790328632412138454731626713547052849205633)))) (.b (.b (.v (1649025857940977210151888368003,3505910907029091460717941512321,2952933761)) (.v (3565407096204364126049070881026,544863905013749786199547793528558400930991309584689532380022113128442356954896217088712389713484404206032450542557848623233,36185734889693424184604559047549717581088199218313522486946019176845529979137))) (.v (19721612973618255087667714,3971379081934793460802958579841,263900507539969)))) (.b (.b (.b (.v (220504323624683190402,220499819990695950465,0)) (.v (4149682153813345515009751818627,241541039874835167361,23574514366069531086070145))) (.v (239813579596311738498,239811327762138052737,0))) (.b (.b (.v (228572572933444368515,228570321099270813825,0)) (.v (239525751641080243842,6195444993011332408324703108502141705579920030120357303032693151308891736110233729,62528024639291043234175348805279869478529))) (.v (2807784580671481196079340636163,4025849954821489501271318788225,1079745819363329))))))) (.b (.b (.b (.b (.b (.b (.v (486020714071170,486003534070913,0)) (.v (19646054823911549212950786,1779035751515265,2574970363815913328811503124737))) (.b (.v (209263462081328612483,209258958464521241729,0)) (.v (217620091321096516994,14051027037167118111219865507312064415304411820035823706225272162581230071999077190355968285967489,2517666866873656459642058411453395815046457449426587378766301017473)))) (.b (.b (.v (1578961528439939,1578927168570497,0)) (.v (3213792608294678077822080404739,547147407629664097642425028224173185,944148545174495895481709943532894043713715719785729))) (.v (185916568516155589506,238946759778213479553,50049)))) (.b (.b (.b (.v (3669353333829046671319719355522,3669314647612520940993249420417,0)) (.v (3808041719150823892646774471811,232605918005861491841,164870959367555546241))) (.b (.v (204075058023383868290,240964667080207148161,41857)) (.v (3189028820659988382958594957826,107649,70318941557152037133405086615466428535872905334786902333909504485752524704107804938617499606316376962199216784080017439125576743000313844136476550172225831738395558733563243404929988516381576742937000235204116339627064287122635535044416168558439947338005813291142112768086113392097606819227778735546881)))) (.b (.b (.v (1990699877754567664401824233859,3590091774201175972589590439041,3355588993)) (.v (3525793430237919286954165561603,21016092151733656117980159786530255604909563736817268393469057,17877518104885955089517920486686281515587226802310461291391233))) (.v (3609976035198499436044338096387,4110028441878496865107929392257,4462897409))))) (.b (.b (.b (.b (.v (3486178857853519665963515253890,3486101486305911920882993992833,0)) (.v (3842672532885659709091447474562,66781582783935627371714069682346684257409,842247985858945))) (.b (.v (243563208916680873090,243558705282693633153,0)) (.v (3847661731640882703400069111554,161489444801571600469437130482117692927009411821151163521,776470837358143788065628978105234653974316469568709483126234360903467944020602774320564579606703929426405389311023193081913947133375833052893749007433548035075503859456097595075293001915571704933558662870699607555546657693814527538242891856222834954519883947777)))) (.b (.b (.v (3500995377456465565474735150210,3500956691239937583365631399041,0)) (.v (3114796770525027607331171873026,4149644072095758699101224653953,373853291738727739512202126193471745))) (.v (3867468470052981839509965902210,29505853938971017729987713,582760892862849)))) (.b (.b (.b (.v (184187283035394421890,184182779401407181953,0)) (.v (3649591098754841841549149758850,519887755039102154645502798181119105,177553357602837128577))) (.v (205516522169135576195,205512018552328205441,0))) (.b (.b (.v (234627928697027720323,234623425080220349569,0)) (.v (3822861298785566176252275352706,70099365717344545250671327568313127761025,138884949961564183956333407575494751990587866827827864705))) (.v (4070491996557796118142751370499,3827778377381735240769586001025,5100432641)))))) (.b (.b (.b (.b (.b (.v (1851622812814466,1851605632814209,0)) (.v (3203886481233806211734076428035,238946759779757001857,1055554952924929))) (.b (.v (200037629355503160451,200035377521329605761,0)) (.v (3441570062082813069945788077314,31527369160339799295093421758117899029551080200296959272558534341862158759678697517455236238593029295857549413505,66931765141756955455796090554813872267784944297124635463658375418639238620308431654272571033947128612058524690304526965010502913)))) (.b (.b (.v (1853841868082307,1853807508212865,0)) (.v (4159585674126765939757842475651,4159548876890554508123643792513,5754759809))) (.v (200614373783249407107,200612121949075852417,0)))) (.b (.b (.b (.v (3649581729517769732132727827586,3649504357970161987069386304641,0)) (.v (4055599768552145720789464006019,31810396164505934428843137,387482551050689408972005088249920897))) (.v (207531823642513288067,241541039873509731457,43905))) (.b (.b (.v (237798627762262928514,237794124145455426689,0)) (.v (2748362741273728990409371433218,70609787320594824219127679816850670316673,92686821229947042089162988747767949642248671550939278560955306201240092320023218869514680577))) (.v (3877371348141276337325799140099,3956523196988353502354119781505,4781665025))))) (.b (.b (.b (.b (.v (3164274779716765503491638959234,3164236093795385426544708164737,0)) (.v (3060322611148249206528590238338,519238559474175785232738946625248385,2688863227519881725598792569473))) (.b (.v (234339812690587065474,234335309056599825537,0)) (.v (3803089278950715002611604662658,4174404308494712306760832752769,46091523358920947217404114612252162453811254940361732169653539817500385090295355607201187266569271527176428418217734696248933406736081544512270984077330839534019220956695260499726393416115866812528077573295795943791525259688642594849524583637398464897)))) (.b (.b (.v (2243238134648980635909859193859,3629703815390799216806002318465,3087152129)) (.v (237796096706511029762,9388772046155277190276176381362063486721678465,451089296772556649529202365652190721))) (.v (3946695386226240040064250051458,3996135615954901852600154643585,31617)))) (.b (.b (.b (.v (10318265474,10318134401,0)) (.v (31924325854211681496092675,1396407584111745,3129574943915781650272940609537))) (.v (239239645502418238595,239235141885610867841,0))) (.b (.b (.v (239525751638899195010,239523499804725509249,0)) (.v (4025870468947227313639006814339,358896911610283010448541424156134546642314976287443387429534002466487425,18530340325035772059905561303526997634477962758995970290237569))) (.v (242122004242067029122,242117500625259527297,0)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (3758359170,3758228097,0)) (.v (19494945149343799273980418,1506356800717441,2555164116550969208810779050497))) (.b (.v (227996175939024618115,227993924122030801537,0)) (.v (21421395126196400027992962,21103375553239813750223250386949332189141995298161101268411720876409600418991540686052104616938397466173371592252141008944864185010146112836328456833,12716025081766909394418414591997642968938222393885460325136941221531251118280596366042551455712129)))) (.b (.b (.v (2971194555054213698043802565763,1304043708367489,2214739073)) (.v (4050681744692060868594442325635,70950069687263220421139663526229400830593,393324553511340307266617341206744705))) (.v (193122044245881176451,228858815362088747649,49537)))) (.b (.b (.b (.v (3743672501645927889823844278914,3743595130098320144743323017857,0)) (.v (3471283191977752502767746055043,3976327555295175468358436070017,21912202741002512262921089))) (.b (.v (231454775539757523587,231452523705583968897,0)) (.v (3911993472745704215406453348098,31923735266179711326462593,31004828955563600697440504267092852334381640213034647661778802572788699739975403396257334281900721112821467898272290132331894416444456725891570191776392021079971363211696108533638754053316999224980208170522415943769452951071579956720643695436015854976818914327823846063324533911351088897)))) (.b (.b (.v (2362081662913572111645160126467,3842630219951337202081287266945,3288479745)) (.v (2560193248245340186937976576258,1215989812197147644682758397309750253075813600813697,39634645379126016296000654459475129538539550157474483823589925925802486159617))) (.v (3629775784492639504563301650690,3629706006528206499409909965441,4353))))) (.b (.b (.b (.b (.v (12415537795,12415275649,0)) (.v (3575268228557675873762686697474,71035131192543277658842106628157668004481,152765147228399632385))) (.b (.v (209551672670180119171,209547169053372748417,0)) (.v (3847657916291580314217058016898,819820100979112439937273209466195054592195116818301800188508020508029977135448716448385,8847259490502573532740679408732863236761910332563367881806024118784386867690922557348654448651879490596804848641689804750186468701189610054591805004773348851939006394954129592405929964543692700957269108851418130012053121)))) (.b (.b (.v (1669120559174275,1669086199304833,0)) (.v (3912032158140485565487683758083,68738217427436124589951441940155715506817,181012130911794391041))) (.v (15905863609129434947651970,520536633688960576450087053217157761,6271645397697027773696385)))) (.b (.b (.b (.v (184473268209204998786,184471016375031313025,0)) (.v (4110067128041123110456587105155,70609766551080570735991337343544522388097,22592250320345554600768385))) (.v (227422085751809290882,227417582117822050945,0))) (.b (.b (.v (202919798956905362051,202917547139911545473,0)) (.v (3570322059742111477816290073346,71800774306654761806913178077569921282689,57168518297404405504512739453565726251777))) (.v (3689202875473781272972917786243,3956524632587764543214953099905,6677513857)))))) (.b (.b (.b (.b (.b (.v (1759265731906178,1759248551905921,0)) (.v (205228291794510744194,205223788177703242369,0))) (.b (.v (217620091319133571714,217617839484959885953,0)) (.v (3382188456973099927594374405378,4161907098270130112386739680385943150562708623026096137954803298976243291682752213511513663048664664427807708874508929,149151997802537825121191964367435616226642907434761952538086345843968984433657138977608744554333514963720939614903630614336903987713848077719470618714545190761126747636705065275368276211442653908218981376122583139679926705125989633)))) (.b (.b (.v (3075134369914891082096412341891,1521749829241473,2483172993)) (.v (3510938792345563444745871832066,236352941483287071361,126433336001328472413773190980581411192808222715422061569))) (.v (221367004831907498627,221364753014913682049,0)))) (.b (.b (.b (.v (4154660963311579424506207677058,4154583591763971679442866154113,0)) (.v (22516935724677821452663939,1605314592057985,2951305042430551676212712979585))) (.v (201192756461091334530,225400053045194304129,43393))) (.b (.b (.v (241254628120745896578,241252376286572210817,0)) (.v (3822861298840330334750669956098,105163775375239273534960385872150456403386268606168070005729651373168102779770088423761865345,1044992916378302137818162303267862684588036405224449))) (.v (4105112761122120766637513927299,4144693256353690773939971877505,4714556033))))) (.b (.b (.b (.b (.v (4001121641875624601040923794050,4001082955954244524093992999553,0)) (.v (4154633007234905128460886656131,3788161613795364840654772574849,159971234290197513345))) (.b (.v (220790346181301803651,220788094347128248961,0)) (.v (3401991266305091971263100098178,9399922844113991623129490844753801054722955905,525894187781124844081092313090890588660104436219627569375020501543944893054185387572095844070645090574829767304249533868830052881044988015015495165467219499022488212312437049392262035747710440900433087750608513)))) (.b (.b (.v (1708447433174434288381450400515,3456392852135858345457783822977,3020043009)) (.v (3085086096526983881383330849026,31621497181924624760527489,39125781777697187311564251614888145563319327028294897302058677085290193101057))) (.v (3872419134988303263971330651778,3708933677970256167294705261185,30337)))) (.b (.b (.b (.v (196293031401600858754,196288527767613618817,0)) (.v (3144499095885838508850095067906,363641888551749331210070657152351499595944434851995254814613650595330689,830150558867151217461387642217898488854801255895809))) (.v (179573395778984917635,179571143961991101057,0))) (.b (.b (.v (235490458203003976322,235488206368830290561,0)) (.v (3040519386182001100550819945474,20840332345325808473774193687147637745228566972579715001580161,12599212399506633269225594146541424407303714479693005244899600016024271847744964556808270102273025))) (.v (4085342894712900398926314917250,4080317767602599078561428208257,7214386561))))))) (.b (.b (.b (.b (.b (.b (.v (490418995463810,490401815463553,0)) (.v (3213829858326104227276009122050,9422221632673984468659600990108823913551300225,5564164214403464767817128294309069656913225985))) (.b (.v (210128260964943169155,210123757348135798401,0)) (.v (2268035507995633220654593225858,4161907023115047344036585284109510254724065282520938625129623052932281097952477976887826747889605105215471099178092161,19280259918989222304695521353771477881804207367567300937235442749148248181003307553319811148858929719073572290960992463394007491962464325689912996993)))) (.b (.b (.v (2951339950753316875465096709635,774076889187969,17921)) (.v (16359282272541241587927682,31205924031480516929865345,16358691974479048708590209))) (.v (194851674992553674114,225688213052501182081,50561)))) (.b (.b (.b (.v (4105107811806210079964615026306,4105069125884830003017684231809,0)) (.v (3956602041898451163902996930946,3956524670383125629974960350849,1293049229631873))) (.b (.v (166316652248181286275,217041334753936189057,42369)) (.v (3387136099184586384223628436482,108161,9260733718890624386228163074458960542079672998983998332202122396250919936357762082911449827693425336609608641333419840006380591660910912577976060220824278886874111808845964001625540651943653479066727740288023758082258187131808151260872763892986372901946825140626702078513634941537600712878174628783650382849)))) (.b (.b (.v (235492727577656059522,235488223960848557697,0)) (.v (3070230740231661488273554157570,799421929394945719243261579306470934263935067568846701076229248518178990632761779512961,136969260382856857893612237957380814592632515952843567105))) (.v (3817910218658424326774969369091,4179353613001106428991975384705,6107070977))))) (.b (.b (.b (.b (.v (3921931258219724237178526897794,3921853886672116492115185374849,0)) (.v (3981360200432803302093246221443,210700154329284941441,1222682716851329))) (.b (.v (220214118525446821506,220211866691273135745,0)) (.v (3832760663453087463451268490114,161681006744202137492070339825341396114134023820544284289,780314715300841278246922206582948928147716802969591619374660944412235339563809906564206511943778170609867206155388071409840648015684214230488691236296090536187930227205250415170035735271047033435237436125360859779751845410135554810251706195381548019257264186241)))) (.b (.b (.v (3491093519414895810032911537794,3491054833198367827906628048513,0)) (.v (242986761342209642114,242982257727600023169,10167144065))) (.v (3991226395437665470361914208514,4060512464824786408022307165825,3942805761)))) (.b (.b (.b (.v (199463541349963544194,199459037715976304257,0)) (.v (31433143535056694167226627,31432576869732525097039489,1321634636122369))) (.v (234916251437743126146,234911747820935624321,0))) (.b (.b (.v (225402304882035422851,225400053047861868161,0)) (.v (4016017194992496271920699045891,2780949504300068305499288376126272758935811015377018084232670705281,59890809035852625415649816951652402493441))) (.v (142102147264185500419,30714797628948132695045761,8500590848187546919371521)))))) (.b (.b (.b (.b (.b (.v (1858222634045058,1858205454044801,0)) (.v (2446303671339287319214798823298,1232066397111979818700734723077550534177515527933569,334910664203705960523178708402593665))) (.b (.v (225690124038288215683,225687872204114660993,0)) (.v (4100202180026648262954908425858,14101089742584393914557167070208663529158766058702965690332757109992312169218298182158301777858177,1155693668093197171547552351549092967869657331842802196841177855758267386029787811017448423419343286193741682165647637509915560663295630977)))) (.b (.b (.v (1392043427647107,1392009067777665,0)) (.v (3525754744913757037632627819266,106946194482057606503311206681533350695104952292779803254399802713435759526609322957917605505,37259988689139624271529560237051860041056929837938114988801647063786336699137))) (.v (192257759937131105794,236929314271858445953,52737)))) (.b (.b (.b (.v (13992472194,13992341121,0)) (.v (3134603131084111256808514141699,240388186541291417217,392025875175431672728332432761306625))) (.v (168046058694615805315,235488223963281272449,44417))) (.b (.b (.v (1730695089385091,1730660729515649,0)) (.v (211280755856840765826,70694850123785686947520514887528759914113,1286453619503489))) (.v (3362379867098482098974973366786,3659415094086083724803653693057,4609))))) (.b (.b (.b (.b (.v (4179418517378988634578081947266,4179341145831380889514740424321,0)) (.v (4164573588411274005536271808387,9031956209700413605429249406366622450987507329,934608271226753))) (.b (.v (191102351337188662915,191100099520194846337,0)) (.v (3501034743103464319326450116227,71630647402208725576749882509528840511105,104474144113764112031493665240740638631547958056579455806793191622573402895901956978943750390100532328911785013442545971404563107097740411131525555101736505371832904505667642091137)))) (.b (.b (.v (1812435189833128292670299846019,3817873799253036729661372128897,3154261377)) (.v (3337622804424950463786628952578,20940765781543206339396481742418091451474690217923882478952065,290310260977621808504925515467040837625872555385405679702519127753241089))) (.v (3293022055326923046469560067971,3530669594502214965281043963521,26497)))) (.b (.b (.b (.v (12784516738,12784385665,0)) (.v (222808282073080973570,3956524254814298738266160184961,51457))) (.v (223675167811310108290,223670664194502606465,0))) (.b (.b (.v (199173043779811966595,199170791945638411905,0)) (.v (3481184029995943817898994599426,2754621255622931040496191869359405439206076314339249451052420005505,43196647884269520610377109001060024701073039283205129300969673799490045380097))) (.v (219925929932414582403,219923678098241027713,0))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v (3724804482,3724673409,0)) (.v (19419390744408787066946178,1858200488051073,2545261049587327288810387145345))) (.b (.v (227996140770255208835,227993888936081654145,0)) (.v (3595109988000986688445625933698,2766061715437738379820606262734354863067020979930457612252368445876764794717421140944533817619580703616555867168958141088423024555776144483292519908737409,1664318709773287886059335406999906352365072586748567053987282271053265463444839654592641217670367351937064989343773939476691418186843303803680482867790112915761849946115997279313637828337537)))) (.b (.b (.v (188222119050880631042,1816417469088129,16641)) (.v (4144760540915250032427846099074,71205287953122105955683163121919792988545,161988901897028919425))) (.v (228861067192168661379,228858815357995106689,0)))) (.b (.b (.b (.v (4110094215193429355253750702466,4110016843645821610190409179521,0)) (.v (4045734253639824837527671841923,238658799885999088001,166312375132547622017))) (.b (.v (203209883109711847554,220788342833803338113,41089)) (.v (3882314759454233121452106065666,242694077929352307073,69816668065485971086426366049469834359777570142779573979404304346075691911989991054130435857903870735703816353086564098260893324788684301787122658495637698524659535485770882877345511437342857716073821712903642865301557519248270305726400449609109889791752779584344110399697959420878928689376066673977089)))) (.b (.b (.v (1911471072997596952213835888515,3832727039644846674991877611905,3254925185)) (.v (3411899471236902190378385683330,243270428729066873217,7872299849635822745505886883352224155775939457))) (.v (3916987393931397889171441084547,4164499579233856634035326083457,4345456769))))) (.b (.b (.b (.b (.v (12314874243,12314612097,0)) (.v (3679260443126006198577381406850,68738194710973959848200254291943287361921,760883538196609))) (.b (.v (226267072972563190147,226264821138389635457,0)) (.v (3629733585692073000389121940354,107455454447490495638255520333744363896901910645364463146596034504004204924491368747703177601,514978295133093270147306294629333679514318511218463462203138259550348644090388457656082955488056394748438189098605314679800915184300977204637822539813291563079946527822324134256176464036854387614177431591721857)))) (.b (.b (.v (3129604940570996841864619244163,1497560623763841,2718055041)) (.v (3877369799230720238563665285378,4085271945617721033535328047489,21232209926152220257194241))) (.v (27730742206743390189913858,547147402676732770842695249774694785,44101833622273787649)))) (.b (.b (.b (.v (167467623236340429186,167465371402166743425,0)) (.v (3233631798484411941595050688770,70269498463233485904852767732707251925377,19683243167190574656798977))) (.v (168622457874368737411,239523444831392280961,45185))) (.b (.b (.v (234338550427112849538,234335221089126478209,3691135105)) (.v (3258399061802738209453196457474,21216959790407453194295293757862080546841209259438923275530625,131222426950182211726278635575216032567564441216859911681))) (.v (215315699643911130754,4129837333685388654973242503553,853241961270913)))))) (.b (.b (.b (.b (.b (.v (1191907078441346,1191889898441089,0)) (.v (3887277060008881137786246425475,3882247928008986743817256503681,4848774017))) (.b (.v (215025903584407751043,215023651750234196353,0)) (.v (4015977829295630571185572827522,820791442835919018249150655898614207675277684900760576890186638061582994434154115074433,3871314672183959864253370810253434883061271363756635803313960128716176550005703527387035531797741073463983274819998081)))) (.b (.b (.v (3198975824523690205482102046083,1321636448061825,2449620353)) (.v (240678525812605365378,4149645243241205270304136579457,44161))) (.v (177846148770401011586,226264748572098611585,51073)))) (.b (.b (.b (.v (3718874599970975917174507841922,3718835913754450186848037906817,0)) (.v (4124922332680002695146720609283,240099918780788058497,1306242664514561))) (.v (225404556664568719746,225400053047761217921,0))) (.b (.b (.v (217908328292153715074,217906076457980029313,0)) (.v (3852568610743445660055296693250,68653155273252659448611765220110382623105,56487915270308827439096977353865787757569))) (.v (3634696754879687983959487426178,225111789683207235969,122500970924579368577))))) (.b (.b (.b (.b (.v (3872379391230031835719933499778,3872340705308651758773002705281,0)) (.v (3451518388233053694382083173507,208970866631146412417,161988908494451010689))) (.b (.v (236933817886736423299,236929314269929052545,0)) (.v (3862514292060918912767645485955,1233528199811497682802069162459854621554016489019777,20379124935593663084488125077224886279856338651755413890227394062070671855883766973497246491792689494641069962787434282265527988513553775571677383553)))) (.b (.b (.v (2188768206231834260244204499459,4075363778469166025265930983809,2986488321)) (.v (2619609874685448164676273975938,31470383760309208609937793,115322662946869752861282236242384028606266778140054532737))) (.v (3872382111594148544689931187330,4149644449883636209772482713985,4026692737)))) (.b (.b (.b (.v (205804644790681614722,205800141173874112897,0)) (.v (3654533905269967386247474484867,1226220490911670961295310186429930128743503220652417,21307757701839158643955329))) (.v (173234245048134449282,239811327759940237697,47233))) (.b (.b (.v (232607708041376463235,232605456207202908545,0)) (.v (3307912432378490049625049019138,4001091078485412639029600680321,2481464661833106322606587353716843720154549410899470203921912443649))) (.v (3793192218834933647688006397315,3981282828916615069346438510977,5184318849))))))) (.b (.b (.b (.b (.b (.b (.v (488219854767490,488202674767233,0)) (.v (3431709383072936638847406973058,9388772046127368158903031033711072360844690817,5229650909638644749674300166580499032869838977))) (.b (.v (242698157148227274114,242693653514240034177,0)) (.v (3283156087221047455821186083714,545509482259174145153632200132252861026666074040396662799294735938048909465023710144387735279928135686642363621655277962625,8473428947521010499979872317757830978029650745649799721548440818702425365804913805124269232193504192834504361054877016417006516317057)))) (.b (.b (.v (1829649592370563,1829615232501121,0)) (.v (3228681738392174554524883898114,71715701118488893756659612578235432519041,18663224977191688443416321))) (.v (225690464888973346178,225688213054799660417,0)))) (.b (.b (.b (.v (3788198297356974533051513447810,3788159611435594456104582653313,0)) (.v (4164576950749468590748220043011,242405779382791775617,9831624449))) (.b (.v (217043586585828042115,217041334751654487425,0)) (.v (2451255922609570451043169755650,107905,238533471554403302534349645454841511692908992575323518568276115856960029632402562794893566586390614376076673514411012290631501759060375191352461922854622077227178838769702633068887648526272161045869560837255156180735498149300642483806499167817541245324428140426312946212948175643137)))) (.b (.b (.v (2461117546082364226830971845123,3070153293127631510013290374529,3389143553)) (.v (223098641105052549378,68482996565646690068332856474778470671745,9865183489))) (.v (3520844352687291595932618360450,3609898701470464208503675479425,34433))))) (.b (.b (.b (.b (.v (3496082302926416403637821773186,3496004931083660753395127555457,0)) (.v (3788200299971828433237676682243,71375429136285466064540507738081253856641,1123724657060865))) (.b (.v (187357742389562480003,187353238772755109249,0)) (.v (2906816346213398641465914432002,362347797948041163075601231523078420580460999075940965893366551587034497,230692380648178097561619965519184349473773559308265093808722311605459440203985507719749508498866590017093217049187239594866407803247109594339850292302330800925179882078154984766909136164454799873)))) (.b (.b (.v (2505684331973681415177074257923,3684173441543920544159000319361,2852270081)) (.v (3857558036220106793631328143490,3956524708157445892676725724545,442651299390489952821088747981539457))) (.v (3664396020147594308147839636098,29014733589362296534259073,646532802155137)))) (.b (.b (.b (.v (213872933699645224322,213870681865471538561,0)) (.v (3887277399685497157421803934722,3882247021304533969678689842561,177553254247133516801))) (.v (158244154442965628035,205512018552076547457,46209))) (.b (.b (.v (236357405514018485634,236352901897210983809,0)) (.v (3144507369230381893147108331651,6262141745270020267191061805241488536155997575739991808445928387172800076615742849,18354572089807451277508060685176002681852619996205831113822337))) (.v (18550482228946863493877634,234335223296471266689,141236015742228500353)))))) (.b (.b (.b (.b (.b (.v (1642716224294274,1642699044294017,0)) (.v (3451518425728368925490150805378,3877294278897469815118710902145,20325500861494152545865601))) (.b (.v (200037629355519937923,200035377521346383233,0)) (.v (3837717939373192272772795343490,31752831255112687148169547874341026488163972525616498937094650357779894549071149804776002784842009544015424490881,13179091287706366559252314108416621419118330166546370986371843585223091407575160924347940403287860620933484464716918471858837293604166313998129806515166256502452654897595584685231186561)))) (.b (.b (.v (2990955316503644000412747713795,846644757286273,19713)) (.v (3921936056227370079969161270658,154976286138420061890024591089621063273920060650401516929,2941405413394673879307214017921))) (.v (237796375982615350659,237794124148441795969,0)))) (.b (.b (.b (.v (10318261634,10318130561,0)) (.v (3986310147189686001481283963522,3857488371644930118347613482369,169482755336055196289))) (.v (235490475795257011587,235488223961083456897,0))) (.b (.b (.v (231745664518969519490,231741160902162017665,0)) (.v (2995952298078540439351290373506,1232066687023709104185405526015702447130721873259905,1520167138580068530594697244548208774734247244927215890952151721963519336204382315379235493444394820993))) (.v (3862479535799855487503074487171,3862440849591112474332709973377,27521))))) (.b (.b (.b (.b (.v (3530745946280661144006828629378,3530668574437907745563947965825,0)) (.v (4060588778528288529925768783619,9176912329564017539621397329063796378700029313,930209671063297))) (.b (.v (220792846454704348547,220788342837896977793,0)) (.v (3798134912024214262175519610242,4184307828808995337964943023489,352503931866764559310521187245668668601900346899091036408246632177344593811776500911474439874665838976004654927605963293125738037605383124073636397092428788429330968537591114982817480637388354752296500400846091610264514018934239644465874205808001)))) (.b (.b (.v (1797579796024619905725793449219,3520762447373002897196813802881,3120706817)) (.v (3446562132372069976685909654274,4045657259912955416894278688129,7760795698278528246324057042817795954655247105))) (.v (19646057992218092530699010,4090222307916913225515753725313,266099547572993)))) (.b (.b (.b (.v (13992476034,13992344961,0)) (.v (3416853535634780404882963043458,30903696035301790685805953,35789968480344507392637028077096290312037420626788774069469531915236390605953))) (.v (154499279394500295811,239235141886651055489,48257))) (.b (.b (.v (199173043781154143619,199170791946980588929,0)) (.v (4095245886098790769622746667138,70865006235248177498271776907545870040449,1664527071475570136761371867018009013091064232786286960159822977265433499667292803804071794607235668097))) (.v (3382150262477312288718439340674,66526353484361737867987581818348524207489,5721184897)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (483821590152066,483804410151809,0)) (.v (19570499842511386655981954,1424992973816705,336208797838630409997924573456236929))) (.b (.v (209263567638521742211,209259064021714371457,0)) (.v (27957436551112947713575170,241681495913477491084688204590386562369647217645705856793877592060006279537431952523960229445322606192591745,98416045136612552551323904214264973815936237292241586900691906750806294178568791656547617025)))) (.b (.b (.v (2639378229379956334702113469059,1407402163454849,2248290945)) (.v (200614373784826481795,4105074150528597072438467183489,68737))) (.v (238951263396530930562,238946759779723428737,0)))) (.b (.b (.b (.v (3857524526319940321684826235778,3857485840398560244737895441281,0)) (.v (3753572281828660607415249828483,232894139585735631745,982986396957313))) (.b (.v (240966918917132297090,240964667082958611329,0)) (.v (3342536747887149765086383857794,14160208769,237682584998470869699431184227354660466098626126610838060162144691705447922926422787659829658019224249462194005608785453213256631933028487911226693110422896801929919647515254288239726001335098550456299028964331502431062975764660490980346678211475414984384575016959623800003129139329)))) (.b (.b (.v (1960989165695702851201366636803,3451439958603843195509076550529,3322034433)) (.v (2733507423019913762255952688898,9333019842875285548136877062907301548167226241,306270638261318908148096240408503410620615661188616575444079017300473601))) (.v (3639648212808833328532098002434,211276696443586536321,122212703164914871809))))) (.b (.b (.b (.b (.v (3654498128570476186943523001218,3654459442649096109996592206721,0)) (.v (3857566347646800390002869331587,71800785989228609425038011724295835947905,8892114561))) (.b (.v (187355675323976160131,187353423489802605441,0)) (.v (2882057129856269976315867043074,47776349553903112419999871448131224162511752456966913839941593250619633931137,30125185175697141042479189300083215919314310328449331155350764795034467410868805202900271090396206202592500868895753341194461122972078168047082915615651834278508903600357740254685674432394156960781569)))) (.b (.b (.v (3500993564046695108372135826306,3500954877830167126263032075137,0)) (.v (225115809514277747202,71545557988169643929109026208002911458177,1262264565021185))) (.v (4090262354117629804700749926530,31092563024291557294658433,518988983570561)))) (.b (.b (.b (.v (168908788311506957186,168906536477333271425,0)) (.v (230592408781718832130,1759248971412353,10066478081))) (.v (204939900884946956930,227417538136048317313,45697))) (.b (.b (.v (232319952656244437891,232317700822070883201,0)) (.v (4065533285399719536758077286531,1848258034740148993917320853798991146342602073445137703302708322962044157117116058115323306420807627649,62357879561825809588316493230546928953473))) (.v (3590130838207022584268650354562,3936715400783168022136125322113,38785)))))) (.b (.b (.b (.b (.b (.v (1779057377414018,1779040197413761,0)) (.v (4110104151125143919751004970370,4110026779605783162754575829889,1174301621509505))) (.b (.v (228860820902386240386,228858569068212554625,0)) (.v (4065494524177292814402470697090,14067713926620428086475763277501166490920863703621927177207974203638839683916648043822772893485953,338955309351052513669813384024773530605133972173166252428121829721445819394731056183732120816553098895600172573974166495797807232154603486251003235576035039361)))) (.b (.b (.v (1625140295388035,1625105935518593,0)) (.v (3822899984168530393173493839235,69929214149206177742119782111681722928001,1339229271651713))) (.v (221366787140835658371,206088514490127797121,51841)))) (.b (.b (.b (.v (4080384749850268853098835749762,4080307378302661108035494226817,0)) (.v (3080133429335367920911057698051,226552730459394222977,386833454521608423078596715581947137))) (.v (241545543491340512131,241541039874533141377,0))) (.b (.b (.v (206093018104586464130,206088514487778962305,0)) (.v (3223732358599139051618972219394,20539029163282474985487383322525682999770249752312410945055617,16822953711075304041793719552713218997522695307144260757895169))) (.v (4105151786778044507936401034754,3481152295150148753444273580929,36353))))) (.b (.b (.b (.b (.v (3946652129309192256723312057218,3946613443092666526396842122113,0)) (.v (163434526609242508162,3758452752923184642525124303745,7281494913))) (.b (.v (222808282069591300994,222806030235417615233,0)) (.v (3585176433187996983099476304642,1234989667997625714736439664140643423558115235437441,789924402826417152992771674605654967508246256845809593068605138904342290349018207122191307797309962261338692591804421876680282167568842551260045603927498692628901302525688120566540988844552662457945385533564845755471958097306869863684429626650200106516426679041)))) (.b (.b (.v (1728254662697947922339876713347,3679221870288644194007068597121,3053597569)) (.v (3788238985294546856678558943874,31697045822164151862254465,672176123912213379422055745029538873850506197723793381238246694594380794808123189774977))) (.v (4001165012416831243729590712578,3926811238221855191480261598081,30977)))) (.b (.b (.b (.v (191393064412156148610,191388560795348646785,0)) (.v (243563098963488035330,31923691454711733076310913,8590086657))) (.v (179573393576237120131,179282911386816134017,47745))) (.b (.b (.v (232610421617165892483,232605918000358521729,0)) (.v (2570096352995698433038150423938,359759603575558912441733188315519474491445429451009424949780487663221633,733370609020185960306663631873032930942293017807180537336225395026176572924774246929793))) (.v (217043531612310403970,217041279778136718209,0))))))) (.b (.b (.b (.b (.b (.b (.v (492618136160130,492600956159873,0)) (.v (4001129537981076842570884343427,4045657259912955416891913078657,26241))) (.b (.v (219925929930233644930,219923678096059959169,0)) (.v (3718913285316179148881546088962,9360690780451887741003005044921117979471999840841803759219997952669029026992847772340578066622464088150223017265771060373750515206017,504838731460813260789818935634260969295583890554787700522331121477086140281848455190613790300414203128213315789631038591489)))) (.b (.b (.v (1367854020839299,1367819660969857,0)) (.v (3976405946852611740851662910722,4114982355459542574035089180545,21987800668986005853992193))) (.v (226267000407077603202,226264748572903917441,0)))) (.b (.b (.b (.v (3550516378840059011697274660738,3550477692918678934750343866241,0)) (.v (3193981978664126258977027034498,241829219673888204673,48150986247095207321686760457251917565313))) (.v (149885275622003322242,177265076649838421889,11649))) (.b (.b (.v (205514270384773818242,205512018550600132481,0)) (.v (3278204062347942942676909046146,70099365717240557267326360163968071460737,57508798068365091182399088445140580317569))) (.v (3743636574227026705158794176387,3743597888010498723049690556289,0))))) (.b (.b (.b (.b (.v (3991217252924336976001287722882,3991178566707811245674817787777,0)) (.v (3580219006105468852325293898627,68312863819599290406775490256856234006401,327121901997926766336902920010873729))) (.b (.v (229151087557093922691,229146583940286551937,0)) (.v (2783023664557563970802613102082,2780949604733887640936464277380983579183129533323968421966379194241,13405704101441538108149552892133866854683523471266150734648778716140373612346481490940228834723317395836203522134496017747488277633369624527075843580753923810080318553245672440121612119099446990752737114940987847306930695577957349031548930441713520833233948738600128620033)))) (.b (.b (.v (4159576531579138006445705287554,4159537845362610024336601536385,0)) (.v (31092800530031393611580802,541306138038734532673542257482356609,983609301240785662073921081820729806197764902749569))) (.v (3991259943129448250775353848706,3976327290844669833582475401089,29569)))) (.b (.b (.b (.v (223096327727068100482,223094075892894414721,0)) (.v (4169482923082152177687264119555,31810395588045182410635137,23498962843271155400461057))) (.v (234915857805835941506,227994170412148897665,46721))) (.b (.b (.v (242122004239030318978,242117500622222817153,0)) (.v (3956561883189026742295828282883,807192656839835404593301896661409733545040474957262138642196029089822352285843887191937,8073018041034910267061026180940307716800429569))) (.v (2807782767281310620050361029250,4025848708115873479891488012161,142100904783967818369)))))) (.b (.b (.b (.b (.b (.v (1787853705318274,1787836525318017,0)) (.v (19721631132259496967405698,30261450158313890967129985,2584876264219909327305794781313))) (.b (.v (225690214181229727619,225687962364235911041,0)) (.v (3812955965109071315735163573250,107582773081378828414567942558675786131068893452619468399916443902831197520220421067372728193,3909376905857612529561391403448865317283843116543699786540133579059424531556231159231921872876464075134559962599941160385371124242004509342214898755255078762810016877821950368125840152276307496819035870209)))) (.b (.b (.v (187933897471291707138,1627301536223105,20225)) (.v (2688940523805059738473387549314,71885845547432007259942434882295697723265,128348924735709187228148034376530752473324589880287847041))) (.v (240966371355643924355,240964119521470369665,0)))) (.b (.b (.b (.v (12784512898,12784381825,0)) (.v (3144469023882018387071565315715,30828137595071141815463809,393324033570592518562819282139496065))) (.v (149308839059224145410,239811063876897910657,11777))) (.b (.b (.v (1794449869270915,1794432689139585,0)) (.v (27692696085906695794329218,4055560855784525722056686530433,2415644429319804484379599745752736474926882280619548825852573779585))) (.v (3659453968941322238780464574210,213005992938522734465,122789236485220609793))))) (.b (.b (.b (.b (.v (4011063394404389177890085150594,4010986022856781432826743627649,0)) (.v (3872414223391086404882108030723,225400090431827681153,1156708881833729))) (.b (.v (240969170697249398659,240964667080442027905,0)) (.v (4159578647211139795059657293826,547147516571107658026337583304515457,800939045507996903094204157010405426914193592097825766143010847643275474570798544113863699221265176843422947394500227773028915635794308998159959425704104882906041527937679361)))) (.b (.b (.v (2302659898781420488965585516035,4035752719502947916435681337217,3187815937)) (.v (3609975770813996540920980735874,161297875551377124333785880421622265066268282647633682305,3436586415961266847544015751041))) (.v (4045733951367440791662936501507,4001091040707921938943213494145,5821869313)))) (.b (.b (.b (.v (2946434885320214968455565425667,1253464260886401,2114075649)) (.v (3431669715191312405419052516867,540007840993647038405418729360015233,932456398268570145583870293324775425255911486277121))) (.v (223674958898094587522,215023741913325027201,48769))) (.b (.b (.v (218196400340040187779,218194148505866633089,0)) (.v (3129649935658733593848808090114,361485079654642125405148831803947707992983032506627267449449353448750977,28784250782014934520080898104911754049702356813727689723146940094664151377453845948072882241182175605100722137601))) (.v (220214118527225102211,220211866693051547521,0)))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v (3708027138,3707896065,0)) (.v (148154980765291381379,31923735554348511387648257,8462811628089815525884545))) (.b (.v (205228291791440478466,205223788174632976641,0)) (.v (3283156049168587382639871405058,545509482259174145153632200132252733709974839777949800803248864544083120389460342260082969410074110581808438652439030366465,64647132473152240753020266096174841238242538167098047390202200912555377460033534273142865545832783770376497836509784653634350081)))) (.b (.b (.v (1816455704494339,1816421344624897,0)) (.v (235490458206258766850,69503859892416417524829271101620881670401,9647072257))) (.v (169487432677343936259,217906076460110758145,48897)))) (.b (.b (.b (.v (3426719503649576865721601106178,3426680817728196788774670311681,0)) (.v (3951646693016311065627645466754,4001091040683421910570761396481,1268859118180481))) (.b (.v (161705109167758680323,161700605550951309569,0)) (.v (4065497206224644233737982597122,243270536482598920449,157680300905218305710620658833811153894833464331965994382349305131215108010863968619091250765807448641336922909682203991393667556707451926658488590199146600622475692303989584958446403802723168437641016013046233005824601432130738177)))) (.b (.b (.v (3278203533457020112323190481154,3278126161909412367242669220097,0)) (.v (4139814296489940478024963486466,1221836019455304827395674290161621408993031410114817,1273255705080577))) (.v (3753578326817470489050170687618,3748549194831410823278276829441,32897))))) (.b (.b (.b (.b (.v (12046438659,12046176513,0)) (.v (4159619712642020801776386866947,227129250585744969985,1198490575339265))) (.b (.v (214737618233043882242,214735366398870196481,0)) (.v (3446567383378426599057066840962,107328144555678874403821435826810017456067743941072564290808435562638780043640718756191375617,29938306467384830355346742750334711322300123665446288761896753937131229203557697218834380275317484167432019195658997157914571610479261217978472885523160368668502694226009343837229517332327634793812865)))) (.b (.b (.v (3005811201442590063641739153539,881829179707649,20609)) (.v (3332667379419443123197546087554,4129837749274392093027899494657,57253593432607323447556506919199339332737))) (.v (27126279008690306170619394,541305573532107502918003875691811073,42084205595931575809)))) (.b (.b (.b (.v (185049671783464448258,185047419949290762497,0)) (.v (3302924782285656758431133234051,236352901900734247169,175535459095124538241))) (.v (171793066778811609090,177265252571933749505,45057))) (.b (.b (.v (231454775539740733699,231452523705567179009,0)) (.v (30715376687989364701437058,4124886140231536880673072836865,3416777184152635037428865997953))) (.v (3218780447036312789768076553219,4154594321054120021968996724993,4949437441)))))) (.b (.b (.b (.b (.b (.v (1787849360017666,1787832180017409,0)) (.v (3748625773010782358277609390594,4134787016003295493189066230017,33281))) (.b (.v (215025903588031629571,215023651753858074881,0)) (.v (3892188434368823703375584705667,107200823007764971151239716890027988375121184352022359675280017977175988827682329365768800513,504193134514010034245041106677592071091978055274717019704079376236466360139939960898376915830651451011879747913553662852225)))) (.b (.b (.v (1834047773100291,1834013413230849,0)) (.v (2550290181278527763586476301314,364504620009486131398437652393126859413102452379590585952528876896995585,5764873558428560558927541341129660801684233217))) (.v (191969276673120323331,230299960645710432513,50945)))) (.b (.b (.b (.v (3000897446861212868444292393218,3000820075018459469984231991553,0)) (.v (22403594317400732399451139,1728461706307841,2936452444258677694654836784129))) (.v (170928531780739180546,231164321918378748161,43009))) (.b (.b (.v (239237393719482542338,239235141885308856577,0)) (.v (3367338352192281939449523484034,21191852724405350690838493167906830564902158523679365830764801,1053762126912056927540274848831138865881575491515777))) (.v (19494948894115492941663490,4129834878051070281992403872001,270497627639041))))) (.b (.b (.b (.b (.v (4149710940965703799716274641154,4149633569418096054652933118209,0)) (.v (4085349317159561917093525112451,237794124149347784961,9043101313))) (.b (.v (236931234036323883267,236928982219330066689,0)) (.v (2901825900400632205664848321154,547796538822804027650943756634659073,20294865215330830588369109804004564916682148040815356823251737218254920635999308543932741824130973307469544472368116504312729506298620546822555926667042359989482725142220740884154082616774522347316763785631463297991440307313153459493505)))) (.b (.b (.v (3471286025440588788096108484866,3471247339224060805987004733697,0)) (.v (30261974162261447021051651,71885855283077749413379696943146618542337,53935829321398315765805518606285196640001))) (.v (3758491136585150836001210772738,218770743398202792193,121636380950841666817)))) (.b (.b (.b (.v (200902313885647124738,200900062051473438977,0)) (.v (3124699195541110864382142070658,9366470960673081547222024897018093969214748929,6355845603120261535047149794328485730675998593))) (.v (242408031210724178179,242405779376550623489,0))) (.b (.b (.v (232896391419036727555,232894139584863172865,0)) (.v (3565408644815737125169300642178,6254730881939788355626003991178800315885817272165996553272552107777055553770191105,1574849257762453025510329870242483396892938209603492686146419574843900520831718126989945758924079765889))) (.v (3783288434084554444448389713027,4154593074362915719508723431681,6878841985))))))) (.b (.b (.b (.b (.b (.b (.v (1779046505776386,1779029325776129,0)) (.v (150460806182184812675,30299229090223028070188289,8311694747698889951936641))) (.b (.v (210125971796565198083,210123719962391643393,0)) (.v (17152621683180430785121410,363641875388064392827919458643462270690218131458518896244909899241456897,8184521681925168566872165373198785893932076161)))) (.b (.b (.v (193986728773055562882,1578922974266625,17537)) (.v (2391830758637281437425600837762,242694029550505116929,16295676015887321802284975830029568175280102470312298727749761))) (.v (241256879903698371843,241252376286891001089,0)))) (.b (.b (.b (.v (4055621718086191703758855218434,4055544346243438305298794816769,0)) (.v (3268263821220583740001086765826,3996135918186933221407915713793,22101100570886619055422209))) (.b (.v (234627928697044509955,234623425080237139201,0)) (.v (3605018532951830464497180879490,107777,1216018381016520955366892955892928005427050556845010248067595811028590025564556167351133948218182168402598445248950544768323514651146595166547013138057089783464603410245281651105379554185653573445880881514712856077600813099649)))) (.b (.b (.v (3070230664675239101142588089602,3070153293127631356079246566657,0)) (.v (3545603304323268651656581246211,31752830968331307667368464033527217037907812321072689605851506349095195104309279438071640375502804861122053891329,432267012685799048366679297833987329))) (.v (226844839923155355522,4169450470431177739033725035777,778475137025921))))) (.b (.b (.b (.b (.v (3624823419859905755920701199618,3624746048312298010857359676673,0)) (.v (3862479535784869931265269469699,66356229825284455161301725422952200213761,1216083466031617))) (.b (.v (187355675323992937731,187353423489819383041,0)) (.v (3560449518098921537120588145026,47776349985272132171971040844092416265171644166516338901351675868201707869441,8924479379652634407441954154593576911152512747563873717791916323988381633235652019301949622415676253831575298865611555346230256908721322561029746608765852743175176782823953244908128194859658459237205701104727004658409857)))) (.b (.b (.v (3302922591087720852744506332418,3302883904871192870635402581249,0)) (.v (4134864274193354969933670561027,4179353612997359440700280886529,6107084033))) (.v (3659453780280993991090399220226,27956901879815731142644993,615746359136769)))) (.b (.b (.b (.v (170061602064209163522,170059350230035477761,0)) (.v (2931579567142781425520556128770,224823647271693530369,52489619526170222652835060059199359826433))) (.v (208110582357224240130,218482541612004193537,46081))) (.b (.b (.v (236355122943045825794,236352871108872140033,0)) (.v (3704058495976635795289833496450,820791450245481938257317805129812692166369223841362728618352971648106682652310821369089,63038449487796180104536228810552399519617))) (.v (18626040667079658606825218,3966427359551107361742939944193,274895707705089)))))) (.b (.b (.b (.b (.b (.v (1642706795498754,1642689615498497,0)) (.v (3297969961999579908083361812739,225688213054631906561,1066550136312065))) (.b (.v (235202133272828480770,235199881438654795009,0)) (.v (3723864025752008004692426910467,14084402216551513283633019031382567176205690031362297678590489216352982152980732303259646571023617,1152786335377456913407028650588926868441507900554630114864750195753514657956085267793510887265364304959943340109620019156796371359649393409)))) (.b (.b (.v (4050678684893727355272043970051,1328233803042049,2567060993)) (.v (229149323961582292227,3936717591971592470547914771713,68865))) (.v (241833721088216190211,241829217471408819457,0)))) (.b (.b (.b (.v (13455600898,13455469825,0)) (.v (3892222737398859622429795566211,536762729730669465108508999988489473,6690361289897348238997467459013090603236999809))) (.v (214163127786048760834,232894139582195608833,44033))) (.b (.b (.v (222810456887401016578,222805953270593514753,0)) (.v (239816207429722720130,31432602522609839690181889,1403004033058689))) (.v (3550553099966153688316243120130,3877291898789886335809090678017,36865))))) (.b (.b (.b (.b (.v (3530746172646712535713487002882,3530668801099104790632965741825,0)) (.v (23839260598346258105908867,31470383760197055823420673,1191889898454657))) (.b (.v (220790346182258105603,220788094348084550913,0)) (.v (3154367330703128060752227084162,9422223419171338785801794831627382673633418497,103788885634055743058430573519613816652674833566970305286853311954414569168327041107352385216623307678322959763590815986427933901777704837672897101216323367135495578991844237847072162159485357426243272103308893836671464524760763074707824242135477818805307232317745025)))) (.b (.b (.v (3520799017965887399975870291202,3520760331749359417849586801921,0)) (.v (3907042241516669877596104976259,1227682081755470575313487451978150306573082467458305,445247566663663405269365913192392577))) (.v (4075434274190069571114200600706,4090223667930790008737226743041,4225)))) (.b (.b (.b (.v (13958921474,13958790401,0)) (.v (4184334047853201604943385350659,1798828856655105,7047176275622928819201215096105931789744361985))) (.v (232031669502293228802,232029417668119543041,0))) (.b (.b (.v (211857561854956305667,211853058238148934913,0)) (.v (3966461210015357596042342461827,243558718479853124865,2504502177591908775776331672807073646663075843707221223419091775873))) (.v (4090257215956059354215842459010,238082352326929218817,16774262819495763425504641)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (3775136514,3775005441,0)) (.v (149307893473738097027,31810395587864862235230977,8387253187894352738910593))) (.b (.v (227998674026271900419,227994170409464529665,0)) (.v (4015978736039862101499462439170,9371781543844180597614353626499503095155573087591073631877001896121937257206254317075908671279643864708462467613902918688731908244225,29047287837972931240871086080542749370184502890872170408476765084225019575064475850198972347482747927794047668481)))) (.b (.b (.v (2936484065814370812236105269891,738892466766593,17025)) (.v (4040780566697782293970859478659,13690422017,3193946881473218906560969985665))) (.v (236069227914508681987,236064724297701311233,0)))) (.b (.b (.b (.v (3817951699952413029118385726210,3817874328109659630675505062657,0)) (.v (4115058820272430833201557317379,239523466825164858113,9747736321))) (.b (.v (231743412739825246979,231741160905651692289,0)) (.v (3406951073142697600398167268994,1851608854143745,31246457995902188746483371787125686450037742035246596619122256087467958814713318002464832773958995084298795817534723898225938672652357901539687433820904111885780614326792717505969510489186996685266561)))) (.b (.b (.v (3203929246701923136320076800770,3203851875154315391239555539713,0)) (.v (3525754744891848874840436392834,31357042929385118881768193,2274129807073259970227229202524166696801544072207712195977345647489))) (.v (19570503299050505148697602,4169452170512799120527338955521,268298587606017))))) (.b (.b (.b (.b (.v (3486178820349557160713235337986,3486101448506803762270354674433,0)) (.v (3733768981355280147471696955523,240676115647431906049,1207287020685441))) (.b (.v (209551672666304582403,209547169049497211649,0)) (.v (3362338612774094485685325276290,364073264154071921597653322140825701930206849915779219542997954111705857,5902007458263651255645609986768580281564384553153837098845206545790959344342872784113704239893924521101788437660692691526058139651160334742653453481076299092896436859425623650393196982902209139194105853929556001814305928987513087343037502170189639868097665)))) (.b (.b (.v (221366791534838960770,1688879774192385,21121)) (.v (3674349333168434526664354195971,69333710271409179800827680550235553354497,184759268738630576641))) (.v (3758491439054972036418418118658,31205907313977960276611841,686114633551873)))) (.b (.b (.b (.v (195140191240856154882,195135687624048653057,0)) (.v (3520798073471261782593440743042,239235199065064157953,3035490254197094358480375152257))) (.v (172655813970775945731,226552932769265267457,45569))) (.b (.b (.v (217043531611689612034,217041279777515926273,0)) (.v (2550290181288618107121940454530,364504550897892982692032143450233250156017403382552907104052966259389185,12332211473686580776561125436105387353555405310397568337082960424807474109061329472559145675807873))) (.v (3936785707601918144666537323651,4085271945612820743303674917633,5033323649)))))) (.b (.b (.b (.b (.b (.v (1730667692165890,1730650512165633,0)) (.v (3515885943120800402910503796995,227417579918798818049,1002777841139969))) (.b (.v (197157718116490578691,197153214499683207937,0)) (.v (3911993472743110302550389577346,4161906947962258074302454334142126386751172438513626791341659914491888126523883521860176877205014471447013080418192129,1146971581218515398728878951500860848018979672486928770724644015909451776329480183238341883975854285224819552245876205125104665620717393537)))) (.b (.b (.v (1801048096656131,1801030916524801,0)) (.v (3545564618947222473937791639810,5965710717529319550256410950939759788391177579191949593114919071669422762425010945,2357091103497392692107011055873))) (.v (182455664372823149315,182453412538649594625,0)))) (.b (.b (.b (.v (3446565570258326124054496815874,3446488198415572725611616152321,0)) (.v (4006075442327109949200783525763,226840960835277499137,22554420659599940706781057))) (.v (240104477369351580419,240099973752544209665,0))) (.b (.b (.v (230302212476629314306,230299960642455628545,0)) (.v (29506084238870086292998018,71885861773528051008883614093129990499073,7370536995871319002540500662551862638320682881))) (.v (242697547994911623938,4169452170541910892098057595649,815858549148417))))) (.b (.b (.b (.b (.v (3941738714420864300534544603906,3941661342873256555471203080961,0)) (.v (3436661974099390021736010780418,238946915909468625665,162853595223215476481))) (.b (.v (160838159642218896131,160835907825225079553,0)) (.v (3644627476248864806717662440578,9388771620802967630680493441641848690715106049,2673112088874208600770155962498497837422002405722297208434443079285573543623935746147613542019557357271679722914769918774403981280590113112556563213690251033509262996855016588838054045272885577718173914218937808836931723613543320745182112897)))) (.b (.b (.v (3679260556504306957233040939778,3679221870287778975106757450497,0)) (.v (4055629009178794877147769227651,236064660528795179777,2277420238690519899634905729889425180452958518533039183774701734273))) (.v (3728818165658174104924405933187,4139741458458258182982397516545,5553431681)))) (.b (.b (.b (.v (162567605689543703298,162565353855370017537,0)) (.v (17605973765467704484302210,31508137327725339889318657,17605383467405511604964737))) (.v (210126009184071105282,210123757349897419521,0))) (.b (.b (.v (232607857558499523331,232605605741505706753,0)) (.v (242407835500355694210,107582776966746255471252656383572499710298634701989174649295903596861880852791734753676196609,141949967350593046399896672994706727918863943692410072705))) (.v (4139818829939572488529957381635,4100124543781236010925450001153,5301757441))))))) (.b (.b (.b (.b (.b (.b (.v (1506367856969474,1506350676969217,0)) (.v (4015985233992507131312631751043,4015945150024676416068945905409,5469544833))) (.b (.v (232031537561300403971,232029285727126849281,0)) (.v (4124923806060074321513911043075,363210516241389983357464248859263490671167079947805724815204037255464705,1708272786851143268627895062607570027481376400875907612392869533532271853759022948872333072280351556609)))) (.b (.b (.v (2966195004215071241111804982403,1405201579919105,2365731969)) (.v (2768170537468538287038023348610,237794086767311406849,49171841136347872237777722550765979054465))) (.v (230304464259665676035,230299960642858305281,0)))) (.b (.b (.b (.v (3956590254791004888161793222402,3956512883243397143098451699457,0)) (.v (2629519893037116805107767588738,230300048606909114113,382290838503177674370701067800426369))) (.v (202057731263428994562,232317700822255445761,42497))) (.b (.b (.v (239527948447964882690,239523444831157380865,0)) (.v (3941744910262824355094239402370,70269498463223583782371069484839410558721,59635570001053894996337455185570136480129))) (.v (3694157129050225531454730037763,3931764509546359318222620256001,4597115393))))) (.b (.b (.b (.b (.v (1634170313323132629576940001026,1634131627106604647450656511745,0)) (.v (3936794094594541257786231527554,71120216712354762927387235839142392960769,5352102017))) (.b (.v (229149253592854861571,229147001758681306881,0)) (.v (3441575237844034253271433909890,161489428724942084912515006313764625281056292247798257409,524205758230403971962571215299723121859198814048241922513924107207993777921903383997749969925905565351264477423464911902337)))) (.b (.b (.v (1624266830481390189937663815939,3491054833217679823865930471169,2902601985)) (.v (3907075524454438154592978370306,4110030368631403957374937159425,431617916153997963237975260336914177))) (.v (219063431213435246338,219058927596627744513,0)))) (.b (.b (.b (.v (185626279871181633282,185624028037007947521,0)) (.v (22705835283911200981007619,1801030916585217,403060090310463475923841554724306177))) (.v (223961201374117803523,243270525486392063745,46593))) (.b (.b (.v (230592729839013492482,230588226205026252545,0)) (.v (3713923633150074210853893588738,2761203374285843632313227905538367061375496019420927046296061310721,5409905522961439080344512460730635539119030769229761189787620671169534876526462721))) (.v (18626036634077588787430146,1787831710316289,2441274539637996467917661799169)))))) (.b (.b (.b (.b (.b (.v (1761454084853506,1761436904853249,0)) (.v (231168825535404327042,31470383760285016149659393,4093788289))) (.b (.v (201481087994678382338,201476584377870880513,0)) (.v (3416810958700171677472928444547,1839508965090912811783311220879642813517897818588941884525098364662804389128358657602746410343671762689,29911558675621251322467255091626741839654812575044660613938087863294112817102527205415855688569800540685538046081)))) (.b (.b (.v (1627339687743235,1627305327873793,0)) (.v (195716264967532888706,515344336831143585997220503353511681,8254571137))) (.v (150461714385399590146,231164161388087267073,11521)))) (.b (.b (.b (.v (14143467266,14143336193,0)) (.v (22819176979418666185932163,1794430776585985,2990920068170780256125967285633))) (.v (204361291703951732226,232605918004854828801,44545))) (.b (.b (.v (1851639556501251,1851605196631809,0)) (.v (3273246673105165931853459507202,71715705662134885175887314817049759543041,60316158749496521233978477153620183894017))) (.v (19419394489180480734629378,4174403175097356211587196841729,272696667672065))))) (.b (.b (.b (.b (.v (3753537185239873081475833667330,3753498499318493004528902872833,0)) (.v (3669392019182899063894986490883,227994170414313185025,165159191943015728129))) (.b (.v (233763358514835005186,233758854898027503361,0)) (.v (3619839774604781790290084515330,71800787936627135693691754630300767067905,2686135629084674524982895596899217545215095005497430936547633056408685116777288937871810723327920893546519254838923920514502562151637928981745100529648135684212947330412060565778401125927847720310614592045272557755416566714091049006026345985)))) (.b (.b (.v (4035783585471068496871020715778,4035744899254540514761916964609,0)) (.v (2579999495517490218076171822338,4090223139100972781194797342465,906149324190274422939023926990267449486507015038209))) (.v (3293061458412746516529282316163,4159548876872684040083260759809,5754746753)))) (.b (.b (.b (.v (1763678173282051,1763643813412609,0)) (.v (3208842359263679909601267305219,1801030916587265,3085008724645319577873022077697))) (.v (217910580076330925827,217906076459523555073,0))) (.b (.b (.v (238372759752394833667,238370507935401017089,0)) (.v (2476011285775632344092632169090,6262141745270020267191262675178888106455745823139026414326223264727009332105019137,5669280311720942305985784919201723850997689977000061681438517023997926983896021633))) (.v (201481153967204663043,201476650350397292289,0))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v (3741581826,3741450753,0)) (.v (148731437119514739203,31508159521492890873430529,8425032407992084132397569))) (.b (.v (240678525809098916354,240676273974925230593,0)) (.v (3867418111018697825506960875522,1234989701448913653715760568518006671590016915046913,3777105897820389900718332049481174480242322368469739437641760191304540206198388180055264429340439875023927465126789578497029389258379632855686331828932245190274239977883494171321536704216852784441400107009)))) (.b (.b (.v (1352460908380675,1352426548511233,0)) (.v (214737618235694693762,70609793810703451530347324857030944178689,8992767361))) (.v (174098964764177121410,240387806104647811585,49281)))) (.b (.b (.b (.v (3515851375420341607549618233858,3515812689498961530602687439361,0)) (.v (3946690814655838914083991876867,232317700824319074817,164582726792112141569))) (.b (.v (228572572936548295170,228570321102374609409,0)) (.v (3149417761741902752448885710338,243558773455837176321,4090637008631143956802050938516057714016965037978417316006412495634744932434929856615805345411398230110945896607330529089693655794848406385490173374932314687548653872129959099461991556179010370570027163137)))) (.b (.b (.v (3842668603936121625743561482754,3842629917719593643634457731585,0)) (.v (3852607409746245430233417410307,6232498461568567661718125280605211158521467744323053397911532739902539647515058689,25463464418291965438879489))) (.v (3808044552890647533182351868674,3916905904505007598913414423041,33537))))) (.b (.b (.b (.b (.v (12398760451,12398498305,0)) (.v (3907081191633176738210907479811,71290348809117466093057784862474424750593,8858558209))) (.b (.v (226269252188637532675,226264748571830161921,0)) (.v (3238548613444901791525694235522,6239909437978305822867951664134214839098151293877910443537362753883850313061077505,13328475241169260073454941689420007202480161486249576697941304359128432546341835997464783128741852131326750883770975055710904461864431189873313945571527141678662194063841138781601293185)))) (.b (.b (.v (1396424764183043,1396407584051713,0)) (.v (4080393817150166968332489876610,20689680562721007119069213549158465846487538528840137211859457,183606342836480533633))) (.v (27919637154303945430403074,548445199592986562972099184527856129,46119461648615999489)))) (.b (.b (.b (.v (237219244522800034306,237216992688626348545,0)) (.v (4035789932365055981802014278274,69333701184850062414705612683549536891393,807063345332865))) (.v (226557436386055860739,226552932769248489985,0))) (.b (.b (.v (2941470808936138438062981266435,1787836542120449,499199150013441)) (.v (2446303671326026443740689096450,4164500372606414113932023394817,5476599278637152314037118879893115161118697273732656540685237554243455310188666625))) (.v (3203890561374302432536075605378,3218707231218191708226087744001,38273)))))) (.b (.b (.b (.b (.b (.v (1673493070744066,1673475890743809,0)) (.v (3238590887792381545508122158595,3728741738615570942568733805057,26113))) (.b (.v (223961146404827859459,223958894570654304769,0)) (.v (2966242983839866263616543399042,817877372800715088605468618009205801773421291915403753179797216480248851244069574380033,5756867903307310006211442599385971159131217379897612438965752590525932196197025860822910593787792604939669717665887961469837331935604556126235047197197637359075674168449)))) (.b (.b (.v (2976099393785766074226594564483,811460334864897,18817)) (.v (4011069212462506951437759831170,1230605096182801904565075621753074777338699275520513,420584196199326438676826955519777921))) (.v (174963693276296038530,242982257722298386945,51329)))) (.b (.b (.b (.v (4050642907952702078232862009858,4050604222031322001285931215361,0)) (.v (30564218590595271073482115,4119932868892909104858392635905,4228007297))) (.v (167181303794335262851,236352901897546541569,43137))) (.b (.b (.v (228863318977268836866,228858815360461335041,0)) (.v (3590169523551648655944475491202,4114981864333716625551714904577,3580186364913205770925388217217))) (.v (3778337391725965332059007532035,4110027950757859061195373472257,6325189633))))) (.b (.b (.b (.b (.v (3951637210135480178378159823362,3951559838587872433314818300417,0)) (.v (3763442443692850058236413777666,237793750313884391937,1227077508568833))) (.b (.v (212145671287379106307,212141167670571735553,0)) (.v (2877066684042062560175321257474,161872567225297585810793656062170465205493313302295714305,45811844429083983460204890933522796309104644070785233387931821682106989688420588568261132588619675546329708282085491766516223972156848464649799983327051333365353173917240931262733189698684196875219663842397823770524075187343026937544415652217796826625)))) (.b (.b (.v (3456430858296736215147653388802,3456392172080208233021369899521,0)) (.v (2327457272127496615156955494018,9388771790943501989668052881399059021323000321,36524979447417576037301465384529994974961344814114015097255866718302079432321))) (.v (198884850789085796866,198882598954912111105,0)))) (.b (.b (.b (.v (163432321005644036610,163430069171470350849,0)) (.v (4179394490367145216656756092163,243270525487012854273,168041763986712210689))) (.v (165451925936008378627,242405779379050428929,47361))) (.b (.b (.v (240104477370374978051,240099973753567607297,0)) (.v (3723825302297848898452879465858,9283055352090028369188317980463279807017622785766079298205701843242432133394466455567837698696333475294407984529879094838027494849025,12515772350365893710813059391025009605229429417654895613526765505646422889009075834072117289311617))) (.v (234050709278161261058,4174403401791988837911533648385,888426350137857))))))) (.b (.b (.b (.b (.b (.b (.v (1425003879073282,1424986699073025,0)) (.v (2802833651941662435558828680450,9355314718151063336179905462482944858129630721,5374606774287228268010990500679549504616277249))) (.b (.v (210125971796581975555,210123719962408420865,0)) (.v (2718652406652253255814818962818,1224017062715069220027927525462593923511733908998602990382167754333122822257186037147954735187527401831752865341992422730048521772774688257,43574413843711790701792165888570721703448084054312587662997795945707928743332998653896952227050282538599767900106457357982916997349094919598504020369037192185338697641100956204152939650642694134887124151787447643119217065536116502972825408652898868609)))) (.b (.b (.v (3159361554366998790111662193923,1310641046570497,2332179713)) (.v (18059325559524602031771266,31923735554190183491651073,18058735261462409152433793))) (.v (186492879734927836419,241252499433938142721,50433)))) (.b (.b (.b (.v (4144756989645214077440894576130,4144679618097606332377553053185,0)) (.v (3550550304287723371497563392643,232029417670267053569,1037962565552769))) (.b (.v (232322204439515932162,232317700822708430337,0)) (.v (3416854404471814196956938649475,108033,240387649631772505083867013647845417836014340397032129100588678575641070170719072762526898286895672103387264018241886705381104290052821282107435989830510490749917193633955377194672293281565654913)))) (.b (.b (.v (217045838369468605954,217041334752661104129,0)) (.v (3600066206089093898949529839618,545509482258084413081220478692520261385402885881342022742376994280986252932553738021018084975946886943951959424185458189825,91031690645278675225011128359398876689523610087994777215603237508064478171954401307714004993))) (.v (3377200089032424355088050841987,3743597888010498723050143540737,27009))))) (.b (.b (.b (.b (.v (4100156618272806191878075979266,4100117932351426114931145184769,0)) (.v (3619878459939899445911713246595,68993412327369882007776184503733928007169,1128122972007809))) (.b (.v (229149253590019511811,229147001755845957121,0)) (.v (3639675791631428566004787321602,2771076376521938615770229197922088357217327794616183125462709671425,230692389350293177937966072784472357538101066907228666516537627275985936739590427208443287218677453032898593463409866912029546351960009184539947777830338468832970038357783831394578125201661369089)))) (.b (.b (.v (3852568610761895069329522054658,3852529924545367087220418303489,0)) (.v (25652627136012755652708482,547147481907879842918174125556192769,7270183642464301424101733944161682284769052801))) (.v (3728819110155396328937429980675,3728741738607788583874088588801,0)))) (.b (.b (.b (.v (225113559928871990786,225111308094698305025,0)) (.v (2580001875889092499821325346178,20739896035671963731110085017538542693438839326644245224437249,52489619526506943854703898779096117831041))) (.v (243275029103300097539,243270525486492726785,0))) (.b (.b (.v (198022459819192251907,198017956202384881153,0)) (.v (3119742561584419935149376162690,9422222908736105528486807386755551480133154305,2455137141308007584450589891537846905812924892361158149496637639553))) (.v (3664407353598875029875395538818,29014733589390881169012225,939006821019521)))))) (.b (.b (.b (.b (.b (.v (1785643323887106,1785626143886849,0)) (.v (2570098695588078532396218471682,1201374784674316716960356041505441129336984125509121,44322779762978063725990539325755002868993))) (.b (.v (238949011613527870979,238946759779354316289,0)) (.v (3619839774635336846775245229442,1846070750639804651409596205246658435453759775217398468627857310862504885456609713846875768787090771457,1149506696817145322577410599175476167720746970186388023394346878360814540508788807632129232418459332767946142693184293861352730042870700645449165694077783519172173925247563484905384413253458823613567693487176476850201439653249)))) (.b (.b (.v (2995906811864401258339191109763,1682278543674881,2600614017)) (.v (4095241654796163743627147089922,106946186711233822199613137459920631490391262527678566924141725254973742241772424641764347393,81483041767354337513650147972083082007444729899247353474498087877800840064857261086339110913))) (.v (236931566106971655682,236929314272797969921,0)))) (.b (.b (.b (.v (13958917634,13958786561,0)) (.v (31508712063313123425406083,4174404006256628060470259166721,4731325569))) (.v (232608169838206430722,232605918004032744961,0))) (.b (.b (.v (1673518203039235,1673483843169793,0)) (.v (3763442405894320238340595799554,70694861806587316590700091773212413881857,8061862989470022334738152257151186556963411457))) (.v (3842711218299462223326265798147,3842633846751854478262924406273,0))))) (.b (.b (.b (.b (.v (3907036839131428639859456482818,3906998152914902909532986547713,0)) (.v (4115059764761003434543885364995,9154611669432184443875992495021166417154350593,932408962756353))) (.b (.v (240966371357791395331,240964119523617840641,0)) (.v (3803083989846354859778967349378,545200395345674562890915759356354049,1186497723933472158311194380589463116902471360724664857939310278616775879525443455809180787781312744170292596698741545267845862284690290215985589073251145272935719229333124390575668433006921212557638531723092612572787437417642768958986058927613343631947606922325862142555469365975545149579948344710337154489919617)))) (.b (.b (.v (3817950415172719121981633748482,3817873043625111376901112487425,0)) (.v (3842672532966941372259672427394,71800785989213754069012758798888318754305,10670476161))) (.v (214451298791256808963,214446795174449438209,0)))) (.b (.b (.b (.v (14143471106,14143340033,0)) (.v (228861054001552471810,4179355804185783816543245909505,46849))) (.v (169775614674883493122,232029417667146464769,48385))) (.b (.b (.v (233186860401265245698,233182356767278005761,0)) (.v (4144722951165121562097324833795,2771076451846967875544686499063424953079710479601224328028113567233,323525132479810129866263981413463023964454014956206176649030212784405505))) (.v (3466335171969453442213211299458,65590582816955279023385683839165132897793,6073507457)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (1759255179035650,1759237999035393,0)) (.v (149884349827961454851,30563677866200668861301761,8349473967796621345423617))) (.b (.v (242407835498275308546,242405583664101622785,0)) (.v (3723825302294966766216199691522,1228378017425076034982392200348530311821902499454895524405008427831870811943371658491161931266956266368465981076823711583032150273223263233,19355183217944411445603050424808768048697945454611679193576372697250008193205760785746860596037958588626536155551352873940627215899871710172642696449)))) (.b (.b (.v (1728478886380547,1728461706249217,0)) (.v (240392314139416218370,1834016315753473,10838231809))) (.v (174385123660489212675,236064724298372400129,49921)))) (.b (.b (.b (.v (3704054302445446682052443644930,3703976930897838936989102121985,0)) (.v (4179427018018543812846882675586,4179352895193330333782416499713,1282053542927233))) (.b (.v (203496413658150642435,231741160903453877249,41729)) (.v (3837712385756066528312751956738,14176986113,535852269515021814267956630300337927967515557852527960449758814452825445315950132802016960445201341507779025975631689020083857873992382813565379600000426396265601618991271492838505256098305574166866465726724528510150833956190101458165663615570103059776247731763017998068770020768597691901474382593)))) (.b (.b (.v (3590167710146490025594117710850,3590090338598882280513596449793,0)) (.v (3520804949284416816583549550850,71205288602104743193027377938500207993857,1039146999034256275572005502338260220508155894989057))) (.v (3525756520546610790323705918339,3907004386489677808522171180033,6056752001))))) (.b (.b (.b (.b (.v (3684206045312354066513315238914,3684167359095826084387031749633,0)) (.v (3713962318492974082233119042179,71205236678715254642371324809630470837249,1121525348592257))) (.b (.v (206381277068258612226,206376773451451110401,0)) (.v (3733725309164839518926694406658,2780949303431280270277185610411703232887093313101105843858036724737,777751650835187839763182662545634372223437947516971044782834190677069153917607998608105650664701601804305170016220367533820386733438726995309155830141071696248752704770431489)))) (.b (.b (.v (3624828180054606145637182755842,3624750808507000652356475048961,0)) (.v (3713923633187546802963362498178,1826385327241879130389211810968932649487981605845377363306295898135195778272436975848814146510750176257,898841615301677123387330908617009849653896113440385))) (.v (3629783378046990756053128712450,27768021632138500896904193,549775426588929)))) (.b (.b (.b (.v (211278506271351124994,211276254437177439233,0)) (.v (3812994650430927873779890951171,226264790356593947649,1073147323520001))) (.v (218487045229516338178,218482541612708836353,0))) (.b (.b (.v (198022459822463808515,198017956205656437761,0)) (.v (222808205103659786499,70269507549772796892598775860917218538497,212429272701340918017))) (.v (3545564656751518834298588547459,3887199423713605226415744283649,6794955137)))))) (.b (.b (.b (.b (.b (.v (1851613987998722,1851596807998465,0)) (.v (4105145477381963930579178391427,238946836746627910657,1029166388643713))) (.b (.v (197157718113252576259,197153214496445205505,0)) (.v (3986312413908594412112088164739,31752829248286087301657955980159376164790087279071797356590199213722615715733708386211580104805178621122006191105,19754770271544540917849371693697981980188345052696199966027353671736183258665139367887021093932900127986011921098257480676802802531519188653618391425)))) (.b (.b (.v (181592826996813351810,1625102496189441,19329)) (.v (4070488105362687727544563954563,236352901900784585729,191100332614982202241))) (.v (182167350413923633923,182453469713891773441,51969)))) (.b (.b (.b (.v (3580263812337457860895148747778,3580186440494704462452268084225,0)) (.v (3897140194560550914685420324739,12247575553,2966165612022477329591731111809))) (.v (232898643202291444738,232894139585483942913,0))) (.b (.b (.v (241831469304273857538,241829217470100171777,0)) (.v (4154670332533087018843646485378,47437112760656764918906943041033968140281530700340985120232283253399227689985,7794256854489874685214742282885300125350126465))) (.v (3738723386020644060073549938179,3986235042426127371979548978177,6409076225))))) (.b (.b (.b (.b (.v (4124961962976385423205508324354,4124884591133632024745447922689,0)) (.v (4020930533944804021081020453379,547147402679679513116495899932171265,892827399770625))) (.b (.v (212145671284896078851,212141167668088708097,0)) (.v (3342538258771472542681056829442,71885861773533003297952431102035006561281,103536972288240966394747175991667646974426948847930359419508868719045147311046502062597544301934738525139399333445021922986354369802096648771104051329773292429165020534711345854030598964971732359020152627216732886071166002909050442130195164830886520718981309067845633)))) (.b (.b (.v (3268263934557091324997258337282,3268225248340563342888154586113,0)) (.v (3446521444074780771421237164803,71120216712354763418522861668795483905025,6456200828084192431267301943620128401130666753))) (.v (3996216614255466134999836944131,4114981486544109306005048974337,4077020929)))) (.b (.b (.b (.v (13455604738,13455473665,0)) (.v (22932518386695755239144963,31923735554357309644946433,53680601968906037576203242256739774643713))) (.v (202633923735599889154,210123757347364060161,47873))) (.b (.b (.v (211857564058274528259,211853060441467157505,0)) (.v (4100192432750364567410240166019,358896905028440541736381642745887316553838928043501100952008030073093121,327407447075484316651403209670889718388287548446789531704894727143987329))) (.v (236355122945881209858,236352871111707524097,0))))))) (.b (.b (.b (.b (.b (.b (.v (1858211695298562,1858194515298305,0)) (.v (4030838436672253049087715604354,4159547970197919179408303917057,30593))) (.b (.v (232031537558783821827,232029285724610267137,0)) (.v (3451472600119503169060491110018,31640100351068813087304545135149519612377418718967638861766434862573913853559072913266775087266062681795383756801,19326086345019712580263024057214866924066224381145004746707302146924983927303349503914232000795921037077193080987884224175665837771942434411487028671364456474854158732068598309340971792106940272427657672706227708304847364111652605798017)))) (.b (.b (.v (1614145699203075,1614111339333633,0)) (.v (2560193248252548222313877100930,20890545711082242847031384440695201799128818179956977931864065,49341945324460492248192300191149338024321))) (.v (142103161020113891202,219634882571317463041,12161)))) (.b (.b (.b (.v (3862476815689093294577754056706,3862438129472565312451470567425,0)) (.v (3600032356230710967621338292866,21216961514438629538591376755450428839538761346386032888850433,148153751482887463553))) (.v (231166573753626175490,231164321919452489729,0))) (.b (.b (.v (243272777315129911298,243270525480956225537,0)) (.v (3926889932009593388951822301826,1233528110606560245598460005284244565484808175839233,1381008096262785))) (.v (4035828580188426796591237990914,4035752568436796161873332594689,35329))))) (.b (.b (.b (.b (.v (2703747636065150222285962221570,2703708949848622240159678732289,0)) (.v (3991255938267236649467111578499,534166601110747219492046968002385921,145847750142975974273))) (.b (.v (236931214261103138819,236928962426929584129,0)) (.v (3798139861406706317490859037826,71630640262731219844694390456184431941633,154458495165309108266718829015565854956552808934891687048269754447633920242978245152603459369377747384818140261640341367803291410687943501579571710617140517664793548991737374564675798862602244675784776792792328171203234849848710273)))) (.b (.b (.v (3505949593244465969378556663810,3505910907027937987252273174529,0)) (.v (3788238985334613517775548074498,4147131082907132723882540586695546264814339026071575246554081204290286743635272609447520185409319364148792520899516417,16019475302362391055806357919726719517398873336344187450313217))) (.v (3684245297330870804408483319810,3758452752867267360210389489665,4097)))) (.b (.b (.b (.v (195714015382194239490,195711763548020553729,0)) (.v (3491091932694569423444084291203,1158990936127151590037869603917706724024538619918337,93389603979927910017))) (.v (148732404695485001346,240387520231356151809,11905))) (.b (.b (.v (241543291705452034050,241541039871278348289,0)) (.v (3189071850592443939893581088770,237505889375787120641,2471591734923956230042116520173350825928475939156487851851357784065))) (.v (3812994801584127809985613961602,4070408958207879162084110563329,39297)))))) (.b (.b (.b (.b (.b (.v (12734304259,12734042113,0)) (.v (3505947817591722277844281489667,70439638997612280051580249916148426149889,912617350789377))) (.b (.v (225692716668218019843,225688213051410649089,0)) (.v (3931843090288991456698617347971,107455460275519404566193184661229631226914832800788425701296604146751096962987037438003875841,29986712898380114881797279365362317571092296983793027430060736489189960440714340063809944638995942188386596601729)))) (.b (.b (.v (1675715850555395,1675681490685953,0)) (.v (3570322059685906389539089701762,14084401961901617988720686860055155656994160271142510921913145709193778558318265654374729968209921,54531292958706493138489106350699003927425))) (.v (28675214638580010936828930,519238514905198687332507124345524225,38048949543247152129)))) (.b (.b (.b (.v (214449049207646334978,214446797373472649217,0)) (.v (3416847037873231063322275885186,545200271550688368289213005718302721,51638907118308633681758531471021053194369))) (.v (177267504408422690818,177265252574249005057,0))) (.b (.b (.v (1785669043384323,1785634683514881,0)) (.v (28108265489316331099915394,9020806772889989115659747908575610192590499841,954378878228319301194913928803532079449805802308737))) (.v (3461380049488526726058901554307,4144693256384819936039618670593,6610404481))))) (.b (.b (.b (.b (.v (3808003033803312557351762272258,3807964347586786827025292337153,0)) (.v (4149716305956219749148112738050,4149643240933893166062681399297,1264460971005697))) (.b (.v (202920084852376379395,202917833018202824705,0)) (.v (3733725309189341605569092803202,240676449903043649537,1198667506877553400745892173271305372271097189807678839024659809591452312476561083562906931553933869804309878613664696619468164245720295804953183227620003655420528035527503127227474902503459960096564014822646634554126250433153)))) (.b (.b (.v (3481185012266907224853019123714,3481146326050379242726735634433,0)) (.v (3793190972166496807175837742723,1224758833172526515048470531247577041227905551785985,1374412049905281))) (.v (3753540170031727250788239828995,4179355804175407329484432662529,4278347777)))) (.b (.b (.b (.v (4030831673872786908112186785667,1790029424902145,16257)) (.v (3035564188139754400871587525890,239235234247792082945,347242567312490190560554607806919937))) (.v (148155970331729080066,242981589218876375041,12033))) (.b (.b (.v (218196400338446352387,218194148504272797697,0)) (.v (2792891181554683818205495307010,4132355330583484796365220045983815957904858473999325493065847049300098022726347378490230847061265897267515412097236993,495155220538248730730325258895302536323895521247873520172046166839954489455936037957161128350486226733177548585950406388481))) (.v (219637567598224670723,219635315781230854145,0)))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def geometry : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 0) (.v 25036292)) (.b (.v 54660545) (.v 52823380))) (.b (.b (.v 68161049) (.v 87819692)) (.b (.v 95161705) (.v 30278908)))) (.b (.b (.b (.v 2754360) (.v 49941733)) (.b (.v 19007112) (.v 81136693))) (.b (.b (.v 4327136) (.v 93719693)) (.v 36439600)))) (.b (.b (.b (.b (.v 92670633) (.v 61342268)) (.b (.v 7602924) (.v 74451097))) (.b (.b (.v 31590993) (.v 66978276)) (.v 69993108))) (.b (.b (.b (.v 84149104) (.v 91621661)) (.b (.v 46795213) (.v 4981088))) (.b (.b (.v 94374437) (.v 39061701)) (.v 35522933))))) (.b (.b (.b (.b (.b (.v 73403533) (.v 36311653)) (.b (.v 59249429) (.v 94897008))) (.b (.b (.v 76155957) (.v 97649608)) (.b (.v 89133757) (.v 75891480)))) (.b (.b (.b (.v 107480404) (.v 61868801)) (.b (.v 84018340) (.v 73142665))) (.b (.b (.v 85853436) (.v 91359913)) (.v 72223577)))) (.b (.b (.b (.b (.v 66193605) (.v 97910872)) (.b (.v 46137608) (.v 64228889))) (.b (.b (.v 69341093) (.v 0)) (.v 34996400))) (.b (.b (.b (.v 43254156) (.v 1849)) (.b (.v 83625961) (.v 55186725))) (.b (.b (.v 17434689) (.v 12457341)) (.v 5633)))))) (.b (.b (.b (.b (.b (.b (.v 41687101) (.v 19399008)) (.b (.v 90573085) (.v 52953264))) (.b (.b (.v 103287157) (.v 51118344)) (.b (.v 27527365) (.v 71041112)))) (.b (.b (.b (.v 42730132) (.v 36968113)) (.b (.v 59900388) (.v 16385937))) (.b (.b (.v 44696124) (.v 82970601)) (.v 90702220)))) (.b (.b (.b (.b (.v 66325865) (.v 62260476)) (.b (.v 92931500) (.v 108006233))) (.b (.b (.v 55444996) (.v 38143140)) (.v 106825044))) (.b (.b (.b (.v 30934576) (.v 50596829)) (.b (.v 86121213) (.v 56362016))) (.b (.b (.v 104336613) (.v 65012856)) (.v 97782837))))) (.b (.b (.b (.b (.b (.v 29755369) (.v 19793632)) (.b (.v 1849) (.v 100666685))) (.b (.b (.v 17303441) (.v 62526669)) (.b (.v 1705784) (.v 80088293)))) (.b (.b (.b (.v 15732469) (.v 50335169)) (.b (.v 0) (.v 11666948))) (.b (.b (.v 80609368) (.v 64884073)) (.v 96210457)))) (.b (.b (.b (.b (.v 5768312) (.v 49677080)) (.b (.v 58987021) (.v 53610869))) (.b (.b (.v 104596512) (.v 51644877)) (.v 27660725))) (.b (.b (.b (.v 43387737) (.v 10093292)) (.b (.v 69470889) (.v 73011329))) (.b (.b (.v 45353729) (.v 109970068)) (.v 84281937))))))) (.b (.b (.b (.b (.b (.b (.b (.v 57151397) (.v 0)) (.b (.v 95682736) (.v 55971265))) (.b (.b (.v 31199053) (.v 4722201)) (.b (.v 15990872) (.v 68291945)))) (.b (.b (.b (.v 16648257) (.v 657208)) (.b (.v 29099921) (.v 65148109))) (.b (.b (.v 17827817) (.v 55055653)) (.v 1849)))) (.b (.b (.b (.b (.v 105252092) (.v 37751465)) (.b (.v 76417881) (.v 15467244))) (.b (.b (.v 27002020) (.v 39324241)) (.v 89393921))) (.b (.b (.b (.v 31853533) (.v 102630256)) (.b (.v 34083429) (.v 40634829))) (.b (.b (.v 13501560) (.v 28443416)) (.v 60690957))))) (.b (.b (.b (.b (.b (.v 99485408) (.v 104074381)) (.b (.v 67765808) (.v 28576733))) (.b (.b (.v 43910792) (.v 102894645)) (.b (.v 34610005) (.v 22545528)))) (.b (.b (.b (.v 85593537) (.v 50201940)) (.b (.v 24118788) (.v 87032996))) (.b (.b (.v 57937257) (.v 64095484)) (.v 48498092)))) (.b (.b (.b (.b (.v 81789720) (.v 74188997)) (.b (.v 89917813) (.v 53477640))) (.b (.b (.v 44435917) (.v 20447584)) (.v 60164381))) (.b (.b (.b (.v 22807276) (.v 38666636)) (.b (.v 47055420) (.v 41027561))) (.b (.b (.v 86377108) (.v 52561985)) (.v 37224932)))))) (.b (.b (.b (.b (.b (.b (.v 73270304) (.v 72354253)) (.b (.v 27267509) (.v 65407261))) (.b (.b (.v 105907144) (.v 84543861)) (.b (.v 71961125) (.v 79694021)))) (.b (.b (.b (.v 92801793) (.v 68682388)) (.b (.v 72092241) (.v 28708905))) (.b (.b (.v 58722985) (.v 70386236)) (.v 8782572)))) (.b (.b (.b (.b (.v 3741) (.v 36703593)) (.b (.v 12062233) (.v 80741804))) (.b (.b (.v 0) (.v 10487300)) (.v 61214145))) (.b (.b (.b (.v 1849) (.v 55840061)) (.b (.v 59508448) (.v 40766605))) (.b (.b (.v 1312568) (.v 52301029)) (.v 102368904))))) (.b (.b (.b (.b (.b (.v 92406332) (.v 16127577)) (.b (.v 33161612) (.v 1849))) (.b (.b (.v 58327524) (.v 110495633)) (.b (.v 78252097) (.v 11801981)))) (.b (.b (.b (.v 98175261) (.v 79167664)) (.b (.v 78381408) (.v 0))) (.b (.b (.v 69863621) (.v 110755928)) (.v 61604104)))) (.b (.b (.b (.b (.v 70782181) (.v 69604029)) (.b (.v 27400869) (.v 39977928))) (.b (.b (.v 104467597) (.v 51774496)) (.v 47975389))) (.b (.b (.b (.v 43517356) (.v 86772569)) (.b (.v 94504188) (.v 26745113))) (.b (.b (.v 32638292) (.v 70519553)) (.v 36045988)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 74711216) (.v 60955697)) (.b (.v 0) (.v 74585161))) (.b (.b (.v 104857688) (.v 50990441)) (.b (.v 18877977) (.v 54003116)))) (.b (.b (.b (.v 105121681) (.v 62785160)) (.b (.v 1849) (.v 81267941))) (.b (.b (.v 1849) (.v 38536752)) (.v 12191456)))) (.b (.b (.b (.b (.v 95947609) (.v 62128876)) (.b (.v 99224233) (.v 91095612))) (.b (.b (.v 57547121) (.v 72745620)) (.v 47581777))) (.b (.b (.b (.v 71304224) (.v 109709773)) (.b (.v 60294000) (.v 100403485))) (.b (.b (.v 97387464) (.v 63444965)) (.v 35652376))))) (.b (.b (.b (.b (.b (.v 55315773) (.v 72616925)) (.b (.v 86510733) (.v 95028256))) (.b (.b (.v 88345829) (.v 10224760)) (.b (.v 60558389) (.v 108528584)))) (.b (.b (.b (.v 5899780) (.v 72485809)) (.b (.v 100795732) (.v 99617537))) (.b (.b (.v 85984684) (.v 70650713)) (.v 27792193)))) (.b (.b (.b (.b (.v 42338677) (.v 107348232)) (.b (.v 83757253) (.v 99876952))) (.b (.b (.v 69208349) (.v 16256757)) (.v 8651104))) (.b (.b (.b (.v 57282689) (.v 50857961)) (.b (.v 78512524) (.v 1849))) (.b (.b (.v 27136041) (.v 20973457)) (.v 48891969)))))) (.b (.b (.b (.b (.b (.b (.v 56099696) (.v 66849053)) (.b (.v 71829965) (.v 65540005))) (.b (.b (.v 82314008) (.v 74059773)) (.b (.v 59771253) (.v 90439944)))) (.b (.b (.b (.v 92541321) (.v 61735396)) (.b (.v 33820889) (.v 21104705))) (.b (.b (.v 71438641) (.v 85066124)) (.v 100008508)))) (.b (.b (.b (.b (.v 4197913) (.v 36574193)) (.b (.v 34475369) (.v 107742460))) (.b (.b (.v 18091457) (.v 63050649)) (.v 14157316))) (.b (.b (.b (.v 54531365) (.v 102239373)) (.b (.v 59377200) (.v 29625309))) (.b (.b (.v 88213128) (.v 40242229)) (.v 75238629))))) (.b (.b (.b (.b (.b (.v 92276889) (.v 1849)) (.b (.v 33032169) (.v 4851424))) (.b (.b (.v 44042305) (.v 3802936)) (.b (.v 110364561) (.v 54265480)))) (.b (.b (.b (.v 6029664) (.v 0)) (.b (.v 18743472) (.v 81006017))) (.b (.b (.v 44826888) (.v 64622105)) (.v 29229144)))) (.b (.b (.b (.b (.v 56495157) (.v 49808328)) (.b (.v 23987320) (.v 41419544))) (.b (.b (.v 76942301) (.v 39715696)) (.v 101057568))) (.b (.b (.b (.v 32376060) (.v 79039145)) (.b (.v 47188825) (.v 22151916))) (.b (.b (.v 33948836) (.v 95423057)) (.v 98962177))))))) (.b (.b (.b (.b (.b (.b (.b (.v 57018653) (.v 84672688)) (.b (.v 7340384) (.v 0))) (.b (.b (.v 71567557) (.v 3741)) (.b (.v 18350344) (.v 68423193)))) (.b (.b (.b (.v 31461417) (.v 89786257)) (.b (.v 60033089) (.v 2361144))) (.b (.b (.v 108398745) (.v 1849)) (.v 78776297)))) (.b (.b (.b (.b (.v 73532844) (.v 49548121)) (.b (.v 76809468) (.v 85723817))) (.b (.b (.v 74843476) (.v 38013697)) (.v 101845937))) (.b (.b (.b (.v 30674061) (.v 77071392)) (.b (.v 34212829) (.v 73925488))) (.b (.b (.v 107613237) (.v 63570888)) (.v 9045112))))) (.b (.b (.b (.b (.b (.v 1849) (.v 89654832)) (.b (.v 67897056) (.v 63966349))) (.b (.b (.v 11933053) (.v 87952613)) (.b (.v 54789768) (.v 79825973)))) (.b (.b (.b (.v 0) (.v 85333065)) (.b (.v 96079297) (.v 101320020))) (.b (.b (.v 58068505) (.v 38802417)) (.v 55710881)))) (.b (.b (.b (.b (.v 30147528) (.v 108661109)) (.b (.v 33555224) (.v 82839749))) (.b (.b (.v 103547760) (.v 28317581)) (.v 68553165))) (.b (.b (.b (.v 26876185) (.v 37487164)) (.b (.v 80351537) (.v 41157004))) (.b (.b (.v 45222481) (.v 95814116)) (.v 49021588)))))) (.b (.b (.b (.b (.b (.b (.v 30804957) (.v 61997936)) (.b (.v 45483040) (.v 39458877))) (.b (.b (.v 23069816) (.v 73794328)) (.b (.v 47449032) (.v 105384309)))) (.b (.b (.b (.v 75760804) (.v 28052049)) (.b (.v 109447937) (.v 53740180))) (.b (.b (.v 32119241) (.v 25953004)) (.v 105515689)))) (.b (.b (.b (.b (.v 30015752) (.v 54926473)) (.b (.v 18219096) (.v 53349737))) (.b (.b (.v 44302512) (.v 85462465)) (.v 0))) (.b (.b (.b (.v 77858793) (.v 96863968)) (.b (.v 1849) (.v 40896048))) (.b (.b (.v 15861649) (.v 52430472)) (.v 3409720))))) (.b (.b (.b (.b (.b (.v 12845804) (.v 27918732)) (.b (.v 58855553) (.v 21497833))) (.b (.b (.v 31330521) (.v 51382337)) (.v 95551972))) (.b (.b (.b (.v 75368909) (.v 14811488)) (.b (.v 35260701) (.v 83099824))) (.b (.b (.v 87165301) (.v 38932301)) (.v 36833477)))) (.b (.b (.b (.b (.v 56628429) (.v 101583925)) (.b (.v 46271717) (.v 11535480))) (.b (.b (.v 44566064) (.v 93588445)) (.v 48106637))) (.b (.b (.b (.v 68029801) (.v 28185409)) (.b (.v 106169772) (.v 53873497))) (.b (.b (.v 7210500) (.v 52692132)) (.v 60822425))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 16515160) (.v 60951913)) (.b (.v 54664329) (.v 74581420))) (.b (.b (.v 0) (.v 25691652)) (.b (.v 86642113) (.v 87426388)))) (.b (.b (.b (.v 1849) (.v 64751152)) (.b (.v 94111456) (.v 81140477))) (.b (.b (.v 2885432) (.v 92015845)) (.v 48236168)))) (.b (.b (.b (.b (.v 98700033) (.v 49414804)) (.b (.v 89524817) (.v 41288164))) (.b (.b (.v 57543337) (.v 51511868)) (.v 24380140))) (.b (.b (.b (.v 43123656) (.v 77465973)) (.b (.v 70124312) (.v 81922245))) (.b (.b (.v 33686384) (.v 63441181)) (.v 35526717))))) (.b (.b (.b (.b (.b (.v 42208485) (.v 9307256)) (.b (.v 34343989) (.v 94900749))) (.b (.b (.v 43781261) (.v 104727584)) (.b (.v 35916765) (.v 109577072)))) (.b (.b (.b (.v 103810476) (.v 50072409)) (.b (.v 103679228) (.v 41814697))) (.b (.b (.v 85857177) (.v 52038401)) (.v 27788452)))) (.b (.b (.b (.b (.v 82053405) (.v 106954928)) (.b (.v 13762912) (.v 0))) (.b (.b (.v 32901317) (.v 16253016)) (.v 35000141))) (.b (.b (.b (.v 57278948) (.v 29362065)) (.b (.v 46925889) (.v 919352))) (.b (.b (.v 27132300) (.v 1849)) (.v 19662825)))))) (.b (.b (.b (.b (.b (.b (.v 54395672) (.v 81397957)) (.b (.v 103418229) (.v 65536264))) (.b (.b (.v 109840845) (.v 74056032)) (.b (.v 27531149) (.v 82706608)))) (.b (.b (.b (.v 92537580) (.v 37093772)) (.b (.v 33817148) (.v 16389721))) (.b (.b (.v 71434900) (.v 79431745)) (.v 98304484)))) (.b (.b (.b (.b (.v 97521089) (.v 36570452)) (.b (.v 92935241) (.v 79955108))) (.b (.b (.v 55448737) (.v 63046908)) (.v 47842732))) (.b (.b (.b (.v 54527624) (.v 101452853)) (.b (.v 86248677) (.v 56365757))) (.b (.b (.v 96339504) (.v 65016597)) (.v 97127565))))) (.b (.b (.b (.b (.b (.v 41945153) (.v 1836856)) (.b (.v 106039185) (.v 21759624))) (.b (.b (.v 77727721) (.v 62654176)) (.b (.v 1849) (.v 30410288)))) (.b (.b (.b (.v 29884680) (.v 12324377)) (.b (.v 3741) (.v 96472425))) (.b (.b (.v 78643376) (.v 64490945)) (.v 0)))) (.b (.b (.b (.b (.v 42601437) (.v 84411248)) (.b (.v 88081440) (.v 72878541))) (.b (.b (.v 6816888) (.v 63834661)) (.v 60425160))) (.b (.b (.b (.v 57805745) (.v 37620305)) (.b (.v 94636801) (.v 82444948))) (.b (.b (.v 71699289) (.v 11141868)) (.v 98568873))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30542021) (.v 109314136)) (.b (.v 103022856) (.v 96996889))) (.b (.b (.v 6422880) (.v 0)) (.b (.v 15994613) (.v 56888769)))) (.b (.b (.b (.v 31457676) (.v 1849)) (.b (.v 46401513) (.v 64358112))) (.b (.b (.v 109185089) (.v 2230072)) (.v 19138449)))) (.b (.b (.b (.b (.v 105645396) (.v 77204225)) (.b (.v 45745316) (.v 69732945))) (.b (.b (.v 27005761) (.v 63703721)) (.v 47713113))) (.b (.b (.b (.v 57674805) (.v 93979592)) (.b (.v 8127608) (.v 65930008))) (.b (.b (.v 76549085) (.v 28447157)) (.v 66585632))))) (.b (.b (.b (.b (.b (.v 1849) (.v 98045157)) (.b (.v 59639432) (.v 28580517))) (.b (.b (.v 11929312) (.v 98438285)) (.b (.v 34735664) (.v 66063325)))) (.b (.b (.b (.v 17042969) (.v 85329324)) (.b (.v 46533993) (.v 101188860))) (.b (.b (.v 57941041) (.v 38798676)) (.v 55707140)))) (.b (.b (.b (.b (.v 69075824) (.v 90966301)) (.b (.v 93456845) (.v 21234016))) (.b (.b (.v 88736536) (.v 28313797)) (.v 60168165))) (.b (.b (.b (.v 26872401) (.v 63177188)) (.b (.v 80347796) (.v 41031345))) (.b (.b (.v 23593708) (.v 89260428)) (.v 92144188)))))) (.b (.b (.b (.b (.b (.b (.v 22021240) (.v 37356312)) (.b (.v 58590152) (.v 39455093))) (.b (.b (.v 75629600) (.v 51251661)) (.b (.v 35783536) (.v 106301725)))) (.b (.b (.b (.v 42863449) (.v 25297644)) (.b (.v 98831017) (.v 65274428))) (.b (.b (.v 32115457) (.v 84804244)) (.v 94243409)))) (.b (.b (.b (.b (.v 16908464) (.v 54922689)) (.b (.v 0) (.v 26478084))) (.b (.b (.v 28967000) (.v 95292777)) (.v 67636761))) (.b (.b (.b (.v 99747729) (.v 20842120)) (.b (.v 3278648) (.v 40770389))) (.b (.b (.v 1849) (.v 71173680)) (.v 4589280))))) (.b (.b (.b (.b (.b (.v 42074772) (.v 19269697)) (.b (.v 58851812) (.v 5633))) (.b (.b (.v 31326780) (.v 107218921)) (.v 90833292))) (.b (.b (.b (.v 102500725) (.v 50462984)) (.b (.v 78385149) (.v 104988760))) (.b (.b (.v 83888413) (.v 38928560)) (.v 61607845)))) (.b (.b (.b (.b (.v 56624688) (.v 37882845)) (.b (.v 74976397) (.v 39981669))) (.b (.b (.v 76025061) (.v 15074424)) (.v 97258549))) (.b (.b (.b (.v 13108740) (.v 28181668)) (.b (.v 110232916) (.v 65669889))) (.b (.b (.v 32642033) (.v 87296857)) (.v 60818684)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 57147656) (.v 61083161)) (.b (.v 103153752) (.v 40373609))) (.b (.b (.v 31195312) (.v 89001409)) (.b (.v 0) (.v 12584452)))) (.b (.b (.b (.v 77989865) (.v 67372768)) (.b (.v 1849) (.v 65144368))) (.b (.b (.v 5633) (.v 55051912)) (.v 12195197)))) (.b (.b (.b (.b (.v 76285092) (.v 62132617)) (.b (.v 99355393) (.v 91226772))) (.b (.b (.v 90311513) (.v 72749361)) (.v 77335209))) (.b (.b (.b (.v 71307965) (.v 73663256)) (.b (.v 34079688) (.v 96733557))) (.b (.b (.v 45089824) (.v 68815309)) (.v 60687216))))) (.b (.b (.b (.b (.b (.v 17172104) (.v 83364917)) (.b (.v 45616357) (.v 26346616))) (.b (.b (.v 32507440) (.v 102763485)) (.b (.v 34606221) (.v 41550880)))) (.b (.b (.b (.v 90049897) (.v 38274300)) (.b (.v 76678572) (.v 94767961))) (.b (.b (.v 23463428) (.v 39847076)) (.v 75105620)))) (.b (.b (.b (.b (.v 42469837) (.v 9699680)) (.b (.v 93325597) (.v 67109040))) (.b (.b (.v 91490677) (.v 20185352)) (.v 35129541))) (.b (.b (.b (.v 87556756) (.v 63309889)) (.b (.v 66716132) (.v 106563473))) (.b (.b (.v 58458684) (.v 79562729)) (.v 81660057)))))) (.b (.b (.b (.b (.b (.b (.v 56103437) (.v 49285493)) (.b (.v 27263768) (.v 40503493))) (.b (.b (.v 103940976) (.v 39192861)) (.b (.v 47319501) (.v 12714336)))) (.b (.b (.b (.v 31722153) (.v 61739137)) (.b (.v 7865068) (.v 28705164))) (.b (.b (.v 33426001) (.v 85197284)) (.v 108790420)))) (.b (.b (.b (.b (.v 0) (.v 9569796)) (.b (.v 46009793) (.v 100926804))) (.b (.b (.v 108269081) (.v 77596076)) (.v 67505513))) (.b (.b (.b (.v 1181496) (.v 50728165)) (.b (.v 59380941) (.v 56233013))) (.b (.b (.v 17958624) (.v 80874637)) (.v 48760368))))) (.b (.b (.b (.b (.b (.v 31064548) (.v 16123793)) (.b (.v 33035953) (.v 3934008))) (.b (.b (.v 78905740) (.v 1849)) (.b (.v 81528809) (.v 11798240)))) (.b (.b (.b (.v 106694853) (.v 20054104)) (.b (.v 46661896) (.v 21630489))) (.b (.b (.v 17564000) (.v 0)) (.v 48627888)))) (.b (.b (.b (.b (.v 56498941) (.v 69600288)) (.b (.v 27397085) (.v 65799024))) (.b (.b (.v 105778229) (.v 88605640)) (.v 24642680))) (.b (.b (.b (.v 91882836) (.v 79042929)) (.b (.v 88868004) (.v 26741329))) (.b (.b (.v 59114748) (.v 104204969)) (.v 99093337))))))) (.b (.b (.b (.b (.b (.b (.b (.v 41683317) (.v 49152264)) (.b (.v 80480453) (.v 29491288))) (.b (.b (.v 110102813) (.v 20578480)) (.b (.v 18612576) (.v 0)))) (.b (.b (.b (.v 68944444) (.v 36964329)) (.b (.v 34865548) (.v 1849))) (.b (.b (.v 33292772) (.v 106432401)) (.v 48367681)))) (.b (.b (.b (.b (.v 22283780) (.v 90178724)) (.b (.v 45876564) (.v 108137217))) (.b (.b (.v 44172716) (.v 38017481)) (.v 36177148))) (.b (.b (.b (.v 30677845) (.v 25429112)) (.b (.v 86117429) (.v 82183112))) (.b (.b (.v 108924045) (.v 52167712)) (.v 91753437))))) (.b (.b (.b (.b (.b (.v 28837777) (.v 82577032)) (.b (.v 395064) (.v 53087461))) (.b (.b (.v 1849) (.v 62522928)) (.b (.v 54793509) (.v 54135949)))) (.b (.b (.b (.v 15728728) (.v 38407529)) (.b (.v 4460057) (.v 96601516))) (.b (.b (.v 0) (.v 10880516)) (.v 19926465)))) (.b (.b (.b (.b (.v 30151269) (.v 70257101)) (.b (.v 58983280) (.v 67242269))) (.b (.b (.v 107086792) (.v 62916981)) (.v 27656984))) (.b (.b (.b (.v 57412353) (.v 37490905)) (.b (.v 35392081) (.v 73007588))) (.b (.b (.v 87689897) (.v 100139580)) (.v 14418668)))))) (.b (.b (.b (.b (.b (.b (.v 30808741) (.v 36307912)) (.b (.v 59245688) (.v 39584536))) (.b (.b (.v 43650013) (.v 88474480)) (.b (.v 89130016) (.v 100534733)))) (.b (.b (.b (.v 101975292) (.v 28055833)) (.b (.v 110627673) (.v 73138924))) (.b (.b (.v 32244900) (.v 51907153)) (.v 102107905)))) (.b (.b (.b (.b (.v 22937952) (.v 0)) (.b (.v 78119088) (.v 74321345))) (.b (.b (.v 69337352) (.v 20712985)) (.v 84934744))) (.b (.b (.b (.v 31983681) (.v 1849)) (.b (.v 109053841) (.v 55182984))) (.b (.b (.v 15865433) (.v 12453600)) (.v 1849))))) (.b (.b (.b (.b (.b (.v 75500113) (.v 27922473)) (.b (.v 66454164) (.v 53217345))) (.b (.b (.v 6685420) (.v 79298956)) (.v 93061692))) (.b (.b (.b (.v 42992408) (.v 100272325)) (.b (.v 93194613) (.v 83230984))) (.b (.b (.v 44960205) (.v 11010400)) (.v 61475101)))) (.b (.b (.b (.b (.v 56755936) (.v 101715085)) (.b (.v 55577917) (.v 40111069))) (.b (.b (.v 107873928) (.v 93850677)) (.v 80219365))) (.b (.b (.b (.v 58199489) (.v 62391636)) (.b (.v 8259076) (.v 86903729))) (.b (.b (.v 32771433) (.v 83494140)) (.v 70911404)))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 1849) (.v 60950064)) (.b (.v 54662437) (.v 52825229))) (.b (.b (.v 263992) (.v 87821541)) (.b (.v 86640264) (.v 30280757)))) (.b (.b (.b (.v 0) (.v 14681604)) (.b (.v 19008961) (.v 81138585))) (.b (.b (.v 4328985) (.v 92013996)) (.v 36441449)))) (.b (.b (.b (.b (.v 98698184) (.v 61344117)) (.b (.v 89522968) (.v 74452989))) (.b (.b (.v 57541488) (.v 66980125)) (.v 69994957))) (.b (.b (.b (.v 84150953) (.v 77464124)) (.b (.v 13894380) (.v 81920396))) (.b (.b (.v 94376329) (.v 63439332)) (.v 35524825))))) (.b (.b (.b (.b (.b (.v 42206636) (.v 36313545)) (.b (.v 34342140) (.v 94898857))) (.b (.b (.v 43779412) (.v 97651457)) (.b (.v 35914916) (.v 75893329)))) (.b (.b (.b (.v 107482253) (.v 50070560)) (.b (.v 84020189) (.v 41812848))) (.b (.b (.v 85855285) (.v 52036552)) (.v 24773752)))) (.b (.b (.b (.b (.v 82051556) (.v 97912721)) (.b (.v 46139457) (.v 4065080))) (.b (.b (.v 32899468) (.v 1849)) (.v 34998249))) (.b (.b (.b (.v 43256005) (.v 29360216)) (.b (.v 46924040) (.v 55188617))) (.b (.b (.v 17695072) (.v 0)) (.v 19660976)))))) (.b (.b (.b (.b (.b (.b (.v 5112556) (.v 81396108)) (.b (.v 103416380) (.v 52955113))) (.b (.b (.v 109838996) (.v 51120193)) (.b (.v 27529257) (.v 71042961)))) (.b (.b (.b (.v 42731981) (.v 9830752)) (.b (.v 59902237) (.v 16387829))) (.b (.b (.v 44697973) (.v 79429896)) (.v 90704069)))) (.b (.b (.b (.b (.v 97519240) (.v 62262325)) (.b (.v 92933349) (.v 11404408))) (.b (.b (.v 55446845) (.v 38144989)) (.v 106826893))) (.b (.b (.b (.v 30936425) (.v 101451004)) (.b (.v 86246828) (.v 56363865))) (.b (.b (.v 7079428) (.v 65014705)) (.v 97125716))))) (.b (.b (.b (.b (.b (.v 41943304) (.v 19795481)) (.b (.v 106037336) (.v 100668577))) (.b (.b (.v 77725872) (.v 62528561)) (.b (.v 0) (.v 80090185)))) (.b (.b (.b (.v 15734361) (.v 12322528)) (.b (.v 1849) (.v 96470576))) (.b (.b (.v 80611217) (.v 64489096)) (.v 1849)))) (.b (.b (.b (.b (.v 42599588) (.v 49678929)) (.b (.v 58988913) (.v 72876692))) (.b (.b (.v 104598361) (.v 63832812)) (.v 27662617))) (.b (.b (.b (.v 57803896) (.v 37618456)) (.b (.v 94634952) (.v 73013221))) (.b (.b (.v 71697440) (.v 109971917)) (.v 98567024))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30540172) (.v 1849)) (.b (.v 95684585) (.v 96995040))) (.b (.b (.v 31200945) (.v 3671864)) (.b (.v 15992721) (.v 56886920)))) (.b (.b (.b (.v 16777568) (.v 0)) (.b (.v 46399664) (.v 65150001))) (.b (.b (.v 109183240) (.v 55057545)) (.v 19136600)))) (.b (.b (.b (.b (.v 105253941) (.v 77202376)) (.b (.v 23856248) (.v 69731096))) (.b (.b (.v 27003869) (.v 63701872)) (.v 47711264))) (.b (.b (.b (.v 57672956) (.v 102632105)) (.b (.v 34085321) (.v 21889772))) (.b (.b (.v 76547236) (.v 28445265)) (.v 60692849))))) (.b (.b (.b (.b (.b (.v 99487257) (.v 98043308)) (.b (.v 67767657) (.v 28578625))) (.b (.b (.v 43912641) (.v 98436436)) (.b (.v 8390148) (.v 66061476)))) (.b (.b (.b (.v 17041120) (.v 50203789)) (.b (.v 46532144) (.v 87034845))) (.b (.b (.v 57939149) (.v 64097333)) (.v 48499941)))) (.b (.b (.b (.b (.v 81791569) (.v 90964452)) (.b (.v 93454996) (.v 53479489))) (.b (.b (.v 13370092) (.v 28311948)) (.v 60166273))) (.b (.b (.b (.v 26870552) (.v 38668485)) (.b (.v 47057269) (.v 41029453))) (.b (.b (.v 86378957) (.v 15335776)) (.v 37226781)))))) (.b (.b (.b (.b (.b (.b (.v 73272153) (.v 72356145)) (.b (.v 27269401) (.v 39453244))) (.b (.b (.v 105908993) (.v 51249812)) (.b (.v 71963017) (.v 106299876)))) (.b (.b (.b (.v 42861600) (.v 68684237)) (.b (.v 98829168) (.v 28710797))) (.b (.b (.v 32113608) (.v 70388085)) (.v 94241560)))) (.b (.b (.b (.b (.v 5633) (.v 54920840)) (.b (.v 12064125) (.v 80743653))) (.b (.b (.v 1849) (.v 95290928)) (.v 67634912))) (.b (.b (.b (.v 99745880) (.v 55841953)) (.b (.v 59510297) (.v 40768497))) (.b (.b (.v 0) (.v 15205892)) (.v 102370753))))) (.b (.b (.b (.b (.b (.v 92408181) (.v 19267848)) (.b (.v 33163461) (.v 3741))) (.b (.b (.v 58329373) (.v 107217072)) (.v 8520032))) (.b (.b (.b (.v 102498876) (.v 79169513)) (.b (.v 78383257) (.v 1849))) (.b (.b (.v 83886564) (.v 110757777)) (.v 61605953)))) (.b (.b (.b (.b (.v 22414852) (.v 37880996)) (.b (.v 74974548) (.v 39979777))) (.b (.b (.v 76023212) (.v 51776345)) (.v 97256700))) (.b (.b (.b (.v 43519205) (.v 25560184)) (.b (.v 94506037) (.v 65668040))) (.b (.b (.v 32640141) (.v 87295008)) (.v 36047837)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 74713065) (.v 61081312)) (.b (.v 1849) (.v 40371760))) (.b (.b (.v 104859537) (.v 88999560)) (.b (.v 1574712) (.v 54004965)))) (.b (.b (.b (.v 77988016) (.v 62787009)) (.b (.v 0) (.v 26609156))) (.b (.b (.v 3741) (.v 38538601)) (.v 12193305)))) (.b (.b (.b (.b (.v 5506168) (.v 62130725)) (.b (.v 99353544) (.v 91097461))) (.b (.b (.v 90309664) (.v 72747469)) (.v 77333360))) (.b (.b (.b (.v 71306073) (.v 9962220)) (.b (.v 60295849) (.v 96731708))) (.b (.b (.v 97389313) (.v 68813460)) (.v 35654225))))) (.b (.b (.b (.b (.b (.v 55317665) (.v 83363068)) (.b (.v 45614508) (.v 95030105))) (.b (.b (.v 88347721) (.v 102761636)) (.b (.v 34604372) (.v 108530433)))) (.b (.b (.b (.v 90048048) (.v 72487701)) (.b (.v 100797581) (.v 94766112))) (.b (.b (.v 85986533) (.v 70652605)) (.v 27794085)))) (.b (.b (.b (.b (.v 42467988) (.v 107350081)) (.b (.v 93323748) (.v 99878801))) (.b (.b (.v 91488828) (.v 16258649)) (.v 35127692))) (.b (.b (.b (.v 57284581) (.v 63308040)) (.b (.v 78514373) (.v 106561624))) (.b (.b (.v 27137933) (.v 79560880)) (.v 81658208)))))) (.b (.b (.b (.b (.b (.b (.v 56101545) (.v 49283644)) (.b (.v 23724780) (.v 40501644))) (.b (.b (.v 82315857) (.v 39191012)) (.b (.v 47317652) (.v 90441793)))) (.b (.b (.b (.v 31720304) (.v 61737245)) (.b (.v 33822781) (.v 21365088))) (.b (.b (.v 33424152) (.v 85067973)) (.v 100010357)))) (.b (.b (.b (.b (.v 2623288) (.v 36576085)) (.b (.v 46007944) (.v 107744309))) (.b (.b (.v 108267232) (.v 63052541)) (.v 67503664))) (.b (.b (.b (.v 54533257) (.v 50726316)) (.b (.v 59379049) (.v 56231164))) (.b (.b (.v 88214977) (.v 80872788)) (.v 24905220))))) (.b (.b (.b (.b (.b (.v 92278781) (.v 16121944)) (.b (.v 33034061) (.v 4853273))) (.b (.b (.v 13238624) (.v 0)) (.b (.v 81526960) (.v 54267329)))) (.b (.b (.b (.v 106693004) (.v 1849)) (.b (.v 18745321) (.v 21628640))) (.b (.b (.v 44828737) (.v 788280)) (.v 29230993)))) (.b (.b (.b (.b (.v 56497049) (.v 49810177)) (.b (.v 27395236) (.v 41421393))) (.b (.b (.v 105776380) (.v 39717545)) (.v 101059417))) (.b (.b (.b (.v 32377909) (.v 79041037)) (.b (.v 14025848) (.v 26739480))) (.b (.b (.v 33950685) (.v 104203120)) (.v 99091488))))))) (.b (.b (.b (.b (.b (.b (.b (.v 41681468) (.v 84674537)) (.b (.v 80478604) (.v 1849))) (.b (.b (.v 110100964) (.v 5633)) (.b (.v 18352193) (.v 132920)))) (.b (.b (.b (.v 31463309) (.v 36962480)) (.b (.v 60034981) (.v 0))) (.b (.b (.v 108400637) (.v 106430552)) (.v 48365832)))) (.b (.b (.b (.b (.v 73534693) (.v 14550136)) (.b (.v 76811317) (.v 108135368))) (.b (.b (.v 74845325) (.v 38015589)) (.v 101847829))) (.b (.b (.b (.v 30675953) (.v 77073241)) (.b (.v 86115580) (.v 73927337))) (.b (.b (.v 108922196) (.v 63572737)) (.v 91751588))))) (.b (.b (.b (.b (.b (.v 28835928) (.v 89656681)) (.b (.v 67898905) (.v 53085612))) (.b (.b (.v 0) (.v 25822724)) (.b (.v 54791617) (.v 54134100)))) (.b (.b (.b (.v 1849) (.v 38405680)) (.b (.v 4458208) (.v 101321869))) (.b (.b (.v 3016504) (.v 38804309)) (.v 19924616)))) (.b (.b (.b (.b (.v 30149377) (.v 70255252)) (.b (.v 33557073) (.v 67240420))) (.b (.b (.v 103549609) (.v 62915132)) (.v 24511212))) (.b (.b (.b (.v 57410504) (.v 37489013)) (.b (.v 35390232) (.v 41158853))) (.b (.b (.v 87688048) (.v 95815965)) (.v 49023437)))))) (.b (.b (.b (.b (.b (.b (.v 30806849) (.v 61999785)) (.b (.v 45484889) (.v 11272940))) (.b (.b (.v 43648164) (.v 73796177)) (.b (.v 47450881) (.v 100532884)))) (.b (.b (.b (.v 75762653) (.v 28053941)) (.b (.v 110625824) (.v 53742029))) (.b (.b (.v 6947960) (.v 51905304)) (.v 102106056)))) (.b (.b (.b (.b (.v 30017601) (.v 1967928)) (.b (.v 18220945) (.v 74319496))) (.b (.b (.v 44304361) (.v 20711136)) (.v 1849))) (.b (.b (.b (.v 31981832) (.v 96865817)) (.b (.v 109051992) (.v 40897897))) (.b (.b (.v 15863541) (.v 52432321)) (.v 0))))) (.b (.b (.b (.b (.b (.v 75498264) (.v 27920581)) (.b (.v 58857445) (.v 53215496))) (.b (.b (.v 31332413) (.v 20316512)) (.v 95553821))) (.b (.b (.b (.v 22676204) (.v 100270476)) (.b (.v 93192764) (.v 83101673))) (.b (.b (.v 44958356) (.v 38934193)) (.v 61473252)))) (.b (.b (.b (.b (.v 56630321) (.v 101713236)) (.b (.v 55576068) (.v 40109220))) (.b (.b (.v 44567913) (.v 93848828)) (.v 80217516))) (.b (.b (.b (.v 58197640) (.v 28187301)) (.b (.v 106171621) (.v 86901880))) (.b (.b (.v 32769584) (.v 52693981)) (.v 60824317))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 16517009) (.v 60953805)) (.b (.v 1443640) (.v 74583269))) (.b (.b (.v 1849) (.v 50988592)) (.b (.v 18876128) (.v 87428237)))) (.b (.b (.b (.v 105119832) (.v 64753001)) (.b (.v 94113305) (.v 81266092))) (.b (.b (.v 0) (.v 10618372)) (.v 48238017)))) (.b (.b (.b (.b (.v 95945760) (.v 49416653)) (.b (.v 99222384) (.v 41290013))) (.b (.b (.v 57545229) (.v 51513717)) (.v 47579928))) (.b (.b (.b (.v 43125505) (.v 109707924)) (.b (.v 70126161) (.v 100401636))) (.b (.b (.v 33688233) (.v 63443073)) (.v 8913644))))) (.b (.b (.b (.b (.b (.v 55313924) (.v 72615076)) (.b (.v 86508884) (.v 94902641))) (.b (.b (.v 88343980) (.v 104729433)) (.b (.v 60556540) (.v 109578921)))) (.b (.b (.b (.v 103812325) (.v 72483960)) (.b (.v 103681077) (.v 99615688))) (.b (.b (.v 85859069) (.v 70648864)) (.v 27790301)))) (.b (.b (.b (.b (.v 42336828) (.v 106956777)) (.b (.v 83755404) (.v 1849))) (.b (.b (.v 69206500) (.v 16254865)) (.v 35002033))) (.b (.b (.b (.v 57280797) (.v 50856112)) (.b (.v 18481504) (.v 0))) (.b (.b (.v 27134149) (.v 20971608)) (.v 48890120)))))) (.b (.b (.b (.b (.b (.b (.v 54397521) (.v 66847204)) (.b (.v 71828116) (.v 65538113))) (.b (.b (.v 6554348) (.v 74057881)) (.b (.v 59769404) (.v 82708457)))) (.b (.b (.b (.v 92539429) (.v 37095621)) (.b (.v 33818997) (.v 21102856))) (.b (.b (.v 71436749) (.v 10748256)) (.v 98306333)))) (.b (.b (.b (.b (.v 4196064) (.v 36572301)) (.b (.v 34473520) (.v 79956957))) (.b (.b (.v 18089608) (.v 63048757)) (.v 47844581))) (.b (.b (.b (.v 54529473) (.v 102237524)) (.b (.v 24249860) (.v 29623460))) (.b (.b (.v 96341353) (.v 40240380)) (.v 75236780))))) (.b (.b (.b (.b (.b (.v 92275040) (.v 0)) (.b (.v 33030320) (.v 21761473))) (.b (.b (.v 44040456) (.v 62656025)) (.b (.v 110362712) (.v 30412137)))) (.b (.b (.b (.v 29886529) (.v 12326269)) (.b (.v 5633) (.v 81004168))) (.b (.b (.v 78645225) (.v 64620256)) (.v 1849)))) (.b (.b (.b (.b (.v 56493308) (.v 84413097)) (.b (.v 88083289) (.v 72880433))) (.b (.b (.v 76940452) (.v 63836553)) (.v 60427009))) (.b (.b (.b (.v 57807637) (.v 79037296)) (.b (.v 47186976) (.v 82446797))) (.b (.b (.v 71701181) (.v 95421208)) (.v 98960328))))))) (.b (.b (.b (.b (.b (.b (.b (.v 57016804) (.v 109315985)) (.b (.v 103024705) (.v 1849))) (.b (.b (.v 71565708) (.v 1849)) (.b (.v 15996505) (.v 68421344)))) (.b (.b (.b (.v 31459525) (.v 89784408)) (.b (.v 60031240) (.v 64359961))) (.b (.b (.v 108396896) (.v 0)) (.v 78774448)))) (.b (.b (.b (.b (.v 105647245) (.v 49546272)) (.b (.v 45747165) (.v 85721968))) (.b (.b (.v 27007653) (.v 38011848)) (.v 101844088))) (.b (.b (.b (.v 30672212) (.v 93981441)) (.b (.v 34210980) (.v 65931857))) (.b (.b (.v 107611388) (.v 28449049)) (.v 66587481))))) (.b (.b (.b (.b (.b (.v 0) (.v 9438724)) (.b (.v 59641281) (.v 63964500))) (.b (.b (.v 11931161) (.v 87950764)) (.b (.v 34737513) (.v 79824124)))) (.b (.b (.b (.v 1050424) (.v 85331173)) (.b (.v 96077448) (.v 101190709))) (.b (.b (.v 58066656) (.v 38800525)) (.v 55708989)))) (.b (.b (.b (.b (.v 69077673) (.v 108659260)) (.b (.v 7733996) (.v 82837900))) (.b (.b (.v 88738385) (.v 28315689)) (.v 68551316))) (.b (.b (.b (.v 26874293) (.v 63179037)) (.b (.v 80349645) (.v 5374304))) (.b (.b (.v 45220632) (.v 89262277)) (.v 92146037)))))) (.b (.b (.b (.b (.b (.b (.v 30803108) (.v 37358161)) (.b (.v 58592001) (.v 39456985))) (.b (.b (.v 75631449) (.v 14942956)) (.b (.v 35785385) (.v 105382460)))) (.b (.b (.b (.v 12977272) (.v 28050200)) (.b (.v 109446088) (.v 65276277))) (.b (.b (.v 32117349) (.v 84806093)) (.v 105513840)))) (.b (.b (.b (.b (.v 16910313) (.v 54924581)) (.b (.v 1849) (.v 53347888))) (.b (.b (.v 28968849) (.v 85460616)) (.v 526136))) (.b (.b (.b (.v 77856944) (.v 20843969)) (.b (.v 0) (.v 5244420))) (.b (.b (.v 15859800) (.v 71175529)) (.v 4591129))))) (.b (.b (.b (.b (.b (.v 42076621) (.v 19530080)) (.b (.v 58853661) (.v 21495984))) (.b (.b (.v 31328629) (.v 51380488)) (.v 90835141))) (.b (.b (.b (.v 75367060) (.v 50464833)) (.b (.v 35258852) (.v 104990609))) (.b (.b (.v 87163452) (.v 38930409)) (.v 36831628)))) (.b (.b (.b (.b (.v 56626537) (.v 101582076)) (.b (.v 46269868) (.v 39983561))) (.b (.b (.v 23332356) (.v 93586596)) (.v 48104788))) (.b (.b (.b (.v 68027952) (.v 28183517)) (.b (.v 110234765) (.v 53871648))) (.b (.b (.v 32643925) (.v 26215544)) (.v 60820533)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 57149505) (.v 3540792)) (.b (.v 103155601) (.v 55969416))) (.b (.b (.v 31197161) (.v 4720352)) (.b (.v 1849) (.v 68290096)))) (.b (.b (.b (.v 16646408) (.v 67374617)) (.b (.v 29098072) (.v 65146217))) (.b (.b (.v 17825968) (.v 55053761)) (.v 0)))) (.b (.b (.b (.b (.v 76286941) (.v 37749616)) (.b (.v 76416032) (.v 91228621))) (.b (.b (.v 23200888) (.v 39322392)) (.v 89392072))) (.b (.b (.b (.v 31851684) (.v 73665105)) (.b (.v 34081537) (.v 40632980))) (.b (.b (.v 45091673) (.v 26084076)) (.v 60689065))))) (.b (.b (.b (.b (.b (.v 17173953) (.v 104072532)) (.b (.v 13633028) (.v 28574884))) (.b (.b (.v 32509289) (.v 102892796)) (.b (.v 34608113) (.v 41552729)))) (.b (.b (.b (.v 85591688) (.v 38276149)) (.b (.v 76680421) (.v 15598712))) (.b (.b (.v 57935408) (.v 39848925)) (.v 75107469)))) (.b (.b (.b (.b (.v 42471729) (.v 74187148)) (.b (.v 89915964) (.v 67110889))) (.b (.b (.v 44434068) (.v 20187201)) (.v 60162532))) (.b (.b (.b (.v 87558605) (.v 63311781)) (.b (.v 66717981) (.v 41025712))) (.b (.b (.v 58460533) (.v 52560136)) (.v 81661949)))))) (.b (.b (.b (.b (.b (.b (.v 56105329) (.v 72352404)) (.b (.v 27265617) (.v 65405412))) (.b (.b (.v 103942825) (.v 84542012)) (.b (.v 71959276) (.v 79692172)))) (.b (.b (.b (.v 92799944) (.v 61741029)) (.b (.v 72090392) (.v 28707013))) (.b (.b (.v 58721136) (.v 85199133)) (.v 108792269)))) (.b (.b (.b (.b (.v 1849) (.v 36701744)) (.b (.v 12060384) (.v 100928653))) (.b (.b (.v 1849) (.v 77597925)) (.v 61212296))) (.b (.b (.b (.v 0) (.v 55838212)) (.b (.v 59382833) (.v 40764756))) (.b (.b (.v 17960473) (.v 52299180)) (.v 48762217))))) (.b (.b (.b (.b (.b (.v 31066397) (.v 16125685)) (.b (.v 7471456) (.v 0))) (.b (.b (.v 78907589) (.v 110493784)) (.b (.v 78250248) (.v 11800089)))) (.b (.b (.b (.v 98173412) (.v 20055953)) (.b (.v 46663745) (.v 2492216))) (.b (.b (.v 69861772) (.v 1849)) (.v 48629737)))) (.b (.b (.b (.b (.v 70780332) (.v 69602137)) (.b (.v 27398977) (.v 65800873))) (.b (.b (.v 104465748) (.v 88607489)) (.v 47973540))) (.b (.b (.b (.v 91884685) (.v 86770720)) (.b (.v 88869853) (.v 26743221))) (.b (.b (.v 59116597) (.v 70517704)) (.v 9176184))))))) (.b (.b (.b (.b (.b (.b (.b (.v 41685209) (.v 49154113)) (.b (.v 90571236) (.v 29493137))) (.b (.b (.v 103285308) (.v 20580329)) (.b (.v 27525516) (.v 1849)))) (.b (.b (.b (.v 68946293) (.v 36966221)) (.b (.v 34867397) (.v 16384088))) (.b (.b (.v 33294621) (.v 82968752)) (.v 14287200)))) (.b (.b (.b (.b (.v 66324016) (.v 90180573)) (.b (.v 45878413) (.v 108004384))) (.b (.b (.v 44174565) (.v 10355832)) (.v 36178997))) (.b (.b (.b (.v 6161924) (.v 50594980)) (.b (.v 86119321) (.v 82184961))) (.b (.b (.v 104334764) (.v 52169561)) (.v 97780988))))) (.b (.b (.b (.b (.b (.v 29753520) (.v 82578881)) (.b (.v 0) (.v 100664836))) (.b (.b (.v 17301592) (.v 62524777)) (.b (.v 54795401) (.v 80086444)))) (.b (.b (.b (.v 15730577) (.v 50333320)) (.b (.v 3147576) (.v 96603365))) (.b (.b (.v 1849) (.v 64882224)) (.v 96208608)))) (.b (.b (.b (.b (.v 30153161) (.v 25166572)) (.b (.v 58985129) (.v 53609020))) (.b (.b (.v 107088641) (.v 51643028)) (.v 27658833))) (.b (.b (.b (.v 43385888) (.v 37492797)) (.b (.v 69469040) (.v 73009437))) (.b (.b (.v 45351880) (.v 100141429)) (.v 84280088)))))) (.b (.b (.b (.b (.b (.b (.v 73401684) (.v 36309761)) (.b (.v 59247537) (.v 39586385))) (.b (.b (.v 76154108) (.v 88476329)) (.b (.v 89131865) (.v 5636844)))) (.b (.b (.b (.v 101977141) (.v 61866952)) (.b (.v 7996536) (.v 73140773))) (.b (.b (.v 32246749) (.v 91358064)) (.v 72221728)))) (.b (.b (.b (.b (.v 66191756) (.v 1849)) (.b (.v 78120937) (.v 64227040))) (.b (.b (.v 69339201) (.v 2099000)) (.v 84936593))) (.b (.b (.b (.v 6291808) (.v 0)) (.b (.v 83624112) (.v 55184833))) (.b (.b (.v 17432840) (.v 12455449)) (.v 3741))))) (.b (.b (.b (.b (.b (.v 92668784) (.v 27924365)) (.b (.v 66456013) (.v 74449248))) (.b (.b (.v 31589144) (.v 79300805)) (.v 93063541))) (.b (.b (.b (.v 42994257) (.v 91619812)) (.b (.v 46793364) (.v 83232833))) (.b (.b (.v 94372588) (.v 39059852)) (.v 35521084)))) (.b (.b (.b (.b (.v 56757785) (.v 49939884)) (.b (.v 55579809) (.v 81134844))) (.b (.b (.v 107875777) (.v 93717844)) (.v 80221257))) (.b (.b (.b (.v 68159200) (.v 62393485)) (.b (.v 95159856) (.v 86905621))) (.b (.b (.v 54658696) (.v 83495989)) (.v 70913253)))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def metadata : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 177933) (.v 7267949)) (.b (.v 2372034) (.v 2093732))) (.b (.b (.v 897114) (.v 4178592)) (.v 4773050))) (.b (.b (.b (.v 3371833) (.v 971034)) (.b (.v 53306) (.v 602505))) (.b (.b (.v 4611226) (.v 1269816)) (.v 2343482)))) (.b (.b (.b (.b (.v 1397120) (.v 1454482)) (.b (.v 5219449) (.v 6821562))) (.b (.b (.v 6710931) (.v 1749460)) (.v 1925631))) (.b (.b (.b (.v 390934) (.v 481067)) (.v 2425467)) (.b (.b (.v 6878734) (.v 5748398)) (.v 5588306))))) (.b (.b (.b (.b (.b (.v 6165898) (.v 1417566)) (.b (.v 3781402) (.v 3245351))) (.b (.b (.v 3150464) (.v 2056909)) (.v 6006247))) (.b (.b (.b (.v 5772675) (.v 1065265)) (.v 1192270)) (.b (.b (.v 3121781) (.v 3289848)) (.v 4031489)))) (.b (.b (.b (.b (.v 1081610) (.v 7524428)) (.b (.v 6600312) (.v 6107502))) (.b (.b (.v 1145159) (.v 1659205)) (.v 340094))) (.b (.b (.b (.v 5498044) (.v 935617)) (.v 3539853)) (.b (.b (.v 1130815) (.v 1704001)) (.v 6674054)))))) (.b (.b (.b (.b (.b (.b (.v 1233110) (.v 1046279)) (.b (.v 3142442) (.v 3957579))) (.b (.b (.v 2453974) (.v 5662100)) (.v 5338434))) (.b (.b (.b (.v 4539478) (.v 2593446)) (.b (.v 618690) (.v 4477690))) (.b (.b (.v 6196774) (.v 3039849)) (.v 3216016)))) (.b (.b (.b (.b (.v 214763) (.v 4699299)) (.b (.v 5821882) (.v 3457585))) (.b (.b (.v 251636) (.v 239082)) (.v 3855274))) (.b (.b (.b (.v 3031650) (.v 6829525)) (.v 3056405)) (.b (.b (.v 565257) (.v 6980896)) (.v 6460840))))) (.b (.b (.b (.b (.b (.v 3347162) (.v 5690776)) (.b (.v 4441019) (.v 6562070))) (.b (.b (.v 5469366) (.v 1638843)) (.v 6571631))) (.b (.b (.b (.v 7005872) (.v 4420491)) (.v 1823211)) (.b (.b (.v 6608328) (.v 5346108)) (.v 4838428)))) (.b (.b (.b (.b (.v 2314807) (.v 6850050)) (.b (.v 7055079) (.v 6489677))) (.b (.b (.v 2730707) (.v 6423967)) (.v 1536241))) (.b (.b (.b (.v 1761755) (.v 5997967)) (.v 4289602)) (.b (.b (.v 1880568) (.v 192729)) (.v 925791))))))) (.b (.b (.b (.b (.b (.b (.b (.v 5108872) (.v 3510824)) (.b (.v 2753227) (.v 7210668))) (.b (.b (.v 1778143) (.v 5301527)) (.v 5068035))) (.b (.b (.b (.v 3974092) (.v 999711)) (.b (.v 286833) (.v 1483971))) (.b (.b (.v 5254445) (.v 2085456)) (.v 2798292)))) (.b (.b (.b (.b (.v 6329908) (.v 3076887)) (.b (.v 5432493) (.v 3281819))) (.b (.b (.v 7562933) (.v 2019690)) (.v 7034590))) (.b (.b (.b (.v 1798453) (.v 3576554)) (.v 2695871)) (.b (.b (.v 200796) (.v 2929617)) (.v 5903820))))) (.b (.b (.b (.b (.b (.v 880768) (.v 2335159)) (.b (.v 4133918) (.v 2892305))) (.b (.b (.v 4287547) (.v 2249473)) (.v 6301229))) (.b (.b (.b (.v 6227442) (.v 2474807)) (.v 1462672)) (.b (.b (.v 4985916) (.v 6805028)) (.v 4449213)))) (.b (.b (.b (.b (.v 1683869) (.v 6042898)) (.b (.v 6907413) (.v 1204683))) (.b (.b (.v 2083349) (.v 4088634)) (.v 757986))) (.b (.b (.b (.v 6731241) (.v 7071474)) (.v 3900387)) (.b (.b (.v 1491353) (.v 2679363)) (.v 7137017)))))) (.b (.b (.b (.b (.b (.b (.v 3699504) (.v 6378949)) (.b (.v 3392187) (.v 2491352))) (.b (.b (.v 3019491) (.v 516263)) (.v 5727649))) (.b (.b (.b (.v 5170416) (.v 5207113)) (.b (.v 979229) (.v 4904376))) (.b (.b (.v 1499369) (.v 7357642)) (.v 3437426)))) (.b (.b (.b (.b (.v 663716) (.v 7276270)) (.b (.v 6211097) (.v 4867813))) (.b (.b (.v 766141) (.v 5293195)) (.v 120533))) (.b (.b (.b (.v 4264847) (.v 3531793)) (.v 3298130)) (.b (.b (.v 749622) (.v 397495)) (.v 6487475))))) (.b (.b (.b (.b (.b (.v 5813556) (.v 4727806)) (.b (.v 4830234) (.v 7487863))) (.b (.b (.v 5829902) (.v 2327021)) (.v 7350061))) (.b (.b (.b (.v 4051844) (.v 5653822)) (.v 2212426)) (.b (.b (.v 1945946) (.v 3326635)) (.v 5264686)))) (.b (.b (.b (.b (.v 2740895) (.v 3650470)) (.b (.v 7321382) (.v 787563))) (.b (.b (.v 3668897) (.v 1016054)) (.v 1806648))) (.b (.b (.b (.v 6694543) (.v 6813182)) (.v 4531327)) (.b (.b (.v 2150968) (.v 4097213)) (.v 3568358)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 2642478) (.v 4744021)) (.b (.v 2576884) (.v 3670900))) (.b (.b (.v 684070) (.v 4817903)) (.v 4891861))) (.b (.b (.b (.v 3761048) (.v 1324832)) (.b (.v 229475) (.v 5923483))) (.b (.b (.v 4934905) (.v 1859647)) (.v 2585078)))) (.b (.b (.b (.b (.v 3863514) (.v 1843697)) (.b (.v 5395792) (.v 2613320))) (.b (.b (.v 6811285) (.v 5543198)) (.v 4392025))) (.b (.b (.b (.v 1167515) (.v 509743)) (.v 2601641)) (.b (.b (.v 184367) (.v 3482844)) (.v 5117157))))) (.b (.b (.b (.b (.b (.v 7399095) (.v 5227638)) (.b (.v 3986424) (.v 7434758))) (.b (.b (.v 4244537) (.v 2548200)) (.v 6116864))) (.b (.b (.b (.v 5948846) (.v 1425541)) (.v 1286503)) (.b (.b (.v 4141934) (.v 640677)) (.v 3679063)))) (.b (.b (.b (.b (.v 1294654) (.v 5895452)) (.b (.v 6637011) (.v 5059684))) (.b (.b (.v 1468838) (.v 1257999)) (.v 573451))) (.b (.b (.b (.v 6276474) (.v 6923982)) (.v 3716022)) (.b (.b (.v 1343687) (.v 1471475)) (.v 6915607)))))) (.b (.b (.b (.b (.b (.b (.v 2466307) (.v 3912555)) (.b (.v 3355488) (.v 7156637))) (.b (.b (.v 3002972) (.v 5440682)) (.v 5551480))) (.b (.b (.b (.v 4781201) (.v 2945395)) (.b (.v 803055) (.v 5784887))) (.b (.b (.v 6520453) (.v 5580159)) (.v 3400551)))) (.b (.b (.b (.b (.v 427807) (.v 5506372)) (.b (.v 5858581) (.v 2049817))) (.b (.b (.v 206969) (.v 3789377)) (.v 6321671))) (.b (.b (.b (.v 3633909) (.v 5932671)) (.v 3232579)) (.b (.b (.v 655387) (.v 6894688)) (.v 6682250))))) (.b (.b (.b (.b (.b (.v 4580359) (.v 5719459)) (.b (.v 4617362) (.v 4515317))) (.b (.b (.v 5485885) (.v 489218)) (.v 7145211))) (.b (.b (.b (.v 1585450) (.v 4310259)) (.v 2036252)) (.b (.b (.v 7452310) (.v 5322220)) (.v 5051472)))) (.b (.b (.b (.b (.v 2527851) (.v 1184076)) (.b (.v 7091778) (.v 7459211))) (.b (.b (.v 3349357) (.v 6579391)) (.v 1573291))) (.b (.b (.b (.v 4228149) (.v 7247550)) (.v 4465776)) (.b (.b (.v 1974625) (.v 1622932)) (.v 2175550))))))) (.b (.b (.b (.b (.b (.b (.b (.v 1762) (.v 2277627)) (.b (.v 2966099) (.v 6857851))) (.b (.b (.v 1763809) (.v 6395290)) (.v 5162265))) (.b (.b (.b (.v 4326434) (.v 2204231)) (.b (.v 442521) (.v 5359088))) (.b (.b (.v 5873095) (.v 4113085)) (.v 2445866)))) (.b (.b (.b (.b (.v 61457) (.v 3613599)) (.b (.v 5674216) (.v 815477))) (.b (.b (.v 75465) (.v 4560133)) (.v 1388880))) (.b (.b (.b (.v 2400712) (.v 1593776)) (.v 2872040)) (.b (.b (.v 296704) (.v 2408900)) (.v 6255985))))) (.b (.b (.b (.b (.b (.v 2113965) (.v 3584706)) (.b (.v 4346962) (.v 1872546))) (.b (.b (.v 4920368) (.v 7517949)) (.v 6477403))) (.b (.b (.b (.v 6616657) (.v 3187428)) (.v 1647037)) (.b (.b (.v 5764346) (.v 4715865)) (.v 4633748)))) (.b (.b (.b (.b (.v 2073084) (.v 7202397)) (.b (.v 6989527) (.v 6414718))) (.b (.b (.v 2407028) (.v 4970052)) (.v 1147201))) (.b (.b (.b (.v 7509671) (.v 6526738)) (.v 4076558)) (.b (.b (.v 1528052) (.v 1028136)) (.v 83658)))))) (.b (.b (.b (.b (.b (.b (.v 4932701) (.v 962666)) (.b (.v 3744703) (.v 5412040))) (.b (.b (.v 3363508) (.v 823712)) (.v 5940695))) (.b (.b (.b (.v 5559631) (.v 5330113)) (.v 1036584)) (.b (.b (.v 2519522) (.v 5735321)) (.v 3965894)))) (.b (.b (.b (.b (.v 839887) (.v 7456792)) (.b (.v 6247796) (.v 5534544))) (.b (.b (.v 917598) (.v 2101413)) (.v 303219))) (.b (.b (.b (.v 5043277) (.v 3892197)) (.v 3474299)) (.b (.b (.v 1102138) (.v 5199145)) (.v 6497711))))) (.b (.b (.b (.b (.b (.v 7046753) (.v 7386586)) (.b (.v 5006577) (.v 7181602))) (.b (.b (.v 5616858) (.v 5961003)) (.v 7471122))) (.b (.b (.b (.v 6518238) (.v 6886885)) (.v 2269781)) (.b (.b (.v 4412340) (.v 3334610)) (.v 4912260)))) (.b (.b (.b (.b (.v 3130110) (.v 581819)) (.b (.v 7480993) (.v 1094093))) (.b (.b (.v 3992576) (.v 3920874)) (.v 2028058))) (.b (.b (.b (.v 544903) (.v 3195491)) (.v 4707496)) (.b (.b (.v 2187669) (.v 6555421)) (.v 6034752))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 1409281) (.v 5225606)) (.b (.v 2511506) (.v 7333462))) (.b (.b (.v 1220777) (.v 1315008)) (.v 4854991))) (.b (.b (.b (.v 3548004) (.v 1331356)) (.b (.v 135201) (.v 1696778))) (.b (.b (.v 5031118) (.v 434322)) (.v 2380398)))) (.b (.b (.b (.b (.v 2630317) (.v 1630475)) (.b (.v 5367115) (.v 7106691))) (.b (.b (.v 6719082) (.v 1741091)) (.v 3158828))) (.b (.b (.b (.v 778300) (.v 7341650)) (.v 2482825)) (.b (.b (.v 112339) (.v 7231173)) (.v 5682410))))) (.b (.b (.b (.b (.b (.v 7222924) (.v 2900719)) (.b (.v 3810081) (.v 1954314))) (.b (.b (.v 4236169) (.v 3318481)) (.v 6088188))) (.b (.b (.b (.v 5838227) (.v 1241307)) (.v 1249628)) (.b (.b (.v 3752719) (.v 3093233)) (.v 4039685)))) (.b (.b (.b (.b (.v 1118483) (.v 6431942)) (.b (.v 6628989) (.v 2225465))) (.b (.b (.v 1544571) (.v 10004)) (.v 7554825))) (.b (.b (.b (.v 5887259) (.v 368737)) (.v 3658664)) (.b (.b (.v 1138837) (.v 1835673)) (.v 6747802)))))) (.b (.b (.b (.b (.b (.b (.v 2290136) (.v 179979)) (.b (.v 3207822) (.v 2982046))) (.b (.b (.v 1917267) (.v 4957590)) (.v 5522799))) (.b (.b (.b (.v 4605030) (.v 2232908)) (.b (.v 741600) (.v 6767411))) (.b (.b (.v 6653530) (.v 6284667)) (.v 2650763)))) (.b (.b (.b (.b (.v 274501) (.v 4875299)) (.b (.v 5850559) (.v 4301564))) (.b (.b (.v 311374) (.v 3261255)) (.v 5088471))) (.b (.b (.b (.v 3420865) (.v 6125235)) (.v 3085084)) (.b (.b (.v 647371) (.v 4187087)) (.v 6506079))))) (.b (.b (.b (.b (.b (.v 4404188) (.v 6079991)) (.b (.v 4588685) (.v 4662311))) (.b (.b (.v 5477734) (.v 6784505)) (.v 6755996))) (.b (.b (.b (.v 354102) (.v 1962294)) (.v 1851887)) (.b (.b (.v 6997543) (.v 2826760)) (.v 5022788)))) (.b (.b (.b (.b (.v 2351680) (.v 7405572)) (.b (.v 7083756) (.v 6099285))) (.b (.b (.v 3408706) (.v 1982821)) (.v 1565095))) (.b (.b (.b (.v 2994952) (.v 6534844)) (.v 4318283)) (.b (.b (.v 1909245) (.v 18020)) (.v 1212495))))))) (.b (.b (.b (.b (.b (.b (.b (.v 6342069) (.v 2701868)) (.b (.v 2761249) (.v 7259345))) (.b (.b (.v 1786294) (.v 5125132)) (.v 5133584))) (.b (.b (.b (.v 4150263) (.v 1712198)) (.b (.v 413840) (.v 4337937))) (.b (.b (.v 5875100) (.v 2503486)) (.v 2806488)))) (.b (.b (.b (.b (.v 38592) (.v 3252887)) (.b (.v 5608836) (.v 5079114))) (.b (.b (.v 7026226) (.v 3642102)) (.v 155683))) (.b (.b (.b (.v 2011497) (.v 2863629)) (.v 2843361)) (.b (.b (.v 258156) (.v 3494777)) (.v 6071625))))) (.b (.b (.b (.b (.b (.v 1937794) (.v 3224384)) (.b (.v 4199296) (.v 1306988))) (.b (.b (.v 4596705) (.v 5571831)) (.v 6366781))) (.b (.b (.b (.v 6403613) (.v 2835128)) (.v 1610164)) (.b (.b (.v 5375131) (.v 4567807)) (.v 3883960)))) (.b (.b (.b (.b (.v 1896913) (.v 5153895)) (.b (.v 6932167) (.v 7546452))) (.b (.b (.v 2388553) (.v 4428905)) (.v 794861))) (.b (.b (.b (.v 7120456) (.v 4215854)) (.v 3929068)) (.b (.b (.v 1520030) (.v 2937413)) (.v 7304822)))))) (.b (.b (.b (.b (.b (.b (.v 4756530) (.v 405646)) (.b (.v 3597037) (.v 1601721))) (.b (.b (.v 3025678) (.v 628299)) (.v 5912014))) (.b (.b (.b (.v 5383460) (.v 4502341)) (.v 1007905)) (.b (.b (.v 1888584) (.v 1720962)) (.v 3818275)))) (.b (.b (.b (.b (.v 729268) (.v 6776478)) (.b (.v 6239774) (.v 6385845))) (.b (.b (.v 821480) (.v 2167399)) (.v 6960848))) (.b (.b (.b (.v 4654062) (.v 3707701)) (.v 3445623)) (.b (.b (.v 889094) (.v 3736466)) (.v 5977218))))) (.b (.b (.b (.b (.b (.v 6870582) (.v 362256)) (.b (.v 4977900) (.v 498032))) (.b (.b (.v 6153565) (.v 5793024)) (.v 7378740))) (.b (.b (.b (.v 5285041) (.v 4941201)) (.v 2241102)) (.b (.b (.v 3179143) (.v 2974639)) (.v 5272882)))) (.b (.b (.b (.b (.v 2917066) (.v 3826643)) (.b (.v 7442445) (.v 6202262))) (.b (.b (.v 4010965) (.v 7193985)) (.v 1815014))) (.b (.b (.b (.v 536578) (.v 4068063)) (.v 4678817)) (.b (.b (.v 2158990) (.v 6190787)) (.v 4801555)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 3875675) (.v 3963737)) (.b (.v 2724550) (.v 3847850))) (.b (.b (.v 1769775) (.v 5190770)) (.v 4949219))) (.b (.b (.b (.v 3937219) (.v 1360249)) (.b (.v 954469) (.v 4163362))) (.b (.b (.v 5244162) (.v 1175703)) (.v 2769438)))) (.b (.b (.b (.b (.v 5096711) (.v 1991187)) (.b (.v 5403814) (.v 6592283))) (.b (.b (.v 7063099) (.v 6440310)) (.v 5625222))) (.b (.b (.b (.v 1556730) (.v 3466109)) (.v 2667190)) (.b (.b (.v 721074) (.v 4552201)) (.v 5866945))))) (.b (.b (.b (.b (.b (.v 704597) (.v 7128649)) (.b (.v 3994446) (.v 2855183))) (.b (.b (.v 4252688) (.v 2953763)) (.v 6182416))) (.b (.b (.b (.v 6014398) (.v 2298462)) (.v 1368444)) (.b (.b (.v 4354978) (.v 6968864)) (.v 4281408)))) (.b (.b (.b (.b (.v 1507698) (.v 6952652)) (.b (.v 6841861) (.v 991392))) (.b (.b (.v 1999338) (.v 3724176)) (.v 7413766))) (.b (.b (.b (.v 6665689) (.v 2556180)) (.v 3834838)) (.b (.b (.v 1433821) (.v 4125685)) (.v 6350354)))))) (.b (.b (.b (.b (.b (.b (.v 3523333) (.v 5145752)) (.b (.v 3384165) (.v 3069139))) (.b (.b (.v 3011340) (.v 5449051)) (.v 5698973))) (.b (.b (.b (.v 4994245) (.v 4846796)) (.b (.v 831736) (.v 377501))) (.b (.b (.v 268021) (.v 6137213)) (.v 3429060)))) (.b (.b (.b (.b (.v 450672) (.v 6739569)) (.b (.v 6063431) (.v 2438541))) (.b (.b (.v 464680) (.v 5801004)) (.v 90132))) (.b (.b (.b (.v 4023124) (.v 7370371)) (.v 3269449)) (.b (.b (.v 676048) (.v 4207657)) (.v 6145457))))) (.b (.b (.b (.b (.b (.v 5637385) (.v 852087)) (.b (.v 4625384) (.v 6025679))) (.b (.b (.v 5549416) (.v 1446118)) (.v 7173892))) (.b (.b (.b (.v 2818647) (.v 4764856)) (.v 2064933)) (.b (.b (.v 712749) (.v 7495747)) (.v 5235966)))) (.b (.b (.b (.b (.v 2704022) (.v 2417273)) (.b (.v 7296628) (.v 6313764))) (.b (.b (.v 3621750) (.v 4522957)) (.v 860413))) (.b (.b (.b (.v 5461346) (.v 4170789)) (.v 4494452)) (.b (.b (.v 2122291) (.v 4810222)) (.v 3797962))))))) (.b (.b (.b (.b (.b (.b (.b (.v 1056939) (.v 1439999)) (.b (.v 3113765) (.v 3949693))) (.b (.b (.v 2130311) (.v 4059998)) (.v 5309755))) (.b (.b (.b (.v 4363307) (.v 2564553)) (.b (.v 590014) (.v 4690189))) (.b (.b (.v 6264315) (.v 2687589)) (.v 3048211)))) (.b (.b (.b (.b (.v 149211) (.v 4273175)) (.b (.v 5756330) (.v 2539800))) (.b (.b (.v 98330) (.v 3560222)) (.v 2622077))) (.b (.b (.b (.v 2789927) (.v 6469208)) (.v 2908915)) (.b (.b (.v 501554) (.v 7532625)) (.v 6293035))))) (.b (.b (.b (.b (.b (.v 3170991) (.v 4457581)) (.b (.v 4375639) (.v 3604642))) (.b (.b (.v 4383661) (.v 7165608)) (.v 6542952))) (.b (.b (.b (.v 6792828) (.v 2658738)) (.v 1675718)) (.b (.b (.v 6219113) (.v 6051315)) (.v 4670623)))) (.b (.b (.b (.b (.v 2138636) (.v 6358591)) (.b (.v 7018204) (.v 5183055))) (.b (.b (.v 2777768) (.v 7134790)) (.v 1351881))) (.b (.b (.b (.v 528558) (.v 6174315)) (.v 4105237)) (.b (.b (.v 1732902) (.v 7313059)) (.v 472873)))))) (.b (.b (.b (.b (.b (.b (.v 5989727) (.v 1278307)) (.b (.v 3773380) (.v 5711141))) (.b (.b (.v 3687171) (.v 2261412)) (.v 5969372))) (.b (.b (.b (.v 5596504) (.v 5420374)) (.v 1073459)) (.b (.b (.v 2732566) (.v 1667519)) (.v 4002810)))) (.b (.b (.b (.b (.v 905439) (.v 127007)) (.b (.v 6452646) (.v 7283810))) (.b (.b (.v 1155356) (.v 4793422)) (.v 331898))) (.b (.b (.b (.v 5256321) (.v 221288)) (.v 3502978)) (.b (.b (.v 1110154) (.v 4486129)) (.v 6645200))))) (.b (.b (.b (.b (.b (.v 163923) (.v 610500)) (.b (.v 5014599) (.v 4882692))) (.b (.b (.v 6702563) (.v 3105394)) (.v 692434))) (.b (.b (.b (.v 325382) (.v 7423767)) (.v 2306656)) (.b (.b (.v 5645537) (.v 870065)) (.v 5514605)))) (.b (.b (.b (.b (.v 3306281) (.v 942141)) (.b (.v 24625) (.v 2716381))) (.b (.b (.v 4641903) (.v 45107)) (.v 2195863))) (.b (.b (.b (.v 553097) (.v 2879929)) (.v 4736175)) (.b (.b (.v 2364012) (.v 6944303)) (.v 7239270))))))))))
def initial (i : Nat) := (U1CertificateTable.get certificate i).1
def upper (i : Nat) := (U1CertificateTable.get certificate i).2.1
def refs (i : Nat) := (U1CertificateTable.get certificate i).2.2
def treeN (k u : Nat) := (U1CertificateTable.get geometry (k*43+u))%131072
def coordN (k u : Nat) := (U1CertificateTable.get geometry (k*43+u))/131072
def columnsN (i : Nat) : Nat × Nat :=
  let co := (U1CertificateTable.get metadata i)%2048
  (co/43,co%43)
def origin (i : Nat) := (U1CertificateTable.get metadata i)/2048
def I (i : Nat) := integers 845 (initial i)
def A (i : Nat) := naturalTwo 845 (initial i)
def U (i : Nat) := unpack 845 (upper i)
def R (i : Nat) := unpack 845 (refs i)
def nodeCheck (i : Nat) := U1NaturalGeometry.treeCheck (r:=43) PN QN treeN (i/43) (i%43) &&
  U1NaturalGeometry.coordinateCheck (r:=43) 845 treeN coordN columnsN (i/43) (i%43)
def sourceCheck (i : Nat) := U1NaturalGeometry.sourceCheck (r:=43) PN QN coordN origin I i
def modCheck (i : Nat) := U1NaturalCertificateTwo.checkRow 845 i A U R &&
  (I i).all (fun e => decide (e.1 < 845))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node0 : U1CertificateChunks.check nodeCheck 1849 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node1 : U1CertificateChunks.check nodeCheck 1849 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node2 : U1CertificateChunks.check nodeCheck 1849 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node3 : U1CertificateChunks.check nodeCheck 1849 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node4 : U1CertificateChunks.check nodeCheck 1849 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node5 : U1CertificateChunks.check nodeCheck 1849 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node6 : U1CertificateChunks.check nodeCheck 1849 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node7 : U1CertificateChunks.check nodeCheck 1849 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node8 : U1CertificateChunks.check nodeCheck 1849 64 8=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node9 : U1CertificateChunks.check nodeCheck 1849 64 9=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node10 : U1CertificateChunks.check nodeCheck 1849 64 10=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node11 : U1CertificateChunks.check nodeCheck 1849 64 11=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node12 : U1CertificateChunks.check nodeCheck 1849 64 12=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node13 : U1CertificateChunks.check nodeCheck 1849 64 13=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node14 : U1CertificateChunks.check nodeCheck 1849 64 14=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node15 : U1CertificateChunks.check nodeCheck 1849 64 15=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node16 : U1CertificateChunks.check nodeCheck 1849 64 16=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node17 : U1CertificateChunks.check nodeCheck 1849 64 17=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node18 : U1CertificateChunks.check nodeCheck 1849 64 18=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node19 : U1CertificateChunks.check nodeCheck 1849 64 19=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node20 : U1CertificateChunks.check nodeCheck 1849 64 20=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node21 : U1CertificateChunks.check nodeCheck 1849 64 21=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node22 : U1CertificateChunks.check nodeCheck 1849 64 22=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node23 : U1CertificateChunks.check nodeCheck 1849 64 23=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node24 : U1CertificateChunks.check nodeCheck 1849 64 24=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node25 : U1CertificateChunks.check nodeCheck 1849 64 25=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node26 : U1CertificateChunks.check nodeCheck 1849 64 26=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node27 : U1CertificateChunks.check nodeCheck 1849 64 27=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node28 : U1CertificateChunks.check nodeCheck 1849 64 28=true := by
  decide +kernel
lemma nodeChecked : ∀ j : Fin 29, U1CertificateChunks.check nodeCheck 1849 64 j.val=true := by
  intro j
  fin_cases j
  · exact Node0
  · exact Node1
  · exact Node2
  · exact Node3
  · exact Node4
  · exact Node5
  · exact Node6
  · exact Node7
  · exact Node8
  · exact Node9
  · exact Node10
  · exact Node11
  · exact Node12
  · exact Node13
  · exact Node14
  · exact Node15
  · exact Node16
  · exact Node17
  · exact Node18
  · exact Node19
  · exact Node20
  · exact Node21
  · exact Node22
  · exact Node23
  · exact Node24
  · exact Node25
  · exact Node26
  · exact Node27
  · exact Node28
lemma nodeValid : ∀ i < 1849, nodeCheck i=true :=
  U1CertificateChunks.sound nodeCheck 1849 64 (by decide) nodeChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source0 : U1CertificateChunks.check sourceCheck 845 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source1 : U1CertificateChunks.check sourceCheck 845 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source2 : U1CertificateChunks.check sourceCheck 845 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source3 : U1CertificateChunks.check sourceCheck 845 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source4 : U1CertificateChunks.check sourceCheck 845 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source5 : U1CertificateChunks.check sourceCheck 845 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source6 : U1CertificateChunks.check sourceCheck 845 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source7 : U1CertificateChunks.check sourceCheck 845 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source8 : U1CertificateChunks.check sourceCheck 845 64 8=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source9 : U1CertificateChunks.check sourceCheck 845 64 9=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source10 : U1CertificateChunks.check sourceCheck 845 64 10=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source11 : U1CertificateChunks.check sourceCheck 845 64 11=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source12 : U1CertificateChunks.check sourceCheck 845 64 12=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source13 : U1CertificateChunks.check sourceCheck 845 64 13=true := by
  decide +kernel
lemma sourceChecked : ∀ j : Fin 14, U1CertificateChunks.check sourceCheck 845 64 j.val=true := by
  intro j
  fin_cases j
  · exact Source0
  · exact Source1
  · exact Source2
  · exact Source3
  · exact Source4
  · exact Source5
  · exact Source6
  · exact Source7
  · exact Source8
  · exact Source9
  · exact Source10
  · exact Source11
  · exact Source12
  · exact Source13
lemma sourceValid : ∀ i < 845, sourceCheck i=true :=
  U1CertificateChunks.sound sourceCheck 845 64 (by decide) sourceChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod0 : U1CertificateChunks.check modCheck 845 16 0=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod1 : U1CertificateChunks.check modCheck 845 16 1=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod2 : U1CertificateChunks.check modCheck 845 16 2=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod3 : U1CertificateChunks.check modCheck 845 16 3=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod4 : U1CertificateChunks.check modCheck 845 16 4=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod5 : U1CertificateChunks.check modCheck 845 16 5=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod6 : U1CertificateChunks.check modCheck 845 16 6=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod7 : U1CertificateChunks.check modCheck 845 16 7=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod8 : U1CertificateChunks.check modCheck 845 16 8=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod9 : U1CertificateChunks.check modCheck 845 16 9=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod10 : U1CertificateChunks.check modCheck 845 16 10=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod11 : U1CertificateChunks.check modCheck 845 16 11=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod12 : U1CertificateChunks.check modCheck 845 16 12=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod13 : U1CertificateChunks.check modCheck 845 16 13=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod14 : U1CertificateChunks.check modCheck 845 16 14=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod15 : U1CertificateChunks.check modCheck 845 16 15=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod16 : U1CertificateChunks.check modCheck 845 16 16=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod17 : U1CertificateChunks.check modCheck 845 16 17=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod18 : U1CertificateChunks.check modCheck 845 16 18=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod19 : U1CertificateChunks.check modCheck 845 16 19=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod20 : U1CertificateChunks.check modCheck 845 16 20=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod21 : U1CertificateChunks.check modCheck 845 16 21=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod22 : U1CertificateChunks.check modCheck 845 16 22=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod23 : U1CertificateChunks.check modCheck 845 16 23=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod24 : U1CertificateChunks.check modCheck 845 16 24=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod25 : U1CertificateChunks.check modCheck 845 16 25=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod26 : U1CertificateChunks.check modCheck 845 16 26=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod27 : U1CertificateChunks.check modCheck 845 16 27=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod28 : U1CertificateChunks.check modCheck 845 16 28=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod29 : U1CertificateChunks.check modCheck 845 16 29=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod30 : U1CertificateChunks.check modCheck 845 16 30=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod31 : U1CertificateChunks.check modCheck 845 16 31=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod32 : U1CertificateChunks.check modCheck 845 16 32=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod33 : U1CertificateChunks.check modCheck 845 16 33=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod34 : U1CertificateChunks.check modCheck 845 16 34=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod35 : U1CertificateChunks.check modCheck 845 16 35=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod36 : U1CertificateChunks.check modCheck 845 16 36=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod37 : U1CertificateChunks.check modCheck 845 16 37=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod38 : U1CertificateChunks.check modCheck 845 16 38=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod39 : U1CertificateChunks.check modCheck 845 16 39=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod40 : U1CertificateChunks.check modCheck 845 16 40=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod41 : U1CertificateChunks.check modCheck 845 16 41=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod42 : U1CertificateChunks.check modCheck 845 16 42=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod43 : U1CertificateChunks.check modCheck 845 16 43=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod44 : U1CertificateChunks.check modCheck 845 16 44=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod45 : U1CertificateChunks.check modCheck 845 16 45=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod46 : U1CertificateChunks.check modCheck 845 16 46=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod47 : U1CertificateChunks.check modCheck 845 16 47=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod48 : U1CertificateChunks.check modCheck 845 16 48=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod49 : U1CertificateChunks.check modCheck 845 16 49=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod50 : U1CertificateChunks.check modCheck 845 16 50=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod51 : U1CertificateChunks.check modCheck 845 16 51=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod52 : U1CertificateChunks.check modCheck 845 16 52=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
lemma modChecked : ∀ j : Fin 53, U1CertificateChunks.check modCheck 845 16 j.val=true := by
  intro j
  fin_cases j
  · exact Mod0
  · exact Mod1
  · exact Mod2
  · exact Mod3
  · exact Mod4
  · exact Mod5
  · exact Mod6
  · exact Mod7
  · exact Mod8
  · exact Mod9
  · exact Mod10
  · exact Mod11
  · exact Mod12
  · exact Mod13
  · exact Mod14
  · exact Mod15
  · exact Mod16
  · exact Mod17
  · exact Mod18
  · exact Mod19
  · exact Mod20
  · exact Mod21
  · exact Mod22
  · exact Mod23
  · exact Mod24
  · exact Mod25
  · exact Mod26
  · exact Mod27
  · exact Mod28
  · exact Mod29
  · exact Mod30
  · exact Mod31
  · exact Mod32
  · exact Mod33
  · exact Mod34
  · exact Mod35
  · exact Mod36
  · exact Mod37
  · exact Mod38
  · exact Mod39
  · exact Mod40
  · exact Mod41
  · exact Mod42
  · exact Mod43
  · exact Mod44
  · exact Mod45
  · exact Mod46
  · exact Mod47
  · exact Mod48
  · exact Mod49
  · exact Mod50
  · exact Mod51
  · exact Mod52
lemma modValid : ∀ i < 845, modCheck i=true :=
  U1CertificateChunks.sound modCheck 845 16 (by decide) modChecked
lemma kernel : ∀ (F : ZMod 43 → ZMod 43 → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  refine U1NaturalGeometry.kernel_two (r:=43) (by decide) 845 PN QN P Q
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    treeN coordN columnsN origin I A U R
    (fun i _ => U1PackedRows.naturalTwo_cast 845 (initial i)) ?_ sourceValid modValid
  intro k hk u hu
  have h := nodeValid (k*43+u) (by omega)
  have hd : (k*43+u)/43=k := by omega
  have hr : (k*43+u)%43=u := by omega
  simpa only [nodeCheck,hd,hr] using h
end Seed24_37_43
namespace Seed16_20_26
open U1PackedRows
def PN : Finset Nat := {0,2,5,7,10,13,15,18,20,23}
def QN : Finset Nat := {0,5,8,13,16,21}
def P : Finset (ZMod 26) := PN.image (fun u : Nat => (u : ZMod 26))
def Q : Finset (ZMod 26) := QN.image (fun u : Nat => (u : ZMod 26))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def certificate : U1CertificateTable.Table (Nat × Nat × Nat) := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v (4630773890,4630642817,0)) (.v (9747899732952507755140226,3260375974909015842753240099741823904803750066,361575968933290814427331508817192053047428922217601))) (.v (1396522093261221168213729362050,1400274598710375496557424820353,0))) (.b (.v (4798554242,4798423169,0)) (.v (1292495839856256640285046872579,24056550653563922515335158354003380822244,54412672736954948196)))) (.b (.b (.b (.v (82152951417701404802,82371377666076053633,0)) (.v (1287540982103691827345627686786,1457337299361071228329137311874,1405467696291565878020354141732439500447188121097987328321352436132077062056888130843082403521762433165902676138297540902971177215170132670239094877068338798333718262904952960859995508813982128950401513210164485631151668226366127793773296809491220368778881314076233349687550680368259376097153))) (.v (81862552805458727042,81860302672105066625,0))) (.b (.v (1228158621115009848914613645442,1231911126564164178941923438721,0)) (.v (841882567964992412044346266370,428234550859684192837366087599686919099524456149121,18971551164038419349251598896745536426753))))) (.b (.b (.b (.b (.v (4597352579,4610066660,0)) (.v (1168698738034265039446120736899,84459175523007851906760116640098537261208760502574774190838228928296950020326910574268361288763604005324980,77682380094684569156725451875562176504272402940284655793930954558098618139491354868146026580092067189942349545566929714427138818328900579826296871298703919220656851890159382181895749447757342948))) (.v (81286021684964640899,81283771551598135524,0))) (.b (.v (1242978087473199586147970721922,1242939430476537144976364546177,0)) (.v (1312301747115137471304159335299,3055312410323374995923364440974471797668079843,6451968950238726951801828)))) (.b (.b (.v (1213306476602183514009245063170,70842158222561253505,6244)) (.v (76097806726343317635,76095554909362477284,0))) (.b (.v (80423595533182318722,80642020097942632577,0)) (.v (1292533656860760524858992105858,25076733789375857342479581688905450420451,20483544759047044462526250057327880313316)))))) (.b (.b (.b (.b (.b (.v (635553842463874,635536662463617,0)) (.v (35456870704270934531,284610750932155096698682095379502977918242275108167335693078682180197573566759774487731,4405637214387889469096155125649560729605079774456690706526361553681544866255430884896983468212836))) (.v (75811781969627592451,580065444775041,14081))) (.b (.v (1376675875876278073146151937154,1376637189955120926081596007553,0)) (.v (1391571013111015899091188324355,189525341997943209223678778360882305,52106909390563579905)))) (.b (.b (.v (82729467127299183746,82947891692059497601,0)) (.v (68317873554969613443,68536298119717082340,0))) (.b (.v (606985699734659,608652146914532,0)) (.v (76674258699246914563,1401396964442768276967850669284,354062504053761))))) (.b (.b (.b (.b (.v (4899343490,4912057473,0)) (.v (1233112459410855307039260157442,969929455210004574306428678499872213940937339600674786098181606569,10469311024245395928523304115846592898931475021859755626147529506562403482006579443239915514419601818466327703092212437756018195205344938467972669987599662237164540481604088717760452215450056645944932))) (.v (512426525329283,81860221806746029185,1657276289))) (.b (.v (1450950993727521382409181729539,1346927300466039041901785001188,4964)) (.v (1124135125603778975988134975875,3286944763526355087989521961937450343699344513,1063552339020845281685230721409)))) (.b (.b (.v (4647710496538341530796546,11107377145882691699743873,45698754150913)) (.v (66876622734723662978,9936228594063654437543041,17537))) (.b (.v (78115511735226350722,78113261601872690305,0)) (.v (1238025911452083156025637998338,16644709499934340547653136638929031688859928234778550239568601082954963647617,1114193146037782160205601181441))))))) (.b (.b (.b (.b (.b (.b (.v (1023672962,1023541889,0)) (.v (10352383974079248826893570,7350934344106603948677919529538231911218864107116307296060033,378200621142850503301515867091834156446093089965313))) (.v (1361821389057280070344258241154,1361782732060396954474538091137,0))) (.b (.v (80997813298978497154,80995563165624836737,0)) (.v (52176757001663295874,1441050524687446420616705630948,399743209582977)))) (.b (.b (.b (.v (84170641016107569794,84389067264482218625,0)) (.v (1351954854008886456391397813122,37550,10927748833576129525012454998676778925106818104587463668012482818732405372990334098300397569104603509201067008380044793831177816332867817473385184318789216597099622473789005750053688151491364828359553))) (.v (74658928635731530371,74877353200478999268,0))) (.b (.v (499231513381251,512393419960961,2433)) (.v (55056806764008055042,189525350780547865695445136630510308,129017362102557193498374756568146177))))) (.b (.b (.b (.b (.v (4127459970,4127328897,0)) (.v (1381667266437312644018923112450,2182060543128189562778755551028058214502885139495182001747464362745338134864628353,1359418026550360869370225001876422793427853472520258540095493892848255409164370707686579815876265778861657995963009025))) (.v (84456602001870310018,84454351868516649601,0))) (.b (.v (1441086650473989060217457093250,1444839184847638096137716640385,0)) (.v (74080178717583490691,79266187505972701924,16001)))) (.b (.b (.v (4647557762,4647426689,0)) (.v (1441048871216711523499940123139,83880158807456242305,140257505317476))) (.b (.v (53906233817211091586,54124660065585740417,0)) (.v (34303975587926376835,24841465626474377428558964400236255541889,825865244714747967739903082980)))))) (.b (.b (.b (.b (.b (.v (578379321706114,578362141705857,0)) (.v (1411337895036791062865255995522,284231315482371336295576429513149147790918801479703290336037206754068800002177056016100,868884400850273740749945164539508170426620965409084780229912172673))) (.v (72929566169745344131,73147990734492813028,0))) (.b (.v (1282592697636818906877339641474,1282554040640156467389347800705,0)) (.v (71197430750063755907,11031824182117154471175810,533670556417189642058164863716)))) (.b (.b (.v (84747046774425130626,84965471339185444481,0)) (.v (82729376968989759107,82947801533737228004,0))) (.b (.v (239728297642243,567368988374657,415762689)) (.v (1307350289192045067984425063683,7307190409756435863630827214899316073185284025112971662882532,1058600956674574482722496451940))))) (.b (.b (.b (.b (.v (80135266200447225474,80353690765207539329,0)) (.v (777547842347033391201788367234,430278489074669761875082888109543675834775340486345,81186663519290175698942554116928101190839758297009240728157272232657628773942271057059088928988457001368628086408978207213456107566823765634508372963003538304357041189644809027617283534101811585))) (.v (73217765775677601794,10427356372410539341663972,1929525249))) (.b (.v (1361860339144101225312064646786,1365612873517529586534210219649,0)) (.v (1272688081416746497182016083715,24501180516347636513112797147069166415489,252407775237988)))) (.b (.b (.v (4127465090,4127334017,0)) (.v (83591904275590428290,10956263147882992235994852,13953))) (.b (.v (79270689421134151299,79489113985881620196,0)) (.v (71774298306754529027,644765405196974079714276032581377175959426855655160672676306323327430623117825296583894170880979402468,21419333605034653380401111613534883694337)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (4899209602,4899078529,0)) (.v (1450990623844918251936257813634,24942492414012380200332750963409693754203422830996271241370992387557069741007640720374918589060086308817214453158103133230498276,850398085350883720566936487685534570090129650754435830054249835748))) (.v (1450992059446058466164877836674,1454744564895212796192187629953,0))) (.b (.v (81862552806146580866,81860302672792920449,0)) (.v (1426193628525085803470244940674,7250891739154972060065825344697754025096110067255765605966307,14358429058499726546009028097363809930113)))) (.b (.b (.b (.v (81288284462630965634,81506709027391279489,0)) (.v (1178642417663542656563079812354,84864225013771571663,3204963043797778892414587260664297998095678817050421303460753761870344331223701986034417784797651822341965146783665172079037897378172212796367962566566228478306062365528738928523727055245602977981652234429151974590125313))) (.v (83017638148059707522,83236141862054547841,14465))) (.b (.v (615779712371458,635539611464065,2817)) (.v (1436136023382737861700764306434,1449793513992099692188205740418,241396083067905))))) (.b (.b (.b (.b (.v (3909486979,3922201060,0)) (.v (1020145366641517946999654458371,4908609563377688350278017665646900510772532939427264810246352465333759025474457617831531918166401,2019905126575750818445030856059188160570478172416234039063802329923051107823177432688124360983598021115496654988160085586836009642703453099950063617365376073438555808868))) (.v (72353076830861019523,72571501395608488420,0))) (.b (.v (1396481027535766608224734024067,1267698533484253208776169499108,4580)) (.v (70621473577290187011,70619223444108241380,16641)))) (.b (.b (.v (35747559571980687618,2093488612,6500)) (.v (65721521981394147715,65719270164413307364,0))) (.b (.v (72064844271775398274,72283270520150047105,0)) (.v (4836621299177516167332866,3220042763874720890315687407761461940720925155,6095895206693725477658423942135207986795417473629136678814721)))))) (.b (.b (.b (.b (.b (.v (642150945785218,642133765784961,0)) (.v (1030051305114696093000305880706,643073703464617221035819795109257224433125199683155409568062337116709975532293934898635785737538667905,865567686807822074182070915960426474696119451731427258189735931521))) (.v (1416286028096247342476204316163,11136603194927491208856962,5176028061659773155153508))) (.b (.v (1148933140925372225947034723714,1152685646374526555974344516993,0)) (.v (59094431149051888643,11061034024806462368408961,17508)))) (.b (.b (.v (69756784647539660162,69754534514185999745,0)) (.v (69470746680511321474,69689171245271635329,0))) (.b (.v (450835922689667,540980340209124,7908)) (.v (1401434676655642050703294601347,961007654172870453271707610909463205841637404178352502312079095268,8038706505112689249360100))))) (.b (.b (.b (.b (.v (84747092973358157186,84965519221732806017,0)) (.v (8576738147705651244303874,56367530874750693120486683141019643763522663003680574931,2082904940100948596202779978836331349145032170751032005312402461710570013260003028853701720299454353053489473606096300815938947289690512827635726509214234889853950494209))) (.v (80135268398547750274,80353692963308064129,0))) (.b (.v (1059800665022583740695341959426,1127926232560855268342997986689,2404)) (.v (1327196582137160082751280651650,54405496051887866098787508392117241481485990315594116580,6876105071718589156957569)))) (.b (.b (.v (4836605732311680585957506,10465139051220504146353537,41798903267457)) (.v (1371721962282835999536770846595,3253232970166219852065496402105738925057400194,7056116470589190744575972))) (.b (.v (69758988067851746562,69977346146522250625,15617)) (.v (63415632792054548995,966844103367919098351807772607803450691109034476996138396069166564,1221971791840633641818147408385))))))) (.b (.b (.b (.b (.b (.b (.v (606966640804738,606949460804481,0)) (.v (1381628165225829095675147988866,961084822312568355624532370387437678670295467189011183743273567154,50339263481491216217557216039981995929442698499801100161))) (.v (296902851954819,602553679233921,365430913))) (.b (.v (1049858496852646322363053777794,1049819839855763206493333627777,0)) (.v (31133412863055889155,1420082613038863809971388310402,71896606273782800415257482899227492)))) (.b (.b (.v (77541140054243808130,77759566302618456961,0)) (.v (72639059822307988355,72636809688941482980,0))) (.b (.v (891398695852540729407352212482,11061041872272135092188132,952634369)) (.v (1183556814178355224077058577922,25044171070415679375186569880650039587812,1138950457791245115094121059841))))) (.b (.b (.b (.b (.v (4697885570,4697754497,0)) (.v (10465697132514480522399746,16635433461857365105841841178128966681498995034253860617986857995739066698673,179689645162557353897576981410239023617547361102572052980634554896920803047336894094375522197605052907961356325626006999041))) (.v (71486028348284881667,71483908474007997412,19201))) (.b (.v (1347004831998509005908753132418,1350757366371937365447284370305,0)) (.v (75233194780945306499,75230944647176154084,21377)))) (.b (.b (.v (6158867194598074668679426,10947697006197048573303681,47897727074561)) (.v (1277638405958622197885339833475,82947926879270755202,146854625416420))) (.b (.v (83593991147485411842,83812529546834623361,14849)) (.v (1426231143021431433071455111810,188080214240879412958131781523110785,1218177842590713994960672262785)))))) (.b (.b (.b (.b (.b (.v (1644562307,1657276388,0)) (.v (812172120361244785480560936834,84380785140539527628827931360755050216923937121078333586039620641539595672324132355189300163294040938678145,10163688364850060365349899352283727155813202453782022991884098589479492096568572018023239750744753201272296966116))) (.v (70335494984342849410,70553919549103163265,0))) (.b (.v (1168738859573788807286587926402,1172491393947437843206847473537,0)) (.v (1406423800469814752872830868354,3222569294652825056690502049858908918253119361,358460684770177)))) (.b (.b (.v (4144371587,4157085668,0)) (.v (78694237465930520450,78912662030690834305,0))) (.b (.v (578398531630979,580064978810852,0)) (.v (11107938109491424809848322,420036424606388185324142738940465823677552339220353,149786582263669902663568784921988609))))) (.b (.b (.b (.b (.v (83305943291387973506,83524369539762622337,0)) (.v (1035001214094376423858175748610,190458342860409655036370117500505990,3160320395327067297657891481531278704149658125965683925485888513188645587220164209679955228821599635842364593125947817745868899359526455115481616907524344523910327533861435487645195146262555112228792770025272328384424449))) (.v (60821519841148290563,73436207418825658241,18020))) (.b (.v (1322205683301468261214285213570,1322167026304805821726293372801,0)) (.v (9294551397671119110935042,83877907008283897828,144594198207998008376469053317321217)))) (.b (.b (.v (10994340179732627001188099,639937087545217,8036)) (.v (57365022503661225091,9965448459532024158510977,17636))) (.b (.v (59382617543664877442,59601042108425191297,0)) (.v (1163748980178670896316733066883,16553715420246709767918979119900170739522784080678699535394694234339365126017,2725154123681605937050864956247167610995085028))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v (4848877826,4848746753,0)) (.v (1134037096970038268486956092547,24906598949313268622147526950901581513060,49234771948943884202382186733811592871684531539656445156))) (.v (61112059175243104515,61330483739990573412,0))) (.b (.v (10805734327116189613170819,569069057220865,8420)) (.v (4496611777062429947987330,3264644764693385269155960006236522936237449572,14292611650350530532751671996941343393153)))) (.b (.b (.b (.v (70911949136523038978,71130373701283352833,0)) (.v (1396520960166217202711499516290,11132768406949432304111900,185760798788340756999525613311375336693597553824205663378713818725258170189054708422387865482393717287036706027292041960458558360565098229211778629697978216644525895194731676077096490491543473229343811160254948))) (.v (74658928635161221890,84965481838840795492,6913))) (.b (.v (624558608881539,624543928562020,6017)) (.v (1351918133193214126879316252034,3286945699303660213929208422295836457974264065,8227595465346448741242241))))) (.b (.b (.b (.b (.v (3808823555,3821537636,0)) (.v (1079568528899098519649734894338,16649125903157159911142506813675489318732056170348884292732583224632994203984,2021513577689398999277745360412045640151749959108768413851774849734147121378108161))) (.v (83591904275691096322,83589654142337435905,0))) (.b (.v (1267775875825765250127599380738,1271528381274919578471294839041,0)) (.v (1436091897568128149189535599874,3256020582593746467832853220994554769902692707,16144920571161036219760837805649630334209)))) (.b (.b (.v (1812338947,1825053028,0)) (.v (76674329068997728515,76672078935631223140,0))) (.b (.v (83015478707088537859,83013228573722032484,0)) (.v (36898011589929992323,428234642676733408147864249241668274184125210458468,19036656872091674723796448563968306839780)))))) (.b (.b (.b (.b (.b (.v (235330888533250,235313708532993,0)) (.v (1252918328889363114440431767170,285362011917639737052873336550010260484892497031508557748349956785960076154920497612132,9958189742087536387202318098013254052869532654595983639786485562894066192516309945780694935209995272269108219521))) (.v (1386575429374178115948158259843,10994047045011216798336258,5138248265099090384655076))) (.b (.v (1183595424532931929797862630658,1187347958906580965718122177793,0)) (.v (1198451120281494393688919640578,191325321670609077532115994362930531,230417391684097)))) (.b (.b (.v (79268437639423202562,79266187506069542145,0)) (.v (76386125080286221571,76383874946919716196,0))) (.b (.v (83305824525610136707,637240338429185,13441)) (.v (1317293099897533416758334199554,3249138541864359651662876162934631454940099940,1157637057958886732056555427585))))) (.b (.b (.b (.b (.v (4798549250,4798418177,0)) (.v (1297445975796893992223550876290,7396051253782229816245819764448976984178196509845263265205555,406661107116232174789351942866412795997546333037074521561369155635393023369255998382055936004933069929636286146600088489251154697421858286585767679550342237920152115538906523185039517938893265456446969180899273430453625301633))) (.v (80135279411800067330,80353705660174716161,0))) (.b (.v (1342052164837157285528617626882,1345804670286311615555927420161,0)) (.v (1342012005824802322982751311235,3286944233828496773111314191035404405728374115,7660909404311340483876324)))) (.b (.b (.v (1059758692309638647785491663362,9965439301493464978955620,969411073)) (.v (926063548456864426900362365699,1444802690125351561124689108324,6838310575204211993217892))) (.b (.v (63129621229478493442,63348045794238807297,0)) (.v (1114231832253044758879131798914,7382123163560522373894277515742997570503122029388774538509668,2776550287985102376165252375687516606754721153))))))) (.b (.b (.b (.b (.b (.b (.v (1074004738,1073873665,0)) (.v (1376673647191099214266695426946,285953921740621061224959523995617235913847656123469168611664668243654094829048916378468,854386975118606371955440483841400416323911684501785959523164694009266094749744515257320611374102037915616646686620407012277962981433825539952651347829633))) (.v (1252881721118801787294704878338,1252843064122139346123098702593,0))) (.b (.v (76674364253822919426,76672114120469259009,0)) (.v (83882426034125283074,84100852283888657153,7937)))) (.b (.b (.b (.v (84458853784940319490,84677278349700633345,0)) (.v (1252881721114764277242445312003,37706,188389439031057120325381777089944835486405492659643931929050367779986486717701446847524127712467295840036668660977409895247973916600549780261196039987972266344282114191558119503022070720820954875423538287226980))) (.v (81864804585273956226,82083229153372951297,805443556))) (.b (.v (9332328602397004288885378,10578467488157055121371905,135858804490881)) (.v (73506026922501755139,190823403292507770485063139329209188,3456258305))))) (.b (.b (.b (.b (.v (4849011458,4861725441,0)) (.v (1312341906119996203265434194818,2180381618349107558592076438508660902589114415185327482124655190272151812614556458,909293412454168173433275213770809684120855148561745992936225855766430538894502884614450739236842974339741362412151343256403629858688815814822254145442689))) (.v (68606088537220336387,68824513101967805284,0))) (.b (.v (1010282798998071365791398497026,1431105107515754186391234423553,2817)) (.v (78694178108593156738,10343232878319968574401281,12929)))) (.b (.b (.v (4932770562,4932639489,0)) (.v (79270623467196926594,84677286647765818113,19073))) (.b (.v (76386125079833361154,76383874946479700737,0)) (.v (46986105541515149571,1431108251748359075130983480164,6158278625924237398376804)))))) (.b (.b (.b (.b (.b (.v (244126847338242,244109667337985,0)) (.v (8803412891837883666925314,16623065185291646312519032489213653699045896316233641771757936345748582336304,587896402414202632604869508090786165770731085150650699711841959709966780977335443742541344286685267713))) (.v (61974428134150653571,72925064254349002596,18049))) (.b (.v (1426233749777529878074089540482,1429986255251183853847458621185,2945)) (.v (73505954354348564610,10857393386999859869411073,3076792449)))) (.b (.b (.v (80421365741015930626,80419115607662270209,0)) (.v (78115511735310112515,78113261601943607140,0))) (.b (.v (437641833488387,567368518612836,8292)) (.v (68603819145220740867,23290909339586739407904832666002700531457,391446268499713))))) (.b (.b (.b (.b (.v (79847139175754501890,80065563740514815745,0)) (.v (1138988139311619345568667936131,3278582947779108918638139632886464962601848610,10596818705433290282708924150908437667505755506339635914377751139613168682527418046626522269854832355052283452804969629287982823914029926128252249216423938981693482073049258873933495706634077721275548908094315615800356010246714192448338397924870177275779373219291768274393054539994899940))) (.v (72064760708220597506,10918486233615075165491044,1963078913))) (.b (.v (1134076387357206034224580407042,1137828921730855070144839954177,0)) (.v (58515569078788562818,1444841686838335959634239057764,7736475403880141706239873)))) (.b (.b (.v (4697890562,4697759489,0)) (.v (58517911022667711490,11031821076883011667517284,2952938497))) (.b (.v (69758963879585791746,69977390127960440577,0)) (.v (1257833216535477989993051723394,3278321105810948274677351425468935884337872641,1143902217941867617217243387521)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (4412670466,4412539393,0)) (.v (1198411603517612775014226341122,1449997157052651407387227843680331029437492364939313919881984770578002900275136983959863077548093889736900890669122049,2702853448279227803993201979726437134839065857))) (.v (1178604940972069870065571742210,1178566283975186754195851592193,0))) (.b (.v (65721502207297593858,65719252073943933441,0)) (.v (68317873554013428354,1375515911258004867151389287012,2768378497)))) (.b (.b (.b (.v (68317752606627074562,68536177171387388417,0)) (.v (1178604940971781624277970070275,647033149887048,3216511538694442355502691117819516563273009179524060996993094390687626646552162582762234059277646113372754365991886020490309050361546677118671421317771988915964762305551099661903072050973152594031398634386499996874189668))) (.v (6196382109890586832405634,188080214240614958194468919251063297,6187513479623354056443009))) (.b (.v (628973868682370,642136781894145,3201)) (.v (83015478707306775426,186929172640478369847305454653829732,397544991638401))))) (.b (.b (.b (.b (.v (4932766210,4932635137,0)) (.v (1163747960430843301434350641666,37524318195607192182178591578175910950502549975361469665347799327163032948409854674979949156,177299011357514109134001570153993060620589339876900467758875715733735354808330879461670971731653885734625167314421429707265))) (.v (84456500828177844611,84454303988019907172,18817))) (.b (.v (1441087216872042497837407414786,1444839722321196827864717208065,0)) (.v (76676580851547656195,81794963094636751361,20481)))) (.b (.b (.v (1074655341030812551070720727426,62771599937955699201,6628)) (.v (80997813299095951874,80995563165742291457,0))) (.b (.v (70621372421633358338,70619122288279697921,0)) (.v (1332110865881547450352622901762,3233719156827236817278305997855385624695306851,156926195402651984943157041290549761)))))) (.b (.b (.b (.b (.b (.v (241928008631810,241910828631553,0)) (.v (940956192276339323478185618946,4872887846858929793884047416594200139183941437074236737037554056562474124894162846710426677577217,171945365381834668469579285566814560949376229351408007112032345931440489204378528871965188816130568844729247096860476763875310616115784505688815191747763517444678393419741443320041504298306658367415612780719617))) (.v (73217781170014799362,73436207418389448193,0))) (.b (.v (1064711094716113733267937960451,1129048002364262871091428992612,8804)) (.v (59094431148481584770,1222010515249828468544250603009,2835488385)))) (.b (.b (.v (82441221375818733058,82659647624193381889,0)) (.v (81286032679544051203,81283782546177545828,0))) (.b (.v (617964491905283,617947324757505,6401)) (.v (1099375191437145125843154242307,24757059501664893475459305232528662754916,7027225187835395856010084))))) (.b (.b (.b (.b (.v (73506059906273644034,73724484471033957889,0)) (.v (703271289166158235524011402242,56398959108722474772814146774064819585636786583853895185,15835071253293069326807885588638573540991413203562166854589937992437093658933862958035769875875527420608338647512847322675838567861019076183446773608158875014076738823509351876596108452810764915387648343295540345108580165126894894746841693010463826945))) (.v (72927281384582958595,72925029567602118244,0))) (.b (.v (1421242737606195378175955185154,1421204080609532938687963344385,0)) (.v (1337059263402752491240315686019,189129822051931694906663955503410689,115387503618752911757063810399210724)))) (.b (.b (.v (1327155290033550355212592875522,10456577233199112749850212,1002964993)) (.v (78405894938267244035,81506745912758787585,22017))) (.b (.v (81000065078357530882,604254737939969,239213354293604)) (.v (4496609471269998319502082,189778874053185719788365269367684659,47082666051876431787656770821034947469384469185766621953))))))) (.b (.b (.b (.b (.b (.b (.v (230932691026946,230915511026689,0)) (.v (1401471775848911401010795386882,125981418550328622535643668913616060516802543642859703559434643108430948,14757701737052464866604167147579695855638195988457719949635654846806535313508))) (.v (84170476072149988739,643836917859329,13697))) (.b (.v (1262785808117062776066704417794,1262747151120400336578712577025,0)) (.v (1455902413861017313090925366659,190823355670138553873435482401170434,15789687982728416740)))) (.b (.b (.v (82727188955748766722,82724938822395106305,0)) (.v (72641311604354601987,72859736169102070884,0))) (.b (.v (1351918019849503104630981527938,10314021017914174194856961,1707608548)) (.v (1129125836121558391742097789058,954425630255876584854453360368008054551719376858665197503554679809,2506413132674772128047630830642856997410705537))))) (.b (.b (.b (.b (.v (4328786946,4328655873,0)) (.v (1208312781813956667280598639874,126857625378836551051842619129123212898401154769059620432592348545453137,79366575703068226934880936392479806227620885904306938401425746879285450894338839640148821707216332613369382697351557195670476096360734573392321436448726457099485663475630675439345677779828483329))) (.v (77250831601602153475,77248581468235648100,0))) (.b (.v (1436136665633226476242161896706,1439889842560647942425163607041,3329)) (.v (807220359903767102495908039298,3231193476756353123946877450756089884168186881,106300906009939030921385436774926977)))) (.b (.b (.v (4496594480864932808491394,11061041872443659073887233,54494830395777)) (.v (77829262678306337282,11061045331236263427202148,2130850305))) (.b (.v (57076803121736727554,57295227686497041409,0)) (.v (1094463099456199544281789374850,24501180516351466360888763682315927977060,61395715066180411777)))))) (.b (.b (.b (.b (.b (.v (4647553026,4647421953,0)) (.v (980533060998218558057895833091,16666794754615578840261822336630351135198121561931223128791111320657482516530,1333675594639321758507501110739452094893492791075861122149360577998450763170044073980445144555726152711500879947640420))) (.v (70335494982849546243,70553919547597015140,0))) (.b (.v (965716088662886170363391379586,1360658242138154406374357346305,2276)) (.v (4836625046185582428291970,56395945492170591429018452275822769653123395853461121124,131359663496702472583511286624027521)))) (.b (.b (.v (71197771599305906050,2798131300,6116)) (.v (77829374812151371779,78047799376898840676,0))) (.b (.v (79558847227924592515,608652818003969,14209)) (.v (1188546958015038906857395987074,1436059776669672510051720525924,61972178018043961985))))) (.b (.b (.b (.b (.v (74658972614686806018,74877397179447119873,0)) (.v (1243015148290609343284321199746,191163164640780748139073660328513561,16088967031753827458362299993049458848135843046971679727005656189265664911505266741876901428700857008618368564001150762555327617038012830074040997302928267877249914447536966357197470732734084798067107573045404964965602194408836411079811019598945855105))) (.v (81574175077501915139,81571923260521074788,0))) (.b (.v (950861223762020229569868729474,1445959934636537605501057380353,3201)) (.v (1213267072879370866490555633795,423850079399083774599277028884282553804135927934977,47848817017550803172)))) (.b (.b (.v (4328792066,4328660993,0)) (.v (57365022503359356930,1421203627271285760047849168897,2902597633))) (.b (.v (80423487796293156610,80641987111570391041,16129)) (.v (1228121068846935855163121214211,960262035313612448328931501339910195548538216723869304420345348097,240900360020221732763989075751100946116978326660913032987064681675559711537661592740708))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def geometry : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 0) (.v 23855590)) (.v 36833150)) (.b (.b (.v 2753809) (.v 27919417)) (.v 16253468))) (.b (.b (.b (.v 18744944) (.v 5767276)) (.v 38144167)) (.b (.v 15466766) (.v 22676267)))) (.b (.b (.b (.b (.v 14680875) (.v 2622737)) (.v 36700214)) (.b (.b (.v 4063340) (.v 21496402)) (.v 0))) (.b (.b (.b (.v 37356006) (.v 16647063)) (.v 29623974)) (.b (.v 21890105) (.v 28836164))))) (.b (.b (.b (.b (.b (.v 20972601) (.v 23988391)) (.v 17170756)) (.b (.b (.v 17040387) (.v 21234475)) (.v 15729559))) (.b (.b (.b (.v 36306998) (.v 20054556)) (.v 3147025)) (.b (.v 0) (.v 13240190)))) (.b (.b (.b (.b (.v 37226366) (.v 23332518)) (.v 35258854)) (.b (.v 21758492) (.v 35521593))) (.b (.b (.b (.v 25690977) (.v 0)) (.v 4849772)) (.b (.v 22151979) (.v 37486646)))))) (.b (.b (.b (.b (.b (.b (.v 30409569) (.v 0)) (.v 2883692)) (.b (.b (.v 29230542) (.v 16778513)) (.v 1378))) (.b (.b (.b (.v 31852360) (.v 12714308)) (.v 22414393)) (.b (.v 25559526) (.v 22807555)))) (.b (.b (.b (.b (.v 27657219) (.v 26084814)) (.v 20709646)) (.b (.v 4587844) (.v 25953121))) (.b (.b (.b (.v 0) (.v 27133039)) (.v 6554194)) (.b (.v 2229521) (.v 28705308))))) (.b (.b (.b (.b (.b (.v 1967377) (.v 28576127)) (.v 25429832)) (.b (.b (.v 6160978) (.v 20448259)) (.v 27525606))) (.b (.b (.b (.v 18481422) (.v 1378)) (.v 26871246)) (.b (.v 30933857) (.v 3276908)))) (.b (.b (.b (.b (.v 3932268) (.v 7733842)) (.v 0)) (.b (.v 1378) (.v 2360593))) (.b (.b (.b (.v 29885497) (.v 27001697)) (.v 11665732)) (.b (.v 36963331) (.v 24903950))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30277740) (.v 7602770)) (.v 0)) (.b (.b (.v 13762614) (.v 36569628)) (.v 14157073))) (.b (.b (.b (.v 30804351) (.v 25035617)) (.v 15861360)) (.b (.v 18875395) (.v 31195406)))) (.b (.b (.b (.b (.v 18350350) (.v 14417974)) (.v 12976939)) (.b (.v 32768865) (.v 5374060))) (.b (.b (.b (.v 13369938) (.v 16385027)) (.v 28443759)) (.b (.v 23593500) (.v 30671929))))) (.b (.b (.b (.b (.b (.v 21103132) (.v 20186736)) (.v 25299327)) (.b (.b (.v 26346607) (.v 33161486)) (.v 27395075))) (.b (.b (.b (.v 33948459) (.v 30541073)) (.v 14024758)) (.b (.v 4718700) (.v 0)))) (.b (.b (.b (.b (.v 0) (.v 34996710)) (.v 13501010)) (.b (.v 32376081) (.v 28049948))) (.b (.b (.b (.v 9961796) (.v 3670124)) (.v 26608481)) (.b (.v 32899342) (.v 13108011)))))) (.b (.b (.b (.b (.b (.b (.v 20840772) (.v 8521112)) (.v 24511329)) (.b (.b (.v 15074199) (.v 7077942)) (.v 18088747))) (.b (.b (.b (.v 14813108) (.v 34866233)) (.v 14287388)) (.b (.v 10486354) (.v 35783142)))) (.b (.b (.b (.b (.v 37093862) (.v 19661070)) (.v 34079747)) (.b (.v 31458361) (.v 5505348))) (.b (.b (.b (.v 6948248) (.v 16515666)) (.v 0)) (.b (.v 7995446) (.v 15992756))))) (.b (.b (.b (.b (.b (.v 36175926) (.v 26478408)) (.v 15206324)) (.b (.b (.v 0) (.v 14942694)) (.v 11928146))) (.b (.b (.b (.v 23463590) (.v 18219819)) (.v 19267854)) (.b (.v 32637252) (.v 23069537)))) (.b (.b (.b (.b (.v 26216615) (.v 0)) (.v 8127896)) (.b (.v 24380203) (.v 8388662))) (.b (.b (.b (.v 17695260) (.v 3801412)) (.v 35652665)) (.b (.v 34210278) (.v 34604035)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 14549046) (.v 31719964)) (.v 35915025)) (.b (.b (.v 0) (.v 33685990)) (.v 11534930))) (.b (.b (.b (.v 30802947) (.v 17957675)) (.v 15859982)) (.b (.v 15468144) (.v 30016353)))) (.b (.b (.b (.b (.v 33293153) (.v 0)) (.v 8257644)) (.b (.b (.v 13894443) (.v 2098449)) (.v 33816630))) (.b (.b (.b (.v 37749276) (.v 9306436)) (.v 22545465)) (.b (.v 33031279) (.v 28837542))))) (.b (.b (.b (.b (.b (.v 28312687) (.v 20185358)) (.v 25297923)) (.b (.b (.v 17041791) (.v 31327073)) (.v 17432900))) (.b (.b (.b (.v 4194412) (.v 20055934)) (.v 0)) (.b (.v 32243766) (.v 29754641)))) (.b (.b (.b (.b (.v 12846353) (.v 28967993)) (.v 38011420)) (.b (.v 10224210) (.v 31588838))) (.b (.b (.b (.v 18612494) (.v 38535222)) (.v 17826603)) (.b (.v 29098849) (.v 8650860)))))) (.b (.b (.b (.b (.b (.b (.v 24249239) (.v 8519734)) (.v 2885070)) (.b (.b (.v 29492065) (.v 0)) (.v 5242988))) (.b (.b (.b (.v 14811730) (.v 32506883)) (.v 24773094)) (.b (.v 25560904) (.v 22938681)))) (.b (.b (.b (.b (.v 27788345) (.v 25166689)) (.v 4981060)) (.b (.v 31982595) (.v 25821454))) (.b (.b (.b (.v 6946870) (.v 27263516)) (.v 6555572)) (.b (.v 0) (.v 15991378))))) (.b (.b (.b (.b (.b (.v 0) (.v 26477030)) (.v 15204946)) (.b (.b (.v 6162356) (.v 20317241)) (.v 27526984))) (.b (.b (.b (.v 23462212) (.v 5898348)) (.v 26739553)) (.b (.v 19005710) (.v 3278286)))) (.b (.b (.b (.b (.v 26215211) (.v 2491665)) (.v 8126518)) (.b (.v 4456556) (.v 0))) (.b (.b (.b (.v 22020582) (.v 24117518)) (.v 38405123)) (.b (.v 33555513) (.v 9175364))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30279118) (.v 16123153)) (.v 1378)) (.b (.b (.v 29229164) (.v 7864914)) (.v 0))) (.b (.b (.b (.v 31850982) (.v 19792142)) (.v 22283267)) (.b (.v 19137593) (.v 31196784)))) (.b (.b (.b (.b (.v 8913220) (.v 26083436)) (.v 23724897)) (.b (.v 20578574) (.v 37618475))) (.b (.b (.b (.v 21366033) (.v 16386431)) (.v 6685212)) (.b (.v 7340626) (.v 19530863))))) (.b (.b (.b (.b (.b (.v 7209554) (.v 28574723)) (.v 25428454)) (.b (.b (.v 6291996) (.v 33162864)) (.v 27396479))) (.b (.b (.b (.v 30147425) (.v 0)) (.v 26869868)) (.b (.v 31064875) (.v 1378)))) (.b (.b (.b (.b (.v 1378) (.v 35127836)) (.v 15598865)) (.b (.v 0) (.v 7471698))) (.b (.b (.b (.v 28181507) (.v 33424171)) (.v 19398926)) (.b (.v 10879300) (.v 35390305)))))) (.b (.b (.b (.b (.b (.b (.v 20842150) (.v 23986987)) (.v 15336343)) (.b (.b (.v 16908612) (.v 7079320)) (.v 18090151))) (.b (.b (.b (.v 0) (.v 19923430)) (.v 14288766)) (.b (.v 3015953) (.v 13238812)))) (.b (.b (.b (.b (.v 37224988) (.v 23331140)) (.v 34735161)) (.b (.v 32113126) (.v 34341891))) (.b (.b (.b (.v 21627691) (.v 16517044)) (.v 38273078)) (.b (.v 7996824) (.v 0))))) (.b (.b (.b (.b (.b (.v 3539052) (.v 13632082)) (.v 0)) (.b (.b (.v 37879862) (.v 14944072)) (.v 3409169))) (.b (.b (.b (.v 29361209) (.v 18221223)) (.v 29622596)) (.b (.v 32638630) (.v 23200663)))) (.b (.b (.b (.b (.v 18743566) (.v 34471990)) (.v 38142763)) (.b (.v 24381607) (.v 8390040))) (.b (.b (.b (.v 17696638) (.v 36439043)) (.v 24642022)) (.b (.v 36831772) (.v 36045881))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 676) (.v 23856266)) (.v 35914349)) (.b (.b (.v 2754511) (.v 8782283)) (.v 16254144))) (.b (.b (.b (.v 30802271) (.v 17956999)) (.v 11141363)) (.b (.v 15467442) (.v 30015677)))) (.b (.b (.b (.b (.v 33292477) (.v 2623439)) (.v 36700890)) (.b (.b (.v 13893767) (.v 2097773)) (.v 676))) (.b (.b (.b (.v 37356682) (.v 16647765)) (.v 22544789)) (.b (.v 33030603) (.v 28836840))))) (.b (.b (.b (.b (.b (.v 28312011) (.v 12321011)) (.v 25297247)) (.b (.b (.v 17041089) (.v 31326397)) (.v 15730261))) (.b (.b (.b (.v 36307674) (.v 20055232)) (.v 3147727)) (.b (.v 676) (.v 29753965)))) (.b (.b (.b (.b (.v 12845677) (.v 28967317)) (.v 35259530)) (.b (.v 21759168) (.v 5636555))) (.b (.b (.b (.v 25691679) (.v 676)) (.v 17825927)) (.b (.v 29098173) (.v 37487322)))))) (.b (.b (.b (.b (.b (.b (.v 24248563) (.v 676)) (.v 2884368)) (.b (.b (.v 29491389) (.v 131747)) (.v 2080))) (.b (.b (.b (.v 31853062) (.v 32506207)) (.v 22415095)) (.b (.v 25560202) (.v 22938005)))) (.b (.b (.b (.b (.v 27787669) (.v 25166013)) (.v 20710322)) (.b (.v 31981919) (.v 17301747))) (.b (.b (.b (.v 676) (.v 27133741)) (.v 6554870)) (.b (.v 676) (.v 28705984))))) (.b (.b (.b (.b (.b (.v 676) (.v 12452299)) (.v 25430534)) (.b (.b (.v 6161654) (.v 20316565)) (.v 27526282))) (.b (.b (.b (.v 18482098) (.v 2080)) (.v 26738877)) (.b (.v 10617075) (.v 3277584)))) (.b (.b (.b (.b (.v 26214535) (.v 2490989)) (.v 676)) (.b (.v 2080) (.v 676))) (.b (.b (.b (.v 29886199) (.v 17563891)) (.v 38404447)) (.b (.v 33554837) (.v 24904626))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30278416) (.v 16122477)) (.v 676)) (.b (.b (.v 13763290) (.v 36570304)) (.v 787107))) (.b (.b (.b (.v 6422987) (.v 25036319)) (.v 22282591)) (.b (.v 19136917) (.v 31196082)))) (.b (.b (.b (.b (.v 18351026) (.v 14418650)) (.v 23724221)) (.b (.v 10092787) (.v 37617799))) (.b (.b (.b (.v 21365357) (.v 16385729)) (.v 28444461)) (.b (.v 23594176) (.v 19530187))))) (.b (.b (.b (.b (.b (.v 21103808) (.v 28574047)) (.v 6816203)) (.b (.b (.v 26347309) (.v 33162162)) (.v 27395777))) (.b (.b (.b (.v 30146749) (.v 1835683)) (.v 14025434)) (.b (.v 31064199) (.v 676)))) (.b (.b (.b (.b (.v 676) (.v 34997386)) (.v 15598189)) (.b (.v 656035) (.v 28050624))) (.b (.b (.b (.v 28180831) (.v 33423495)) (.v 26609183)) (.b (.v 32900018) (.v 35389629)))))) (.b (.b (.b (.b (.b (.b (.v 20841448) (.v 23986311)) (.v 15335667)) (.b (.b (.v 15074901) (.v 7078618)) (.v 18089449))) (.b (.b (.b (.v 1180323) (.v 34866935)) (.v 14288064)) (.b (.v 3015277) (.v 35783818)))) (.b (.b (.b (.b (.v 37094538) (.v 19661746)) (.v 34734485)) (.b (.v 9044427) (.v 34341215))) (.b (.b (.b (.v 21627015) (.v 16516342)) (.v 676)) (.b (.v 7996122) (.v 1704611))))) (.b (.b (.b (.b (.b (.v 36176602) (.v 26479110)) (.v 1442467)) (.b (.b (.v 676) (.v 14943370)) (.v 3408493))) (.b (.b (.b (.v 29360533) (.v 18220521)) (.v 19268530)) (.b (.v 32637928) (.v 23199987)))) (.b (.b (.b (.b (.v 9699571) (.v 676)) (.v 38142087)) (.b (.v 24380905) (.v 8389338))) (.b (.b (.b (.v 17695936) (.v 36438367)) (.v 11403723)) (.b (.v 34210954) (.v 36045205)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 14549722) (.v 31720640)) (.v 1311395)) (.b (.b (.v 676) (.v 33686666)) (.v 14156397))) (.b (.b (.b (.v 30803649) (.v 25034941)) (.v 15860658)) (.b (.v 18874719) (.v 30017055)))) (.b (.b (.b (.b (.v 9437427) (.v 676)) (.v 12976263)) (.b (.b (.v 32768189) (.v 2099151)) (.v 33817306))) (.b (.b (.b (.v 37749952) (.v 16384351)) (.v 28443083)) (.b (.v 33031981) (.v 30671253))))) (.b (.b (.b (.b (.b (.v 28313389) (.v 20186034)) (.v 25298625)) (.b (.b (.v 26345931) (.v 31327775)) (.v 27394399))) (.b (.b (.b (.v 33947783) (.v 30540397)) (.v 676)) (.b (.v 32244442) (.v 1573539)))) (.b (.b (.b (.b (.v 1049251) (.v 6029771)) (.v 38012096)) (.b (.v 32375405) (.v 31589514))) (.b (.b (.b (.v 18613170) (.v 38535898)) (.v 26607805)) (.b (.v 29099551) (.v 13107335)))))) (.b (.b (.b (.b (.b (.b (.v 24249941) (.v 8520410)) (.v 24510653)) (.b (.b (.v 15073523) (.v 676)) (.v 18088071))) (.b (.b (.b (.v 14812406) (.v 34865557)) (.v 24773770)) (.b (.v 25561606) (.v 22939383)))) (.b (.b (.b (.b (.v 9568715) (.v 12583155)) (.v 34079071)) (.b (.v 31457685) (.v 25822130))) (.b (.b (.b (.v 6947546) (.v 27264192)) (.v 676)) (.b (.v 676) (.v 15992054))))) (.b (.b (.b (.b (.b (.v 676) (.v 26477706)) (.v 15205622)) (.b (.b (.v 676) (.v 20317943)) (.v 27527686))) (.b (.b (.b (.v 23462888) (.v 18219143)) (.v 11272435)) (.b (.v 19006386) (.v 23068861)))) (.b (.b (.b (.b (.v 26215913) (.v 676)) (.v 8127194)) (.b (.v 24379527) (.v 676))) (.b (.b (.b (.v 22021258) (.v 24118194)) (.v 35651989)) (.b (.v 10748363) (.v 34603359))))))) (.b (.b (.b (.b (.b (.b (.b (.v 30408893) (.v 524963)) (.v 2080)) (.b (.b (.v 29229840) (.v 16777837)) (.v 676))) (.b (.b (.b (.v 31851658) (.v 19792818)) (.v 22413717)) (.b (.v 19138295) (.v 22806879)))) (.b (.b (.b (.b (.v 27656543) (.v 26084112)) (.v 11010291)) (.b (.v 20579250) (.v 25952445))) (.b (.b (.b (.v 262819) (.v 27132363)) (.v 6685888)) (.b (.v 2228845) (.v 19531565))))) (.b (.b (.b (.b (.b (.v 1966701) (.v 28575425)) (.v 25429130)) (.b (.b (.v 6292672) (.v 20447583)) (.v 11796939))) (.b (.b (.b (.v 9830643) (.v 676)) (.v 26870544)) (.b (.v 30933181) (.v 2080)))) (.b (.b (.b (.b (.v 2080) (.v 35128512)) (.v 393891)) (.b (.v 676) (.v 2359917))) (.b (.b (.b (.v 29884821) (.v 27001021)) (.v 19399602)) (.b (.v 36962655) (.v 12058867)))))) (.b (.b (.b (.b (.b (.b (.v 20971925) (.v 23987689)) (.v 15337045)) (.b (.b (.v 17039711) (.v 21233799)) (.v 15728883))) (.b (.b (.b (.v 676) (.v 19924106)) (.v 3146349)) (.b (.v 3016655) (.v 13239488)))) (.b (.b (.b (.b (.v 37225664) (.v 23331816)) (.v 5112267)) (.b (.v 32113802) (.v 35520917))) (.b (.b (.b (.v 25690301) (.v 918179)) (.v 38273754)) (.b (.v 22151303) (.v 676))))) (.b (.b (.b (.b (.b (.v 14680199) (.v 2622061)) (.v 676)) (.b (.b (.v 37880538) (.v 14944774)) (.v 3409871))) (.b (.b (.b (.v 4325835) (.v 16646387)) (.v 29623272)) (.b (.v 21889429) (.v 23201365)))) (.b (.b (.b (.b (.v 18744242) (.v 34472666)) (.v 38143465)) (.b (.v 10354931) (.v 22675591))) (.b (.b (.b (.v 2753133) (.v 27918741)) (.v 24642698)) (.b (.v 36832448) (.v 12190155))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def metadata : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 107145) (.v 1712770)) (.v 905358)) (.b (.v 2023946) (.v 1026321))) (.b (.b (.b (.v 712799) (.v 1106078)) (.v 73748)) (.b (.v 2716232) (.v 1212553)))) (.b (.b (.b (.b (.v 946407) (.v 1173964)) (.v 893146)) (.b (.v 880857) (.v 1579411))) (.b (.b (.v 606277) (.v 1958365)) (.b (.v 188490) (.v 1352114))))) (.b (.b (.b (.b (.b (.v 532557) (.v 2431277)) (.v 2245185)) (.b (.v 167979) (.v 934035))) (.b (.b (.v 2044324) (.v 872687)) (.b (.v 434308) (.v 2736723)))) (.b (.b (.b (.b (.v 1819096) (.v 798974)) (.v 2757200)) (.b (.v 1493368) (.v 1786211))) (.b (.b (.v 2118070) (.v 2691081)) (.b (.v 1651010) (.v 553180)))))) (.b (.b (.b (.b (.b (.b (.v 958645) (.v 1052924)) (.v 1970578)) (.b (.v 1032365) (.v 1520042))) (.b (.b (.b (.v 1499504) (.v 1884537)) (.v 340077)) (.b (.v 2224590) (.v 2363841)))) (.b (.b (.b (.b (.v 745599) (.v 2637904)) (.v 1872357)) (.b (.v 1306945) (.v 2511487))) (.b (.b (.v 319594) (.v 1194277)) (.b (.v 1093901) (.v 1546414))))) (.b (.b (.b (.b (.b (.v 2236909) (.v 274736)) (.v 254040)) (.b (.v 667813) (.v 993622))) (.b (.b (.v 2458202) (.v 1724863)) (.b (.v 1691980) (.v 2046165)))) (.b (.b (.b (.b (.v 160380) (.v 680032)) (.v 454822)) (.b (.v 2085375) (.v 2578993))) (.b (.b (.v 852204) (.v 1245514)) (.b (.v 2404963) (.v 787092))))))) (.b (.b (.b (.b (.b (.b (.b (.v 1491255) (.v 1863763)) (.v 1437968)) (.b (.v 180865) (.v 673992))) (.b (.b (.b (.v 1011880) (.v 1745213)) (.v 295013)) (.b (.v 1073443) (.v 1253841)))) (.b (.b (.b (.b (.v 2331193) (.v 174589)) (.v 1319260)) (.b (.v 1046774) (.v 593959))) (.b (.b (.v 1466726) (.v 372826)) (.b (.v 561291) (.v 200774))))) (.b (.b (.b (.b (.b (.v 1384733) (.v 2417204)) (.v 2411099)) (.b (.v 348247) (.v 1405299))) (.b (.b (.v 2097585) (.v 1671495)) (.b (.v 1286484) (.v 141377)))) (.b (.b (.b (.b (.v 114718) (.v 1904684)) (.v 2609817)) (.b (.v 1679772) (.v 2318824))) (.b (.b (.v 2650680) (.v 641291)) (.b (.v 1999365) (.v 1851636)))))) (.b (.b (.b (.b (.b (.b (.v 623) (.v 2523710)) (.v 839804)) (.b (.v 53858) (.v 1878566))) (.b (.b (.v 1564975) (.v 807135)) (.b (.v 1227060) (.v 2682884)))) (.b (.b (.b (.b (.v 1065165) (.v 328324)) (.v 2277958)) (.b (.v 1552765) (.v 913525))) (.b (.b (.v 413718) (.v 2079245)) (.b (.v 1147189) (.v 401587))))) (.b (.b (.b (.b (.b (.v 94231) (.v 2744751)) (.v 585790)) (.b (.v 774335) (.v 82535))) (.b (.b (.v 626840) (.v 2204105)) (.b (.v 2670594) (.v 2564753)))) (.b (.b (.b (.b (.v 647328) (.v 1532325)) (.v 40972)) (.b (.v 2191897) (.v 860294))) (.b (.b (.v 1179938) (.v 2257475)) (.b (.v 2478687) (.v 162421)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 639079) (.v 1831330)) (.v 487567)) (.b (.v 2032114) (.v 1159446))) (.b (.b (.b (.v 753850) (.v 1331506)) (.v 234127)) (.b (.v 520241) (.v 1765726)))) (.b (.b (.b (.b (.v 1798583) (.v 2064641)) (.v 1138885)) (.b (.v 1020155) (.v 1558936))) (.b (.b (.v 1479016) (.v 2290222)) (.b (.v 287388) (.v 109058))))) (.b (.b (.b (.b (.b (.v 1278211) (.v 2597451)) (.v 1526155)) (.b (.v 241725) (.v 2105882))) (.b (.b (.v 2077100) (.v 1225029)) (.b (.v 540833) (.v 2298339)))) (.b (.b (.b (.b (.v 1917341) (.v 1638647)) (.v 2503186)) (.b (.v 1659287) (.v 2026005))) (.b (.b (.v 2112004) (.v 1085627)) (.b (.v 1892842) (.v 446627)))))) (.b (.b (.b (.b (.b (.b (.v 1810821) (.v 2490797)) (.v 2585209)) (.b (.v 2396666) (.v 1618343))) (.b (.b (.b (.v 1544490) (.v 2611826)) (.v 508080)) (.b (.v 733284) (.v 2576469)))) (.b (.b (.b (.b (.v 966920) (.v 1233533)) (.v 2171436)) (.b (.v 1413467) (.v 1778100))) (.b (.b (.v 2556556) (.v 1978880)) (.b (.v 1118400) (.v 661714))))) (.b (.b (.b (.b (.b (.v 2662997) (.v 2437621)) (.v 360562)) (.b (.v 721074) (.v 2470519))) (.b (.b (.v 2630195) (.v 1757639)) (.b (.v 2138660) (.v 2183620)))) (.b (.b (.b (.b (.v 221240) (.v 727536)) (.v 987432)) (.b (.v 2159121) (.v 1511665))) (.b (.b (.v 1171770) (.v 1839608)) (.b (.v 2425452) (.v 20513))))))) (.b (.b (.b (.b (.b (.b (.b (.v 2343431) (.v 1990955)) (.v 1733033)) (.b (.v 479270) (.v 766063))) (.b (.b (.b (.v 1192148) (.v 1726830)) (.v 307872)) (.b (.v 1925619) (.v 393335)))) (.b (.b (.b (.b (.v 2449951) (.v 147484)) (.v 1425782)) (.b (.v 1200423) (.v 2723881))) (.b (.b (.v 1458453) (.v 925924)) (.b (.v 1040666) (.v 1126569))))) (.b (.b (.b (.b (.b (.v 2130387) (.v 2384438)) (.v 28708)) (.b (.v 493684) (.v 1298777))) (.b (.b (.v 2351680) (.v 1339745)) (.b (.v 1372547) (.v 979159)))) (.b (.b (.b (.b (.v 127604) (.v 466990)) (.v 266903)) (.b (.v 2052599) (.v 1937888))) (.b (.b (.v 2558598) (.v 1446270)) (.b (.v 1360256) (.v 1585377)))))) (.b (.b (.b (.b (.b (.b (.v 426035) (.v 500219)) (.v 1393009)) (.b (.v 135203) (.v 194617))) (.b (.b (.v 1606026) (.v 819322)) (.b (.v 2212382) (.v 380935)))) (.b (.b (.b (.b (.v 1597775) (.v 573728)) (.v 2310734)) (.b (.v 1573250) (.v 342033))) (.b (.b (.v 1265894) (.v 2372218)) (.b (.v 1626511) (.v 2617929))))) (.b (.b (.b (.b (.b (.v 213665) (.v 2058619)) (.v 692419)) (.b (.v 827596) (.v 2544234))) (.b (.b (.v 614550) (.v 1946075)) (.b (.v 8223) (.v 700587)))) (.b (.b (.b (.b (.v 659538) (.v 999522)) (.v 61455)) (.b (.v 2265643) (.v 694365))) (.b (.b (.v 1704380) (.v 2150953)) (.b (.v 2531975) (.v 2377977)))))))))
def initial (i : Nat) := (U1CertificateTable.get certificate i).1
def upper (i : Nat) := (U1CertificateTable.get certificate i).2.1
def refs (i : Nat) := (U1CertificateTable.get certificate i).2.2
def treeN (k u : Nat) := (U1CertificateTable.get geometry (k*26+u))%131072
def coordN (k u : Nat) := (U1CertificateTable.get geometry (k*26+u))/131072
def columnsN (i : Nat) : Nat × Nat :=
  let co := (U1CertificateTable.get metadata i)%2048
  (co/26,co%26)
def origin (i : Nat) := (U1CertificateTable.get metadata i)/2048
def I (i : Nat) := integers 294 (initial i)
def A (i : Nat) := natural 294 (initial i)
def U (i : Nat) := unpack 294 (upper i)
def R (i : Nat) := unpack 294 (refs i)
def nodeCheck (i : Nat) := U1NaturalGeometry.treeCheck (r:=26) PN QN treeN (i/26) (i%26) &&
  U1NaturalGeometry.coordinateCheck (r:=26) 294 treeN coordN columnsN (i/26) (i%26)
def sourceCheck (i : Nat) := U1NaturalGeometry.sourceCheck (r:=26) PN QN coordN origin I i
def modCheck (i : Nat) := U1NaturalCertificate.checkRow 294 i A U R &&
  (I i).all (fun e => decide (e.1 < 294))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node0 : U1CertificateChunks.check nodeCheck 676 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node1 : U1CertificateChunks.check nodeCheck 676 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node2 : U1CertificateChunks.check nodeCheck 676 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node3 : U1CertificateChunks.check nodeCheck 676 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node4 : U1CertificateChunks.check nodeCheck 676 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node5 : U1CertificateChunks.check nodeCheck 676 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node6 : U1CertificateChunks.check nodeCheck 676 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node7 : U1CertificateChunks.check nodeCheck 676 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node8 : U1CertificateChunks.check nodeCheck 676 64 8=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node9 : U1CertificateChunks.check nodeCheck 676 64 9=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node10 : U1CertificateChunks.check nodeCheck 676 64 10=true := by
  decide +kernel
lemma nodeChecked : ∀ j : Fin 11, U1CertificateChunks.check nodeCheck 676 64 j.val=true := by
  intro j
  fin_cases j
  · exact Node0
  · exact Node1
  · exact Node2
  · exact Node3
  · exact Node4
  · exact Node5
  · exact Node6
  · exact Node7
  · exact Node8
  · exact Node9
  · exact Node10
lemma nodeValid : ∀ i < 676, nodeCheck i=true :=
  U1CertificateChunks.sound nodeCheck 676 64 (by decide) nodeChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source0 : U1CertificateChunks.check sourceCheck 294 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source1 : U1CertificateChunks.check sourceCheck 294 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source2 : U1CertificateChunks.check sourceCheck 294 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source3 : U1CertificateChunks.check sourceCheck 294 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source4 : U1CertificateChunks.check sourceCheck 294 64 4=true := by
  decide +kernel
lemma sourceChecked : ∀ j : Fin 5, U1CertificateChunks.check sourceCheck 294 64 j.val=true := by
  intro j
  fin_cases j
  · exact Source0
  · exact Source1
  · exact Source2
  · exact Source3
  · exact Source4
lemma sourceValid : ∀ i < 294, sourceCheck i=true :=
  U1CertificateChunks.sound sourceCheck 294 64 (by decide) sourceChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod0 : U1CertificateChunks.check modCheck 294 16 0=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod1 : U1CertificateChunks.check modCheck 294 16 1=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod2 : U1CertificateChunks.check modCheck 294 16 2=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod3 : U1CertificateChunks.check modCheck 294 16 3=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod4 : U1CertificateChunks.check modCheck 294 16 4=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod5 : U1CertificateChunks.check modCheck 294 16 5=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod6 : U1CertificateChunks.check modCheck 294 16 6=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod7 : U1CertificateChunks.check modCheck 294 16 7=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod8 : U1CertificateChunks.check modCheck 294 16 8=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod9 : U1CertificateChunks.check modCheck 294 16 9=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod10 : U1CertificateChunks.check modCheck 294 16 10=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod11 : U1CertificateChunks.check modCheck 294 16 11=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod12 : U1CertificateChunks.check modCheck 294 16 12=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod13 : U1CertificateChunks.check modCheck 294 16 13=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod14 : U1CertificateChunks.check modCheck 294 16 14=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod15 : U1CertificateChunks.check modCheck 294 16 15=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod16 : U1CertificateChunks.check modCheck 294 16 16=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod17 : U1CertificateChunks.check modCheck 294 16 17=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod18 : U1CertificateChunks.check modCheck 294 16 18=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
lemma modChecked : ∀ j : Fin 19, U1CertificateChunks.check modCheck 294 16 j.val=true := by
  intro j
  fin_cases j
  · exact Mod0
  · exact Mod1
  · exact Mod2
  · exact Mod3
  · exact Mod4
  · exact Mod5
  · exact Mod6
  · exact Mod7
  · exact Mod8
  · exact Mod9
  · exact Mod10
  · exact Mod11
  · exact Mod12
  · exact Mod13
  · exact Mod14
  · exact Mod15
  · exact Mod16
  · exact Mod17
  · exact Mod18
lemma modValid : ∀ i < 294, modCheck i=true :=
  U1CertificateChunks.sound modCheck 294 16 (by decide) modChecked
lemma kernel : ∀ (F : ZMod 26 → ZMod 26 → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  refine U1NaturalGeometry.kernel (r:=26) (by decide) 294 PN QN P Q
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    treeN coordN columnsN origin I A U R
    (fun i _ => U1PackedRows.natural_cast 294 (initial i)) ?_ sourceValid modValid
  intro k hk u hu
  have h := nodeValid (k*26+u) (by omega)
  have hd : (k*26+u)/26=k := by omega
  have hr : (k*26+u)%26=u := by omega
  simpa only [nodeCheck,hd,hr] using h
end Seed16_20_26
namespace Seed23_33_40
open U1PackedRows
def PN : Finset Nat := {0,2,4,7,9,11,14,16,18,21,23,25,28,30,32,35,37}
def QN : Finset Nat := {0,5,11,17,22,28,34}
def P : Finset (ZMod 40) := PN.image (fun u : Nat => (u : ZMod 40))
def Q : Finset (ZMod 40) := QN.image (fun u : Nat => (u : ZMod 40))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def certificate : U1CertificateTable.Table (Nat × Nat × Nat) := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v (11761090690,11760959617,0)) (.v (3550508785481415468727409072258,3535620901301509569593959710849,19343249785723683730512001))) (.v (186490927017141633154,186488675182967947393,0))) (.b (.b (.v (149022897862556794754,1497560690868353,16257)) (.v (2416554727302864079966750145539,197729791801209077889,276075323570426250381909863137990831815099090761060111881181147561098241))) (.v (150750010714582582275,204935364284552233089,33793)))) (.b (.b (.b (.v (11828207746,11828076673,0)) (.v (1802570053204444645896306827266,7805406206224515137989310612433904056297267329,1796929468070901242208427955243387431836170622156349217971380559873))) (.v (92529401075134242306,195711765748318904449,5284961793))) (.b (.b (.v (1493193346801795,1493158986932353,0)) (.v (2604716701972172765113608326914,27087994517486419717611649,133422020636973755749047796737883762261646887169140413958907365063272068086872206638384412449349010593314610861669289804926355090415474661089399492256097975380082474505465738964871540822693999820356164980283255846635444770418347777))) (.v (2882022599922923971234641648642,58614719005924834811394456747750914711681,958796839164929))))) (.b (.b (.b (.b (.v (3253408351853923843168681726082,3253369665637395861059577974913,0)) (.v (2451254902581004255373189064066,1024531715051239223504805201197358993649655596912769,333612649410156350006184564008035713))) (.v (19910148499614988658683650,151900761766995595393,1426156453792685841273889894145))) (.b (.b (.v (2253141390509011202375049161987,2951308631483266539607438807169,2684497153)) (.v (2342313950147601257894714281602,5328387213678585620280775109686764769390095404707440451354584431545652756932153473,16608023915562464536696565235579904404225894770007474398813991505304290471002305383636228743229139313191110910232278138361019357618363115063801417345))) (.v (182169665985579372675,182165162368772001921,0)))) (.b (.b (.b (.v (2342314441572898595771852787330,136336141133805662337,3713)) (.v (3015714759241231098864181060995,60401239725988839149547015163734346903681,830150425068720068146811457431450675770490984998273))) (.v (160551851211385777795,191965144693843603585,44673))) (.b (.v (189375541940406612098,189371038323599110273,0)) (.v (3342579437765119360632243909123,194559226875000057985,6979482113)))))) (.b (.b (.b (.b (.b (.v (631155091310722,631137911310465,0)) (.v (2862212876695914579858204946691,199170904099431581825,18096523128858457200029953))) (.v (181016799456688244866,181012295839880743041,0))) (.b (.b (.v (3456425984453082323568147441411,3486103790828826368043672291457,2416060161)) (.v (2986011187652404220404806603522,2366279041520121735210991487993427045150891811575947694905277761665,125667012232252864574679104454845965025788438526262661889))) (.v (176116645568939608195,176112141952132237441,0)))) (.b (.b (.b (.v (116450281506195515522,116448029672021829761,0)) (.v (2921635774479064023763861650434,3545525668336108655036527224961,113023890405359765377714676326692227146207906307147709441))) (.v (138358077063097001859,185047441942073485441,42881))) (.b (.v (1574559673641090,1574525313640577,0)) (.v (176116627976065785090,201476628358738667649,7425))))) (.b (.b (.b (.b (.v (2490831129333712162343795169410,2490792443412332085396864374913,0)) (.v (3283154727179212530639205311618,1047916064610444969827783249214974157030417949202561,2535356055875966827940355908737))) (.v (195137763538895280258,195135511704721594497,0))) (.b (.b (.v (3203885574214028739779209081603,3109767601058931392071254300801,2952934145)) (.v (2495821386539473183365063258114,309721597002733886027483423019506842695841662845491465015776905475086465,293475658230191979304048019604224543222690522597756142319523043901781631544603034904851871211554298474855611703446173106405657049124639852730873241735094480897))) (.v (197443690109935689474,197441506448737753217,7937)))) (.b (.b (.b (.v (177846100392375892098,177841596775568390273,0)) (.v (3090037856412903433275208766466,1566100371677021750249088567617248693303704378298760473171608447112387019024060985996489579892394113153,10413146234464868804032070180164718115284732633780966034191697476989572905834338600062236886176769))) (.v (140663990441574971139,190235749241636173953,46849))) (.b (.v (176404924323619698819,176400420706812328065,0)) (.v (165163935255488785282,27050213855939936523581569,27521))))))) (.b (.b (.b (.b (.b (.b (.v (1554755545728130,1554738365727873,0)) (.v (2475969917842939102865035381378,301525651447704044023859687495937301000118665875763115407041257231549569,40579604279312752079802412699263673977473))) (.v (204361208126572496003,204358956309578679425,0))) (.b (.b (.v (3035566227905197807679184454786,3035488856357592314398476747905,0)) (.v (2659190257179748479136509999874,26672423384670338044609665,24350166262795709210111033403107397758618093954373858071026544953597878644745910390057963916564577682076337322753))) (.v (191104359045085315843,205512033947403601025,49921)))) (.b (.b (.b (.v (161993253780292248706,161988750163484746881,0)) (.v (3401958625365034862680880750466,91413678601417629599818613232132292365697082185213465891114031189725254730792055698679342209,49597163589700400396162196863467158413185))) (.v (185049693777455129730,185047441943281443969,0))) (.b (.b (.v (188798098235445240706,1442587424744577,25473)) (.v (3327685509811586511504679522690,1578927890064513,3488069726822108221955159880143829475873006118469999356623272435527858531489100312134525407116146069541009002074315434545467215815369754315017098099228087819536202998815901804290032751810113413075234345345))) (.v (2971193119496885253092669685506,57253608360475650075783414811349273994369,4362239745))))) (.b (.b (.b (.b (.v (2683951059956002836159989683330,2683912374034622759213058888833,0)) (.v (3317781838381578937784437354114,58784891343582406127637481047155684873345,1163306354257537))) (.v (16396732624394422143290370,26521241363644848567129217,646531174763521))) (.b (.b (.v (2748322695591542671039005086850,2748284009375016940712535151745,0)) (.v (3332636174372786502008318612738,11965086282936592877689652610808360945358101928366245427809786653394469855190468760678269827896449,193907431223888651634941447617234229877330952354618945662938901366223535086641317387043261808299407215242047587867700082905674351026473178363762075952882931595475403785073808582601300406683456769))) (.v (2822640427828610796808166605571,3149382097870478900783237747841,33537)))) (.b (.b (.b (.v (207243296398859711618,207241044564686025857,0)) (.v (2565106927546131346266349912066,698402376281690585765689343656119838985427810748625553250149431376786167716059153642625,4565079033218222916809780304747860081144814776858215833194660560275544082338693121))) (.v (193987208167121400962,193982704550313899137,0))) (.b (.v (166893407668795765890,166888904051988264065,0)) (.v (153346393091562846850,3347453259741694473564613440641,6476184193)))))) (.b (.b (.b (.b (.b (.v (980799939939458,980782759939201,0)) (.v (2847398435544403059282563855618,459526813831054634043862082199424129,154206409062535558401))) (.v (205226018002316987523,205223766185323170945,0))) (.b (.b (.v (2367075017684494878237784427650,2366997646136889384957076720769,0)) (.v (3560418766089890772148170414850,5328387270215534877709471156933137943142095697526739320795308135794139116962270337,16320784614417118129596414078710717528920280179309607966104321))) (.v (23083681675029378444428930,3471248963727066334084534029441,86183558698833675905)))) (.b (.b (.b (.v (155650004091467607170,155647752257293921409,0)) (.v (3530747230458534159918582497155,205512033946380217473,22667802130949894396084097))) (.v (189949695913288431235,189947494678359354497,30337))) (.b (.v (199461353305533738115,199459101488539921537,0)) (.v (25237348265794226098668290,200035588628837231745,17832008635699740106949377))))) (.b (.b (.b (.b (.v (9546636419,9546374273,0)) (.v (17567911505759628253595394,203782664884901321857,301809350825266189735897295776515841))) (.v (200616515614653455490,200612011997845953665,0))) (.b (.b (.v (3550515963594338899422825700482,3550477277377810917296542211201,0)) (.v (2550251571502143296873930440450,1049377588550052360750097808739675524731423823191169,2262869789763094582832293677566177917363026071770610386471537811000184802869034474700639036764896089110398304227800272449297627891916044057092520582972798130990186604269129318753491212006107661830088986652658310713233664889843470433138130689))) (.v (148446368944592556034,26861320061610951071423617,6224515073)))) (.b (.b (.b (.v (189663444671488342914,1554735027076225,15233)) (.v (3184082235960275535498249118978,136586184727707341033668656512825599996119863859259587713,919302549018181325124511380192658135656726492488961))) (.v (141528699162350369539,205800222539227774081,47873))) (.b (.v (190240252860960242818,190235749244152740993,0)) (.v (3397047439477495678700605572610,55467103217921196461962386089406770642049,7130482177)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (10989339266,10989208193,0)) (.v (202345145798513402371,1497563006173825,2555166232128207384287694168577))) (.v (184761573353841787523,184759321519668232833,0))) (.b (.b (.v (133458066124291981698,1526144251871873,16769)) (.v (3540610554006896916926908744962,18003060331146862414711079675576262921331242848689110340813441,52659741238715545807580644103068221326593))) (.v (142105267684208052354,181012295841004831361,34945)))) (.b (.b (.b (.v (7919116930,7918985857,0)) (.v (3342577058041747623632028741890,457579544052212368958827529819595393,1200689984483585))) (.v (197443690110254490242,197441438276080804481,0))) (.b (.b (.v (639970612355075,1200688759726721,8193)) (.v (3273245766692976197268505104258,206665003831327416961,59268925379274684095900018168405684953521876462888406733464604948531008999410576190842533261807147036980051848930162947030955484796425798424035295078085411788181037233627830572464991439640540227666671675139145451560532584487584519792135297964047996788305844255299031496277532444874472057104514727153537))) (.v (2867168226155089870270855817858,55211863533862529027616669576882756444801,43649))))) (.b (.b (.b (.b (.v (2911733614231690161682601349762,2911694928015164431356131414657,0)) (.v (3050383011939915935420957231874,1025993194387739856651638210584520518930100572590721,46534614499258824692188754046182666439425))) (.v (27050800697267308678375426,27050212703255925388120705,3590481921))) (.b (.b (.v (3406949486733081322930858906242,3406872114890327924470798504577,0)) (.v (2500735254403458628147401217154,5306154962926408598139334385055301015000161633931913413622841376444064866643432065,16792356729500946211262358687748970155775526748439622811112999661119373903168714274043501285141872480594229956935392778225137180647012968778135613577612869049952680218713695321138099607158668528256600410574458884498601857290382042354817))) (.v (2966241396809116091800304778627,3327644443504771854516164416129,6207733121)))) (.b (.b (.b (.v (170351985267115963010,170347481650308461185,0)) (.v (3357433244919308533855353739522,40313131475159023779937170171737657856017488408539714730415827080236018905729,384237855742894198208903951895664897))) (.v (205802474373988659842,205800222539814974081,0))) (.b (.v (194561335767477809795,194559083933304255105,0)) (.v (3535659587468461348655561210115,205800222539445891713,1002777824360705)))))) (.b (.b (.b (.b (.b (.v (1136930523974274,1136913343974017,0)) (.v (3129613630129427194482675577218,17827298417551799828046839538055808014879856371492974191905409,989582996959617))) (.v (185626150127114947203,185623898292941392513,0))) (.b (.b (.v (2040213852836466150896690273923,3362299397626579496990603889281,7809)) (.v (3238548613138803621347874723714,11998461335001382760627221239633473816705275793757273197752094605435946337627374129223955852249729,636694955067874625989246938457721583808627169718648167210025609669713225233200016463473717605451025561276314256428918250235195223666851643435010008822151812133289091922024321))) (.v (166893407670809026434,26483522960479746284243585,24449)))) (.b (.b (.b (.v (184187023530584844930,184182519913777343105,0)) (.v (3035561921071226924404878616578,60826598525983881978662070152690464402049,332314535580761335505423255705102337))) (.v (170926381136045569283,187065069969908869761,29953))) (.b (.v (196292778508893316610,1497563006134913,26113)) (.v (3520801435817238647333217245058,461473920200678376055176528268552833,31647120753338431410730564347088089520001))))) (.b (.b (.b (.b (.v (3476224449552922487734017596034,3476185763336396757407547660929,0)) (.v (3540612216571297805016301460482,18003060905841459171189587773554855183873684236373720022850177,6110536555235051494558134816918759369607371777))) (.v (202922475173861300866,202917971557053799041,0))) (.b (.b (.v (2555204918380185629004141058690,2555166232163659898677671123585,0)) (.v (3332637307717396159064399302786,17977952498905758644242029209045314197661357543168492613884545,668577632878182262483979891825625073498617726966655846260684360542649592570423243677490126809864660628485452123003247279786086402478371308611607911354677208539352669691728001))) (.v (181302712077679630595,181300497631515171457,39169)))) (.b (.b (.b (.v (201480769147362359682,1552535081073281,14721)) (.v (3015755069633044250225457503746,135436813072057923709330619021991723854277304410131610241,15291329393677401646313331446433638692743345975864583893687809))) (.v (140952337383239745922,171212262940663265921,33153))) (.b (.v (171214514771431029379,171212262937257474689,0)) (.v (201768678449005993603,1554738063800961,18889847839638507873246849))))))) (.b (.b (.b (.b (.b (.b (.v (424446838179458,424429658179201,0)) (.v (3416853497859597869980152265986,7593548020922728900787734240717937341490202241,978588484664577))) (.v (197731975458934130306,197729723624760444545,0))) (.b (.b (.v (3194022212914118439885668107906,3193944841366510694805146846849,0)) (.v (2669131820891385722270271286274,2326786856818234148538509093496684130373049857278506861813112718977,4831866494549862423325051263482517204238480811344639329705623854279885801448942593))) (.v (198596648997971478146,198594397163797792385,0)))) (.b (.b (.b (.v (167758046021128955522,167753542404321453697,0)) (.v (26673013396230578930736642,3545525441665976268196193445505,371257123501550820609880943254199809))) (.v (177267233924149716355,164871201262194042497,42369))) (.b (.b (.v (1209521142130306,1209486782129793,0)) (.v (3075142945841954350852307569666,91777,3488887027458535086881458721585305505539758633017569210208785698008995005948508835128205807501645058207339106370217661511846129238468705622995444149873877853139727031063842402284737886696373951387471864251538011833211919612238853803690635123896723463440969489650591645326358313777582903020545))) (.v (197442350897793728899,201765021465161426561,18160805097255338369))))) (.b (.b (.b (.b (.v (2753276911066815782016990451330,2753238225145435705070059656833,0)) (.v (167469798070927274114,59720652924741711611676930425024074159745,1015972098125953))) (.v (196002434876208223874,196000183042034538113,0))) (.b (.b (.v (2094685972133630320758627906051,3302880466967928698950385817217,2885825025)) (.v (3208841188143021289301470496642,137160889555198291032367650485116371270126947540299634305,57483858005603156940992970396241239510908244432067000163335722618629959039067858090970250118868733307746809989522841610610083265254563420696652194824436688104997740432212398552502241916822811583074934945676141938561))) (.v (3397048157316976954756611622274,3228610600413288421931033482881,50561)))) (.b (.b (.b (.v (187934374663264024194,187929871046456522369,0)) (.v (3085041177306384580002133070594,1043531481646779857004067923678850621725386601608833,1954900014700800578767443963576142246618032539835126597273222533889))) (.v (205804719556851446787,205800105992706504321,46081))) (.b (.v (186781413597142873730,186776909963155633793,0)) (.v (161705082796290392706,3540570923626055904652987397761,6711067265)))))) (.b (.b (.b (.b (.b (.v (3355840131,3355577985,0)) (.v (3253407180332624116009734129794,1049377376690931264281511722419159987019710304816769,137200590367152556161))) (.v (167179282908220647810,26710196551659687489212033,27009))) (.b (.b (.v (3312863247740095685859366686338,3312785876192487940778845425281,0)) (.v (3223696846449305259840964570242,91540987521954090440696711836577199475055748456024004166048043783583354021499096503010152065,287722089642404233178857001463636347033748023309758130592204868689243265))) (.v (3421768121639160093607616499330,3421729435422632111498512748161,0)))) (.b (.b (.b (.v (190816533308992925314,190812029675005685377,0)) (.v (3278158425344062419931383606915,17701757532214260394002425983771876641827352440040957067603585,111299752538515052453209269440719803095935103830616845953))) (.v (191967396524544274051,191965144690370719361,0))) (.b (.v (165163935255002246786,165159431638194744961,0)) (.v (171793205334255117954,3223658009102063906810616802945,5737981569))))) (.b (.b (.b (.b (.v (11391999618,11391868545,0)) (.v (3545549280327341406207519100930,3461345178980436595220876041857,1882497261775899380378715300778274981751040912053491613778703421441))) (.v (11976602784054036241187074,1554736167952001,91083182623286231297))) (.b (.b (.v (1541570080169602,1541535720169089,0)) (.v (3505986767431815585416933166082,465368222074517636691546293225610881,1520731844072012942058248135005089365837086912092931296831327348872423533428047860944826784801477699849247646705418698700561497480085334286713124937734982122193298072638963093459157588790273))) (.v (3070190619253324565146528689027,442002683186979933686534322767715969,104918889395411659649)))) (.b (.b (.b (.v (203209801759709216130,1013771715886721,15745)) (.v (2134300884530434039535945262339,308858855672145502484510947230976228198671080595181539383947876689460865,262702962942057696367343701050445874492281265259456882590592409670919425))) (.v (183610734304913964674,183606230688106462849,0))) (.b (.v (194273103198359551618,194270851364185865857,0)) (.v (146713809093172527619,203206109574195248769,19025500623790539265))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v (11744313730,11744182657,0)) (.v (2589906076240001765749098316802,460175628108144390444941865832874369,930210845459457))) (.v (171216766556346679682,171212262939539177857,0))) (.b (.b (.v (1526181447221634,1526147087221121,0)) (.v (3040513870158766347813810219138,26936873313554089189261697,10713518520188978479888240102474087422827559869749384058820315723409073181211141870186950723512449))) (.v (147293498000609165443,204935364285340762497,49281)))) (.b (.b (.b (.v (11190673794,11190542721,0)) (.v (2243237530141683212128369388419,458877776723851146209102576973193601,2614587240650304225605897563009))) (.v (182167414201368617346,182165162367194931585,0))) (.b (.b (.v (1183132829507970,1183098469507457,0)) (.v (2723561854734004772191976301186,206376771256135672193,7777215124318208027579301792224142168544467009669985398122298920448488823231670344528734897653309222611935935946666555185423691892059648039925517960850864091854550774757447260641036266615640457069779580997659280525107841))) (.v (15263665004597221909727106,1037685151734268827760565026459483241000031500820865,2000561689824853086482557175681))))) (.b (.b (.b (.b (.v (3040514436807579898206918939010,3040437065259974404926211232129,0)) (.v (3411864450173120439717881743875,198594397165693636993,1011574571698689))) (.v (192833796278013289090,25274557941179915081781633,25217))) (.b (.b (.v (2203623977833408232067579653507,3070151933069078822770283008385,2718051713)) (.v (2951385361066884383653996296322,1563913254452319690506617390887900228468110273060284767863049347770087940457422838872209463300866658689,976890044297160977565518912418514810834414535881531443518431005408442891502415413935599184743199828752199272878667991720345109303241373825))) (.v (21799191362396780694473090,3491054379851762427958323761537,87048271817638807937)))) (.b (.b (.b (.v (139222919921959055746,139218416305151553921,0)) (.v (3040474882229602007215570823299,2346532911505705489851599462562235771760007187785665039039639794049,34433002758665691812766083588635549040034480080853269356681261868739866011777))) (.v (190813813096841654531,194559226877063639425,45313))) (.b (.v (184187278616980386179,184182775000173015425,0)) (.v (174384679457288269827,3491054795428083439189071425921,6073528321)))))) (.b (.b (.b (.b (.b (.v (446437188176258,446420008176001,0)) (.v (2079827518231064474574901358339,203782678079091181953,44407838672124541120936025065182151716609))) (.v (197155437746269227395,197153185912095672705,0))) (.b (.b (.v (2228381758578443900124548966403,3179090127619704930534695258497,2449614849)) (.v (2986045944009446142132323883010,18053278294419149641391042372340348745421507979077416411941249,125375401786893466415104444942101441444822815063032997040290136497873615239406351948965667476850496690610230736116505417872868748373128487507969))) (.v (195428148957820537218,195423645323833297281,0)))) (.b (.b (.b (.v (155940534628580206978,155936031011772705153,0)) (.v (3456462025580885568237202712322,18028166056209520453256121296472403818025541937037719082576257,6534251990042643788493057250007938513659635457))) (.v (97715263060450884739,203782669279961459073,5033311361))) (.b (.v (203786733104432177410,1554738063763841,24833)) (.v (204649418726882844674,3525718476577115224489618237825,6744612865))))) (.b (.b (.b (.b (.v (2693852653547355033288730614146,2693813967625974956341799819649,0)) (.v (3426759662723608966017004804482,3426682291176003472736297097601,0))) (.v (88491717298879871619,203494423509724207489,3154262657))) (.b (.b (.v (2104589870288825243054834594819,3431630008956594815850948745601,2986488833)) (.v (3000866846007973192742782506242,2359697224159816503822689206945125582271095484717461582240429595009,2255408884634216081877150171824964611060533779694614451815666002370734705294287991485728590339021176167874588196749571876681910858722646250081875860264193))) (.v (158244185215198484867,158241933398204668289,0)))) (.b (.b (.b (.v (1552573685709186,1552539325708673,0)) (.v (3070227188934818212765438987650,39860812587491756443352764431316632423392564204094852947754825555115428231553,4498383129055184729849112457445246717363042046746718348873410228194971949241355649))) (.v (204940111993796737410,204935608376989235585,0))) (.b (.v (194273103192537725315,194270851358364170625,0)) (.v (3406950166435072110709887618946,58529673077733422337759843960917634251137,20353))))))) (.b (.b (.b (.b (.b (.b (.v (1543760110683522,1543742930683265,0)) (.v (2570096881887197561432624609410,3560380079884894544944009774465,2570019510353136879326722144385))) (.v (205514052683468014978,205511800849294329217,0))) (.b (.b (.v (3486141343415973475101096428930,3486102657494593398154165634433,0)) (.v (3208841188171270276278290616962,26867825413280012222949352741218771248954064996576236710462337085051333469025487439593491442636703258002497684865,418332611900922084244374633424986874894636151405833903965197922673650834679741387812523347487329757739510211119541544686209))) (.v (197731933680176514435,197729681846002959745,0)))) (.b (.b (.b (.v (176116854494385677698,176112350860398437761,0)) (.v (3550510750013542476202484455426,60996741656629949827763763948764105221505,2540310989456755453028944992257))) (.v (177267442834731214211,177265191000557659521,0))) (.b (.b (.v (1466805118068099,1466770758198657,0)) (.v (2708706611759046791408625539842,12029486465,1032388274315663636593482569289017855016118362207007730291883330440312546052190522577633729919981594622317806390345807206675987337635059160944776700493485169228418133430147816944471681389071773257642384177935384129308805192449))) (.v (3481227248747830130435147848962,60571369226622919068393949902986442630529,620146284715265))))) (.b (.b (.b (.b (.v (3466320815899826222039927494018,3466282129683300491713457558913,0)) (.v (3174215361488039530571227214082,983609490798140776517604485185033151529019181831553,47045045188934522880264641135922039107841))) (.v (195715838351987973507,1541543873910145,3221364097))) (.b (.b (.v (3010806747097563831013084648834,3010729375549958337732376941953,0)) (.v (2976104191440329398368931828738,2339950993711580940564352786585514457749660094805314117052225770881,1483747361186984347431389601946030290401316126818246684922754254924085695482858596977031842506460879272965606918513417714463102756798438299453890228139696459814147795970873619796834541261825))) (.v (2693853522482964102194804327683,194847424265031177601,7147259137)))) (.b (.b (.b (.v (156805161986266903938,156800658369459402113,0)) (.v (3555463001279792528993544325122,1049377376691526758423633269043905715245885019075969,49852375365272389511382313877353852454913))) (.v (104632178573102678659,196288604735809959297,19601965774174028417))) (.b (.v (204072984349403149699,204070732532409333121,0)) (.v (206669437077545204866,3550477692946061434017462547841,48257)))))) (.b (.b (.b (.b (.b (.v (3188067715,3187805569,0)) (.v (20326097502766452015760642,189659281893756177793,45768942178185357851993608173777678632193))) (.v (124520899150403243395,124518647333409426817,0))) (.b (.b (.v (3555466288146592848581920836994,3555427601930064866455637347713,0)) (.v (2570099148644724376268001657730,308858868836332613411442605952398215475845560276820612212852381727280513,429307316716341522012622510916089050039730962301871446379384544979355927100499813865769462397535559522305016317258584179585))) (.v (178422646906233985666,3486104206432817741681645505921,39553)))) (.b (.b (.b (.v (178710866286296313218,178706362669488811393,0)) (.v (3406944159536773101160587603842,135245252590951324932939392973522372066077532636510891393,111108269517742315856052398412175823603679916056337592193))) (.v (166316867755413122435,166312364138605751681,0))) (.b (.v (200326051048422927747,200323799214249373057,0)) (.v (158822717460981259138,3421729510998654348911874076033,5570206593))))) (.b (.b (.b (.b (.v (11727543682,11727412609,0)) (.v (2218477067086432427417572620163,3545525630560059098040006548865,43982466242370052320770582377775155525505))) (.v (142679562397380025731,142677310563206471041,0))) (.b (.b (.v (2931579226822835232721582054786,2931501855275229739440874347905,0)) (.v (3540612216610209382989795040130,61166884138174537553534810546016620862849,446914474322939347399117833451514178575872322844598551126695419127049141939506530998625266121307562895026155519048091569736199813180270416847226791339219007153883454389747421771502388114083484354060115593272193))) (.v (2782984223340307683821838833922,458877425146764348800456858812996993,875233754126593)))) (.b (.b (.b (.v (1550370669477250,1550336309476737,0)) (.v (1886709212116102571189783115011,26521301892536218582990209,615838318448608480217580970917852906489391073480245572842730303862039083169622278681857))) (.v (172943564960210256387,193982770518075555201,33281))) (.b (.v (198884940948804369794,198882689114630684033,0)) (.v (3367296190905189780386887267459,196000183042168782209,996180435825793)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (12012749698,12012618625,0)) (.v (2570058271832377889426059442307,59890814228307941257768579532081678451585,16472033958234482888816769))) (.v (151040622631359775618,151036119014552273793,0))) (.b (.b (.v (3486138510229548044624389882754,3486099824013022314297919947649,0)) (.v (3387138479268534935307795314050,1561726003727663998187445435299210407322088254539565260035102221448569323884497794651372278728446133121,2047048922730326417286150958449438216875764371907092727957068854657))) (.v (181304963864390452098,181300460247582950273,0)))) (.b (.b (.b (.v (7768122242,7767991169,0)) (.v (2733469114884400206845126788098,3555428848642022508069887615873,6489650499668947957302915104266981182514807809))) (.v (200325864110122507523,204647309832005788545,40193))) (.b (.b (.v (1442614201443202,1442579841442689,0)) (.v (3332637307737862837924411086338,206953229809449395073,1020821024890190240534771131825578756804044848815953145597596241088603628465139509465716976580361845306625215250974180935316060831519188097497089276315087173693850341598157733165039606400235243270533329068849521815261630567937))) (.v (2758228671571272887677745395587,58699804525612525509327646509214581580673,769681174722433))))) (.b (.b (.b (.b (.v (2807741739316919612222810231682,2807703053395539535275879437185,0)) (.v (3253446810806558081776684931714,59890814228466397280548935869226369094529,723501065607809))) (.v (85033108916046021251,1543742930719617,646533506810497))) (.b (.b (.v (3535692681517911370344528499586,3535615309970305877063820792705,0)) (.v (2693893681453234676641428690690,2362988258382291176010435855442018848448097234035526285850310824833,1475045179713599089607352330527002680555090033398849654506963457011011627812735291778874615492699227615425022950434851277599258494714063537498649487317707808283052109756593109573787285870337))) (.v (2421505845213263939634167315971,204935608376553034625,7080148481)))) (.b (.b (.b (.v (2723562081422296101538798767874,126824582701465613185,3841)) (.v (154211106209478780162,135628383783709436280979920951076117281493383867900572545,6801863739819442634220474991698428497922008321))) (.v (151617041605459358594,151612537988651856769,0))) (.b (.v (191969648305198363523,191965144688390992769,0)) (.v (144699475209807509122,3535618899010626794705513542529,6341965441)))))) (.b (.b (.b (.b (.b (.v (646548371540866,646531191540609,0)) (.v (3505948082086036735190007981442,3505909395881616764225431210881,42369))) (.v (199462820049280461954,187353234370614954881,27777))) (.b (.b (.v (2659190597192727113516223712130,2659151910976201383189753777025,0)) (.v (3347530631265664524042453277698,26942979349323114273783076717847593246309034489512382128502054878559177486236963688628962280860047019286108261249,188357235323282138983321687045074833032954023050985481539228070016681413083377306396061930026501873747516417))) (.v (151040622633289147522,24783463244305570759625601,25729)))) (.b (.b (.b (.v (166893260335143594882,166888756718336093057,0)) (.v (3416855953523315794104486770946,1030377900007545272470578246604777308572200409967489,157377077341579294977))) (.v (194561370958124723074,194559119123951037313,0))) (.b (.v (203498381782068521090,1574529675717505,26753)) (.v (199461265360239880962,26521305351355707481582465,27393))))) (.b (.b (.b (.b (.v (2718650971106453656454855793538,2718573599558848163174148086657,0)) (.v (163434522226765112066,3540573530387630867542878395265,1057753036661505))) (.v (187355486207842098050,187353234373668412289,0))) (.b (.b (.v (2634432400873964668143073123202,2634393714657438937816603188097,0)) (.v (2287846061801420513040744722818,1050839101338096147896687383642388885761002135837569,3390091350468786177636604373949529090588043966531170183303824455235853365995774241405700163744910928490300279319572361927728599088515273861138769839848773613518411925339296575240261484597636806563856527745))) (.v (18247940926402053959715586,25727939999947479218051969,126248049376009259777)))) (.b (.b (.b (.v (1554772021099394,1554737661098881,0)) (.v (16283722682260996762242306,5283922372935712889772911788909584446919249535481410716043379518154305916064971649,2070085785664609961251264152123554395043481774794563663625757789441))) (.v (205516537561509968770,205512033944702466945,0))) (.b (.v (187643881496091458435,187641629679097641857,0)) (.v (3169227862210309468269691941762,134478975590073068057808875635279119429741770287377218433,2287768501377314262650691138433))))))) (.b (.b (.b (.b (.b (.b (.v (1101746034444162,1101728854443905,0)) (.v (2396745948824411124392905701379,198306056838093932417,2604681189207827030667002279937))) (.v (206669437072025487234,206664933455217985409,0))) (.b (.b (.v (2223429431735018582862153000579,2881984707085584744574693296001,2382505601)) (.v (2555199667073206391181492377090,207241431597359253377,280604090602304280817720008722415133826162507321075519035067208503874263993621295052934130193013574806475564476263460249818034798709766424784027924561584608769))) (.v (200902384237261786115,200900262163730581377,35841)))) (.b (.b (.b (.v (2812732903215606158242328350082,163718099436539357057,3457)) (.v (3510932294301548928295973958274,5328387157137322731892296564878643621382915143626441127432168179749232422445852545,113023812945148560870053967413254264997282373255255175809))) (.v (185051945556464936835,185047441939657566081,0))) (.b (.b (.v (1420625562724226,1420591202723713,0)) (.v (3352474608903180846499327387266,92033,90311573044062848206114685071834441655337039758682985013265701955344573343849173109512937106470692264731411239961840547000021810380378249090970270240798045917671960824168068848371122079762437125023278777912553377495620282338054536332901833556082389958308437740889729))) (.v (164584105608818852739,206376753661617563521,20754896074941006721))))) (.b (.b (.b (.b (.v (3248449753303997750582914193282,3248411067382617673635983398785,0)) (.v (21572814071779620643276290,3545525479444908078376461473665,307650838300140681817711515673953793))) (.v (192254833035332458243,1442581535954817,38657))) (.b (.b (.v (2099637770119279333911560598147,2926548395083160177570887128961,2919379585)) (.v (3273214901075351109984707819266,1046454496071559045787321554521683595542857982891905,2227055010713143371703251489077073502190283203272461562293784224342216445959681222301694459532111899592655038240413634682747852759480158921873087303820288087612012159747032567893113562486906005961832009236990564208745412065547177382786512641))) (.v (24406221279459434020733954,3496007840080725821021260797825,6727795713)))) (.b (.b (.b (.v (127402980826056898434,127400728991883212673,0)) (.v (3223735569558451369985188450434,5306154567149646547426249901003880881258338299842161978185636252003106441281091457,597382741649673842351054093924994725616411013099377064620803713557868335580397185421441))) (.v (184475590379021055874,184471086745033815937,0))) (.b (.v (191967126047687079810,191964874213513394049,0)) (.v (185340085790967121026,3530669858958485051449370933121,6761399425)))))) (.b (.b (.b (.b (.b (.v (10838478723,10838216577,0)) (.v (3139554966843792682721405731458,1014301047483005077513960524621550039077775697186689,1040162243117697))) (.v (189086317598025719683,1539341193219969,82436574805085003649))) (.b (.b (.v (2248189479235565764296422337667,3367255993544934455115365109633,2650942593)) (.v (2882018481701146508770440253570,206131998331906544157064806405991153975766743152033848495371483576086011187061169490675326135549626966822785,430219604179948472937051831591331858590326920306040133124387837638154445646831199209916784268806569138019308876107565865159061744704040394637585263318891569402357009658360027397449679179349647768363436100161665))) (.v (3555505011552038358231814665986,3555428584182581641471206805377,30465)))) (.b (.b (.b (.v (176404812170933972866,176400308554126471041,0)) (.v (2857263345791474946625637854722,5298744043051894277577485771608832801951073563040399514704397644665369585336397697,257526692674450772657984726922240648883540690468585422686583459623874049))) (.v (174675693799616196482,174671190182808694657,0))) (.b (.v (195137754726763229059,195135502909769412481,0)) (.v (3065239048000642147639370347266,61081787584737179243051126511156011921281,738894614262529))))) (.b (.b (.b (.b (.v (11039678338,11039547265,0)) (.v (2515590421255333759701181942530,458877776724380053849107828786274177,5809474453337970133964563510468182416505850625))) (.v (159111095171472989314,200612011997527187329,40065))) (.b (.b (.v (196580296401141128834,1541543924227969,24193)) (.v (3154367670423843459879703827714,27163553534142634774454145,448353972531268031595501162922828368437034613862195225126630179462063814803221695456142342094046145992043169265527308164435427090383959515992269333964288126961082283042778221772483313417806126573839542513376305195814175783046718849145196409289556622723574255690884725990276067117525830261476054273))) (.v (3446564285457012722093709888771,3515814956281567154539568750465,6744608001)))) (.b (.b (.b (.v (1497594295893890,1497559935893377,0)) (.v (2995946706769242952506318139010,136969323227917886067305862160978755293053603497692577665,116088918024833183584212704262340564428235818116193595009))) (.v (110397406208246300803,196288580544238894977,5083644033))) (.b (.v (178134447313807376258,178129943696999874433,0)) (.v (2802831611577278842580865680259,207241396411477196673,1007176290304897)))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v (11442323714,11442192641,0)) (.v (3114795561562316912467007276675,185335766878104256769,943404783666817))) (.v (181014547671252500739,181012295837078946049,0))) (.b (.b (.v (2560154675894516827541276606339,136047996516675240193,2164408193)) (.v (2664140695057557188626818014978,40143512000121528272685027682388812029429647036753590655527557690533582422273,4550258267729032693992331249084360392501899256807627472461547972176578418797846273))) (.v (194849676099859169538,194847424265685483777,0)))) (.b (.b (.b (.v (11828207874,11828076801,0)) (.v (3421800309249905239991983024642,305407962752469554966620467323390150218834082923956336349612816279478529,6143987417799004843219726825482966673427409409))) (.v (168043523220349283587,206088503490095784193,27905))) (.b (.b (.v (1499793805697282,1499759445696769,0)) (.v (2173913983533896584381231149443,27050215297393086370636033,133611535559789723219829290573368030918240705690340674582362872585170921847380126482498978145871533460022073297928321862104982583544166283470428859737841813888708372359664051954638319766483828557559893700863928066646642617558905217))) (.v (2807782880606286423758762962435,60401235831682014079018142657715294626049,5486308865))))) (.b (.b (.b (.b (.v (3446521255237193639575029158146,3446482569315813562628098363649,0)) (.v (15830362529450622963812866,203206164549977968897,271953416109083744773655937071319553))) (.v (16358951674903438639368450,26445737110766699321397505,631137894533377))) (.b (.b (.v (2758267394653325927407216382210,2758190023105720434126508675329,0)) (.v (3000863861129652347083688398338,695488306246825895503448025599401488694965673531266950514311704737491816145240188997889,3304906925105542388282566461465637445616117306070273233034957008845652877281113903760768822495175574905961869597625857))) (.v (19230482246904552932901378,26634631193851633925804289,142954161373697)))) (.b (.b (.b (.v (172655721629163598082,172653469794989912321,0)) (.v (3213791474952663246220221092354,7794256088848707798945068462297151427204821249,4372400487870629108180305174732015953206619724538198988553597902932937001773699585))) (.v (194561478706237583619,194559226872064028929,0))) (.b (.v (178422646909035770114,178418143292228268289,0)) (.v (159975830281097883138,3332597752610225744920994574593,6056750593)))))) (.b (.b (.b (.b (.b (.v (1013788895873282,1013771715873025,0)) (.v (3555461187868004663763589679234,59890808387122528475255995550591889901825,2619537791889408591927712041089))) (.v (177557911795384355074,177553408178576853249,0))) (.b (.b (.v (3179166932453932574271200446722,3179089560906327080990492739841,0)) (.v (3243500070989549850606835081731,2366279116845534123255281678854553287873325570990715664126810736897,637207839299427405545977114311043972109411830869044725302710335763335442812242682323457))) (.v (205226092772312140035,205223840955318323457,0)))) (.b (.b (.b (.v (154208784040753244418,154206532206579558657,0)) (.v (2921635774446205767479552392450,3500959751369447658154713360641,1951608930258830153366264307899276509812514694364032767245429128449))) (.v (155361819897102772482,155359568062929086721,0))) (.b (.v (897256551357571,1251268257540353,7297)) (.v (3094984214146183016667867805058,3505910982599637424338647574785,910416784029057))))) (.b (.b (.b (.b (.v (2966198102136774151100153862402,2966159416215394074153223067905,0)) (.v (2302696506816870134315445656706,135436821841067747779820667011380317531602599957097552129,96932519151929369959551978573661255681718048441021635713))) (.v (175537763706040785155,175535511871867230465,0))) (.b (.b (.v (3431704811514351386025942997250,3431627439966745892745235290369,0)) (.v (2812731089504635186772510510466,2346533062158254340961807421351880689692025814702951731877856368897,294038325494497207329854594126552453886312900089264436872644977619670903812956830058136991767213186338372211873127349442724759276847565358529446262157797207631086507186798914634414204029661146229596111455860790346701105622136678059449953581927809))) (.v (192543791307559412354,192541539474023307521,8833)))) (.b (.b (.b (.v (200614263830459332866,200612011996285647105,0)) (.v (3268263972326797731260698858626,1028916275714669567838942022857553018148807822752001,79445992192204212851625294352522880272430377010264716398713423758367813765722569334375715969))) (.v (198884798010900134147,198882546176726579457,0))) (.b (.v (176404924319190644994,176400420702383143169,0)) (.v (3288108942702041250150123719042,59210227427144994133705814643923832994049,5352081793))))))) (.b (.b (.b (.b (.b (.b (.v (1442601349940482,1442584169940225,0)) (.v (153055992281739717122,25879053133037850134250753,7734454785))) (.v (179284993894739510530,179282742060565824769,0))) (.b (.b (.v (2193722233121428704099041682563,3035488894170535509076098565377,2298619009)) (.v (15376673505532588721582594,310152936403177848411752876100950570347824808636639953675107361431438593,33811083375802875706481061974758576362096225831562535728607433575750116192769))) (.v (185340118778178225410,185335615144190985473,0)))) (.b (.b (.b (.v (3015759489504629931702739016834,175535498677727667457,7297)) (.v (3179129531629597049241121102595,200612011999355938049,6523104680019728729546240380846011740319816449))) (.v (166025925980064210947,201476777893494433025,5016543233))) (.b (.b (.v (203210611001559114882,1550339581043969,25729)) (.v (3520801435815218672966945881602,12063040769,304280467292983604255283638335849861738453806184529225213475682360474463778526193534476008408051612257594172105572025409909558477280183707114624827156325288966363237578756167670698140063743637126046486442356274235963055668619804286101408595459585))) (.v (3560457451394165118919479050370,61166881541877551174554907016075636040961,49281))))) (.b (.b (.b (.b (.v (3070186765478591787132447495426,3070148079557211710185516700929,0)) (.v (3159360080750004327839902759810,3317742887709934028491260630273,20892196945241850786249601))) (.v (160840347688041211778,24405645967219559871190273,26497))) (.b (.b (.v (2084782338529245004027406987523,2966164025295233699862060094721,2835493121)) (.v (3382187625497930086760153626242,310152959440467627912055215625184230433768709010127043422623335761270017,17007610778633451943163953921026524844102052961533452124172870393760798742446201225271079223386219597909539186240839576058398210885464528887579031169))) (.v (3347491945966292860026510300418,3347453259749764877917406549249,0)))) (.b (.b (.b (.v (125099393996047136002,125094890379239634177,0)) (.v (3515891383336854799787237972994,18003060331155631424534809870276534755195976634522014272664833,857919134582947969279980321560577181563235875298305))) (.v (139222825366593085826,192252974844508026113,8577))) (.b (.v (187069536203304236290,187065032586496734465,0)) (.v (3337625184219517861243193294978,60741529881345160421543065847368817767681,824657175543937)))))) (.b (.b (.b (.b (.b (.v (1552552261061890,1552535081061633,0)) (.v (25879634495430608357296258,3312790107514714588359361236225,299213242009135556298176527994062977))) (.v (205225657378793753858,205223405544620068097,0))) (.b (.b (.v (2055070455315421957836128004611,2862174152995314521726502718721,2567055873)) (.v (3129652164266380564015322901250,1548602315816179551355513903903945170329009051825795814109958610900465499430818619523023025901421153537,83832774850468640668978706159578009023107025178381926276327576241734318005147958347079699249846061412379748224854582994199278312504020363060796635978740593186598271337071735089921))) (.v (2911772299543746900132192620035,3426679759981227529154624408833,36353)))) (.b (.b (.b (.v (159397093539506957570,159394841705333271809,0)) (.v (2768166532899743335071374259458,2356405963957081853553572434384008789685371175060819897057810787585,1971354507882929893305775531354094122570404226311496701666771744001))) (.v (193120307037457526018,193118055203283840257,0))) (.b (.v (206093007111265348866,206088503494457847041,0)) (.v (25237394959618739018271618,3198899737239272828762511830273,306352764080369013083059977556462465))))) (.b (.b (.b (.b (.v (11727543554,11727412481,0)) (.v (164299301317090000642,3431633900234999682913498504449,1130321743625985))) (.v (204649599051420310786,204647347217246625025,0))) (.b (.b (.v (3382145766445458716772887049859,3550477277372046285587842489601,3103929985)) (.v (3352479935809531651799956998018,8017266092972535278339154752276009507178634497,446914493918435214800094031998237877519733358058610693020970189087226524473436152218398009547379311199721093563312110434323517881873402716647481072620794781477345723606141314329875864215083792623368443160315777))) (.v (142969993995625993090,26521301604327831808171265,5117219713)))) (.b (.b (.b (.v (2480926324482710853808086727555,189658835485609573633,2030189441)) (.v (3198929583115992246069707940738,40482749224720439777134772165439929948484272047340634185834786492189346315521,80591843384357996977156113066497519970077108831261721482206954431709927601363721159140582273))) (.v (173520511715896638722,173518259881722952961,0))) (.b (.v (198884940950716841219,198882689116543286529,0)) (.v (145849104770477195395,202053282628041374977,17007874796488360065)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (11777868546,11777737473,0)) (.v (207245537188642209666,27163536240190320078422785,8674000769))) (.v (183322668855472849666,183318165238665347841,0))) (.b (.b (.v (2218477029307502816243061506435,133453901141110833921,2231517569)) (.v (3515891383312352882467130465538,5313565713176702907554716365779743844266098227491718486685907824213158893055066881,121261096321005648214166576131675219969932763081218350337))) (.v (205514285777013752579,205512033942840197889,0)))) (.b (.b (.b (.v (7919117058,7918985985,0)) (.v (3411899546797071961615015102082,17827298417540107870702011934646546640784994941784733694239489,46534610604719267914337383970658249229953))) (.v (185051373810200387843,206088503495447716609,41217))) (.b (.b (.v (189660720065786821507,1554731419984641,15233)) (.v (2773077831809620636711233280258,1581126846210817,17612093483911229252600138549468865345524212320151535422376692125695904376633879005672886888504993406138694461994055152123031940423193771314465220878138037135529829938370349187436709712617990010945445235774256029662213323391994947590401))) (.v (2674085394151332367483917334019,56062605148433560393843820920564034495233,5788300801))))) (.b (.b (.b (.b (.v (2862215558957706758021127213826,2862176873036326681074196419329,0)) (.v (21572782363489366469641090,26672403784800248199844609,17492067424227800125670273))) (.v (206380162157495198467,1543743148823297,84454209428513760001))) (.b (.b (.v (3406905587252238514968125124483,3030538342947572323100957758209,2768383873)) (.v (2604721537412008912717246517122,310152952858348964807899994468124070539178521944530429107021840063353601,38016549237987149175516168827543865995009580127161310035427153939937273746050819939250737455177927226945196792348531781295377620841219117941097771206942574705266561))) (.v (3520844314612349386268623688450,3520766943064741641205282165505,0)))) (.b (.b (.b (.v (178134449514860655362,178129945898053153537,0)) (.v (3441614036488276587803517952515,5298743873436301508603725968704850201298210801053198827463387964832572802246849281,3015682117996510297915060822529))) (.v (139511044747544539651,196000183041766109953,45569))) (.b (.v (206957625666047472386,206953122049239970561,0)) (.v (3203928226664710205269134955522,3337549474981805908697762951937,8137102337)))))) (.b (.b (.b (.b (.b (.v (1497577870854914,1497560690854657,0)) (.v (2030310634463101637062660859395,202341513004394416897,2461075119993697392794510960129))) (.v (149597207972633021186,149594956138459335425,0))) (.b (.b (.v (2040215023687052990122836764931,3362304044483909807387665648385,2499946753)) (.v (3124656845294507593318659277954,3541320765978373948043058552929005935843550281830315139005502653488704661633812897549932922961231687764757223385025281,423497249565320052067489139122378462192404758805094932581457409438371683703359062580414984039068191427181622272439743562881))) (.v (136338434749320554114,26067933092645232154168065,6207727233)))) (.b (.b (.b (.v (2664141110646272372112863006210,127977458025896225537,3585)) (.v (203208233840240115075,3491056042155893524990894746369,1013770289823105))) (.v (187643844129372678914,187641592295198993153,0))) (.b (.v (200039283016696358658,1543743148813057,26369)) (.v (148734663092636793346,3560380873250245924585138744065,6442629633))))) (.b (.b (.b (.b (.v (2822601742466115994330681711362,2822563056249588012221577960193,0)) (.v (2267997993203275109095304475779,26634644452791987200006913,2594778839980767553094313718913))) (.v (198022305887480617730,198017802270673115905,0))) (.b (.b (.v (2114493579499496988893866505603,2693815705482493393343436970753,3036820865)) (.v (3124654767454406011485908518146,137352450036282588893418513497048165890669992424495078145,17257351996431049354198303812781207385675205756575865121000107019464415325656954880145652901308049979639004463496843143219293507238000918933337687297))) (.v (15339236415254169490164354,58699802578501201443143930871374124604161,2010466985751816006823063980673)))) (.b (.b (.b (.v (2208577891350180533018441431427,201476186350081424129,1963080065)) (.v (2783025855415100041965202726018,309290231274016136566495802433539915256165719626912936552505086398642945,2070085735444731059307265240066898233818007396137521079755798109313))) (.v (205804726154088987395,205800222537281616641,0))) (.b (.v (178999123053797341954,178994619436989840129,0)) (.v (3382192876833735137347907246466,58955027983693990116255664829991978466049,22913))))))) (.b (.b (.b (.b (.b (.b (.v (1499771458291458,1499754278291201,0)) (.v (2872156896014201828079923788290,136777762746945092697885574005102641217168392467356256001,127112632757173516801))) (.v (181593275599553857283,181588771982746486529,0))) (.b (.b (.v (2832541605841050081953304692482,2832464234293442336889963169537,0)) (.v (3560412418878275149925372548738,7963254677638800493297255512091822941103933878544007233103672412927363193174949481775646233900716273356993067421936699234588836448001,124232167333046867143671906000566838225160246544285095469234017984809921339111780515618508302086032002384665095742715992766359799911054024267393))) (.v (181593275604436174594,181588771987628672769,0)))) (.b (.b (.b (.v (198022195934757529346,198017692317950027521,0)) (.v (202056662534485976067,1574529373775617,112832340154686574969169898381572208233429909341554746369))) (.v (137781783453707301890,189371038321803962113,29697))) (.b (.b (.v (1543770797926146,1543736437925633,0)) (.v (2906817932615520973172414618114,91905,1036726014913772043487107561011371052179731378385337698033888352661143953890824151989831219094185131631086210505487249868173993406715695836982545637947708305748304547692066433297943002223354354026216789046683527807517333789185))) (.v (25237338468888322582644098,202341442634660374273,126536213783694673281))))) (.b (.b (.b (.b (.v (2877068270472141026133811795714,2877029584550760949186881001217,0)) (.v (3154411305151538663341093623554,3154333933603930918260572362497,0))) (.v (192257080435404972291,1466776697345793,3389137153))) (.b (.b (.v (2550252327085678403131061720834,2550213640869152672804591785729,0)) (.v (3327723061757128596683598730882,137544011978857373117274343980182516966780717920701077249,439851274163101206568957821266134358708607989739927396949570269081361893232280675312592736468675981651715843097780105630100423191787946225974310888059900070564497508162711673507196176923123515000289374628877953))) (.v (19117148910064802155856002,26483527860543474263840513,127561048916097)))) (.b (.b (.b (.v (3198930678707610543123681513346,123942195375538059009,3969)) (.v (3085046277488991517395128701570,7872309802970344037059369343025304433959581441,35111486697932586011029053259600842891003052201678582046789745939016642089601))) (.v (183896290666454875267,190235749239606130433,31873))) (.b (.v (199173158113183692547,199170906296189875969,0)) (.v (3530743225886280333502083139458,60996728675744199650470401555632843060993,859841816070017)))))) (.b (.b (.b (.b (.b (.v (9227865859,9227603713,0)) (.v (3293059380511829895429111565826,1009916475669031985591722711885610340983237198941953,19985488456767458129366529))) (.v (24859611696437310244807426,26710201739977984181440257,3556926209))) (.b (.b (.v (3367331853922006483161928060674,3367254482374400989881220353793,0)) (.v (3104885467969259141798979440130,91286364824290456503914925792325114378604192643349722382319448555224178816628519941058023169,7380084794863487710689771059674084607067605064517096312786213305972060810191702394317906318336505178366853110018979889379709665917316371615344307056341043639470929350406461668438945786234367207619789685164193423502216705))) (.v (2678999300112742101222437449731,199170866712915660545,6929149953)))) (.b (.b (.b (.v (127114735056624955138,127112483222451269377,0)) (.v (3278199529124285312855064191362,7827706100718426592420896622145917473760947969,5385756381281024095694589681495444675060965761))) (.v (198887049795765448450,198882546178957946625,0))) (.b (.v (169775704837420642050,169771201220613140225,0)) (.v (159687437176973600514,3317742925490595300091145416449,5805090561))))) (.b (.b (.b (.b (.v (11039678210,11039547137,0)) (.v (3540651468920417091132793866498,3540574021519797954672062570241,8590117121))) (.v (137205137966002117635,198594397164485648129,39937))) (.b (.b (.v (1339249069022979,1339231888891649,0)) (.v (2575010825352279366606573160834,3560381364385295374850675924737,2282405187021133269199853422607921749780047175020971789598672179245047190516514850710643099548359824212551033247881489623813801333646709029031624192497530288814648850026800508816127776598374918026172281940895754187780865362050831223294675329))) (.v (169487397509178628482,3505911549303503319625669730049,5503097217)))) (.b (.b (.b (.v (2079827480452134863400390245763,203205590597006147329,2097298817)) (.v (3169224386501596315990859600258,40595823985993083280249391543135147332094055489774901768228412429501385096961,2089832066331000352893384335357187351813211800940698941324250993025))) (.v (199751246140196306307,199747382444038471425,48513))) (.b (.v (178134447317967994627,178129943701160623873,0)) (.v (2926586174310175400611270655619,204359011287139811073,18512093973510133905522305))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v (11006116354,11005985281,0)) (.v (26521891904619829470194306,466666226963375762402787553125270017,147288642538671598209))) (.v (193987274138574029314,193982770521766527489,0))) (.b (.b (.v (3436621966109091539818033587203,1341424956228097,2197955585)) (.v (3238547782305518828164913437058,695488343300690228638047002969457844567857560495496251474267575503385626925880442044929,23598627762638834420107386060963970958243112050025503469491607464928684060825900192974904186671194788493470603649))) (.v (190528289721739952643,190523786104932581889,0)))) (.b (.b (.b (.v (11190673922,11190542849,0)) (.v (10767646700544582517926786,1537145475113473,6456197765527312321306380881812036881886620545))) (.v (181881472991262712323,181876969374455341569,0))) (.b (.b (.v (1539372633973250,1539338273972737,0)) (.v (3505980194131138242261901650306,207241460185601106433,26424980819811359396617776657318818037260986561294768564963792032306479771399562988327482366057902660449072821413357011592341442248189313405453208696456984124287699635460742638510215133271019049068929))) (.v (16774847643401804421924866,201765021465513746945,2233299290754396771880519469057))))) (.b (.b (.b (.b (.v (3471278922593552011355727729154,3471240236672171934408796934657,0)) (.v (3035528373744632569322312854530,1044993005584090317285929251870937631930246026695169,147577187373722790913))) (.v (177557911795317238402,25727936541081810663281153,27265))) (.b (.b (.v (3005854306913883986642327720450,3005776935366278493361620013569,0)) (.v (2743372975471647708011752082562,694516994032963783145010436036497355257439869326632122118329056772449470343293828289025,2196487404156674066200999793047361777647641759407248397398318371820579598284653483331978807592811236505957200942907930812332433274300271695521884793883777))) (.v (2941445195202819973754703368707,2941406508986291991645599748609,0)))) (.b (.b (.b (.v (135473811790619881986,135471559956446196225,0)) (.v (3203922106436242730683019309826,1043531526248440395897831591359540104792882655998465,857919301842109943881932073153124027404717788377857))) (.v (196004686656442774019,196000183039635403265,0))) (.b (.v (184187278615470567938,184182774998663066113,0)) (.v (186490927020950074114,3367260035926096305923322737153,45825)))))) (.b (.b (.b (.b (.b (.v (1440397998164482,1440380818164225,0)) (.v (2946433449797185885490364320130,58614746265929003177934279408941288065537,133742085339015711105))) (.v (177846205942891710978,177841702326084209153,0))) (.b (.b (.v (3129652315465406873848571513346,3129574943917799128768050252289,0)) (.v (3154372619802009491093957515394,27018133285361841806479454004364615255178365681073736896335248213450668496259809171740709418145434995108130015745,636694947696741790019525128639095025395825018200392377736927168843523824318841355160616055979091355639168983679482449829858170029658517713089989571817577743076951399432591489))) (.v (163720349070314070402,26823532194234694098930177,5486305665)))) (.b (.b (.b (.v (166604966187233585666,166600462570426083841,0)) (.v (3223729978512020080747520208130,5157938770579020850766384480617379065188739499026984412762747178071134325346347521,49852383153484948213047269621768590077185))) (.v (146428901432049969666,146424397815242467841,0))) (.b (.v (132881589980151177730,1539341193210369,25089)) (.v (3377199673070741057187698974339,454983459996280337384317972897786369,7329463560453298956934785))))) (.b (.b (.b (.b (.v (2797840372415587919991847393794,2797801686494207843044916599297,0)) (.v (3486177309204100554058962857858,3456392852132399561153374788097,158818176441803501441))) (.v (18776781408445989766178306,26521305351127007167158785,1520240161231762502582314083841))) (.b (.b (.v (3134599315436781255750458825218,3134521943889173510669937564161,0)) (.v (3268263972327085710946504953090,310152959440492736127436281230490594749293008671156557513441497508436481,443703927459742269030838334492015950125751614622050523357282489035388009526857112709811217150397849599281537809691245221385694439791705611567640474828424743054849379414466773089140436651327252531277989433986305))) (.v (185626150132215372290,185623898298041686529,0)))) (.b (.b (.b (.v (3496041690174599058789719481731,1260061112547841,1929518465)) (.v (3520805629275213966281093306242,91540994321302624207157335458057714263000569559418648401198397379565053401775375553489222145,15617743281592666904827819531324384439841723352972751104268161))) (.v (172367086614428935427,203206133762494740993,5066876161))) (.b (.v (198308299871376275970,198306048037202590209,0)) (.v (26710792040338150390000002,454983549128076531838871289116948993,661928213113217))))))) (.b (.b (.b (.b (.b (.b (.v (1574546654365186,1574529474364929,0)) (.v (11032099800068025353647234,466666241818542893572909504185697793,1896573857616077908491062359169))) (.v (197731975464504034819,197729723630330480129,0))) (.b (.b (.v (2698803167291143777073855088130,2698764481074618046747385153025,0)) (.v (3441609956623042968858967436674,308427496525471091864669466736385154273506866482728548614557201103799809,123176744977555623839386712579569622162124231760777735553))) (.v (163144020260580279811,163141768426406725121,0)))) (.b (.b (.b (.v (169484642132687201794,169482390298513516033,0)) (.v (15301112759480922514270466,3505911095954591581882852517377,14437626125532420150952935061632889881646244725784397440231681))) (.v (199173118546888009218,199170866712714323457,0))) (.b (.b (.v (1440420446234114,1440386086233601,0)) (.v (2575005347666566338858342172930,91649,305133999187572008071174510302841441605114803648775713734813085141158976486701275018857251751625404415530856877849865511692114764458858518622921988411933931936888750676904236885148888856052120805788993667346036196925304697867226520850383520286977))) (.v (3055335867716631982423239214978,59295291528365504521001133474674313979393,51073))))) (.b (.b (.b (.b (.v (2674046217363540156745114850818,2674007531442160079798184056321,0)) (.v (3005857367060978003310763454594,17626430778888233352397959326302164007506677085181137786181121,5385757317085441936816469022392616670285934721))) (.v (195713590952032900483,1541537532122625,38273))) (.b (.b (.v (2094683327904700797615872418307,3302878691309996449443080197633,8705)) (.v (2951345277577233243466509863810,2353115105496137662773640535632246493314642921273037126348728129025,25527961651150930493001267226789062498780642991630049077873227063292667490669891147297515103338688453444368086722649533970317610526222466548287047146191134971106336150556173266206030939509652386368385))) (.v (3550554989236715689876895730818,3550477277375793304664872769025,35969)))) (.b (.b (.b (.v (162858004283532916226,162853500666725414401,0)) (.v (3317813497055860946726472134018,309721547636994557153729353249294613771108055821478673354169022765282817,47385343781986164920345271028947863350657))) (.v (13752226128456095252218498,1497561177437697,104630025695696913025))) (.b (.v (180149860944870536706,180147609110696850945,0)) (.v (158244062085196988802,3520762749608204824331180766721,7298269569)))))) (.b (.b (.b (.b (.b (.v (9026539011,9026276865,0)) (.v (155652315265160752130,3535621127988359401813808713217,1066549482007553))) (.v (199461265357505203714,199459013523331517953,0))) (.b (.b (.v (3288061832317514630401754540675,3555427601922859109251941551617,2600610433)) (.v (2218521306565555983129233361155,11981773936285193349143680321970661946296485136022365242860012026704925350776757469931361639026177,16657971701854368898371619781671172867510856287732772337742353046415018097705476838818791096389115240715837755967925100632860126806898798837729757441))) (.v (2649325762225088459303041658499,3045392830056239727479665905153,5553417857)))) (.b (.b (.b (.v (3278201908898386207391143436290,190811561278757285377,8193)) (.v (3288104824737653634538280331906,1049377376691526759721811471018694707106005924392449,112066007616132820944960783498357894204810810684162058881))) (.v (189949381470192970883,186776887970691722753,44161))) (.b (.v (200326051047147990530,200323799212974304769,0)) (.v (206957625671114202882,3555428508624429938069295263233,40705))))) (.b (.b (.b (.b (.v (11391999490,11391868417,0)) (.v (2461159594007301188033477624578,26521306792511987041639937,6366995295127534080060909740040619102218371841))) (.v (91085337699732029699,203782627501505945089,17584339946871849217))) (.b (.b (.v (133455655978546905475,1526143043919361,16769)) (.v (2718653087031587974005072869634,3550477466278811388323198885377,2288143040455157432187385050718097546366143276119490108267093622176927962219432243256736137134872460368679325144359791597680721246105312923203333697714433))) (.v (25879584055451235083748482,458877771772090968891259431371857409,3187803265)))) (.b (.b (.b (.v (2584913590019325851725717709059,1147910876184065,2063737089)) (.v (3144500380364909930276788113154,5232047516956963852039187797505549905683797264315552669157023639487897850823785985,1388931794714309001937173804593705709602917352904762542954937191491253957825654867368516485169241263873))) (.v (197734194279488994818,197729690645501754881,0))) (.b (.v (153055981285734252034,153053729451560566273,0)) (.v (198308299875788695938,26483524690088502841507329,8405559681)))))))) (.b (.b (.b (.b (.b (.b (.b (.v (1552556539249666,1552539359249409,0)) (.v (1673783260903611768867647794179,1023070157661449824276647573059768651146561151239169,1802492341378107654021719403521))) (.v (204939867902349575170,204935364285542073345,0))) (.b (.b (.v (3456470601437908598285901644802,3456393229890300853222560121857,0)) (.v (3213791474942284426019477010946,1570474956563963312889313808994496698919066734804840638512237422793616061691700588408561301359067087873,620694812820205621106901185533717824244841299776225350643692427379877664443150442314241))) (.v (190528289718938248066,190523786103321969665,9089)))) (.b (.b (.b (.v (7768122370,7767991297,0)) (.v (3065273690944218943153091384066,3555428848642599023798477071361,14512960924560880708266597672590996979490037187601065108968193))) (.v (204073037141681546242,204070785307507860481,0))) (.b (.b (.v (1455796915692547,1455779735561217,0)) (.v (2748322620012640144169730592770,1572330786743297,2314964025127342881552199598227446895222758795951592814219557489173369829297041556596227439740425558413075324835801664447142468197932777164642038419599512039652803131409846789638400388457890633701417026709882447840172587153206578053988372481))) (.v (3030574837961262189562531591170,57083434725130104175978200647586688459777,46081))))) (.b (.b (.b (.b (.v (2649287907698470361756875494402,2649249221777090284809944699905,0)) (.v (3357389459341920283762660616066,5261690404880360326068107925982496273076455813969085953739893205772991080987563009,5553012225503197347908023126990449363046770561))) (.v (17794528891772130273146754,149018392034797589505,1460819039345776012413867538305))) (.b (.b (.v (2263045553070035846633850548227,3535615309978953067624325600257,2801938433)) (.v (3347524473569554727199645644290,309721593711699662403441041069326574439125287019241033135971402732753921,194377721685041098073106168522643919126360226608739678457618278021964280870017485782988850332829370365916673))) (.v (3109806287276612053791282726018,3510860362683494867694021432321,33921)))) (.b (.b (.b (.v (164296924172749517826,164294672338575832065,0)) (.v (3050417012641074599910625778306,17777082753049131219586061773627627469236484653448229650904065,75117268401741882472306135774270282211653741006184584305475745036738075022125099884625402497))) (.v (193408264714290887427,193406199818182898689,31489))) (.b (.v (168620181900415496323,189371038320713430017,28801)) (.v (172657861278992480386,3268225286134483506466140648449,6392297601)))))) (.b (.b (.b (.b (.b (.v (1526161431858178,1526144251857921,0)) (.v (2510676478104132714298012347522,204070871070069165057,347242393999486864651972176181865601))) (.v (188510729880822123522,188506226246834883585,0))) (.b (.b (.v (2050118657378195647876682885507,2678961218371520222920540572673,2533501313)) (.v (2679035907554436786886925371138,1568287805964463818825291487238284346574474016828017500485280602276330098452483454277563075335446285313,284465572020233621556414893870563252314850512786313949165724365462461398489485125696656363821163283768951979654999621129410023540855404402653903086595843704577))) (.v (170640083702241454338,25916824859275544626383873,6627158273)))) (.b (.b (.b (.v (124811148226564860930,124806644609757359105,0)) (.v (3060287892046427217328590994818,17927730129667869047772858528743329158163373585003096215596033,1128122485489025))) (.v (196004715243526990467,196000334775914245121,43649))) (.b (.v (198022305889778953219,198017802272971582465,0)) (.v (192542447697454826243,202341502008841923585,20178430924557517569))))) (.b (.b (.b (.b (.v (2782985243063926068972469230594,2782946557142545992025538436097,0)) (.v (25879617489334839064002946,3466296674678425647225791257601,54766159625713746305))) (.v (198598900778826767363,198594397162019396609,0))) (.b (.b (.v (2119445415215078701058169910787,2797803273240475229554095578113,3070375425)) (.v (3426753656128526328655161617538,1046454540673815084664550636725717670630586012883969,131716358859776699407539334390299528788959681887503526359149014856646731765585666343182870389580861036972180214557852275666461378568031630644524505846882245694429066915022599724822063981308387489524490688711395501820739868524964993))) (.v (182743899146853735426,182741647312680049665,0)))) (.b (.b (.b (.v (3500991750278653834108592332675,1161104998939649,1996627841)) (.v (3233636860830728960054892302594,307133399339292739289148256882555430554727960521265765810745881477200897,15542414421079425076868338561580912528309160541234655955915009))) (.v (192543791308029082627,192541539473855527937,0))) (.b (.v (183896860232671198210,183894608398497512449,0)) (.v (2981094108613798161778622084098,3396971956909051391079604222977,2485839549888387623475520615425))))))) (.b (.b (.b (.b (.b (.b (.v (1554752207063042,1554735027062785,0)) (.v (2614662081031671252162177144194,198306256951693215745,1734400094029079598063654536967369821041617012937930615211524494721))) (.v (205228329171748685827,205223825554941315073,0))) (.b (.b (.v (3486142892612737899770465896450,3486104206396212169443995961345,0)) (.v (2565106927524514074651957412098,17852409123254195947638686475503022838893292507308168260569089,10930459286859528037563833623559904993490574627848934947690621548400157382722675051534213242306817))) (.v (206092736631035840514,206088233014228338689,0)))) (.b (.b (.b (.v (163432222048238577666,163429970214064891905,0)) (.v (24972628844422478212500610,60146026652679354562370592171780609353729,6578856968394326440232449293957927652552739969))) (.v (194563730491488774146,194559226874681272321,0))) (.b (.v (136049885494898999171,1497556932782081,16257)) (.v (200902590966754756483,198594419157553571841,51073))))) (.b (.b (.b (.b (.v (2926584285329282688455503386626,2926545599407902611508572592129,0)) (.v (2545338685871074902139480717314,2323495772378370910352494899547468857512162036036642282565976397825,107085438030743644682846618560070917627686104994016278529))) (.v (163146283057422833666,163141779423435593729,0))) (.b (.b (.v (3203928604783473964558989023234,3203851232940720566116108359681,0)) (.v (3193983413961468811202949167363,18053277719727475765531736336095575799088604303226747901663233,998695316933070799771103296101610548867401941553918511662882377016714759509234889561135007708458545680461782016203935719818249898888935681))) (.v (202922475172015822850,202917971555208321025,0)))) (.b (.b (.b (.v (117603359141705168898,117601107307531483137,0)) (.v (3421806806954095984629338492162,40256590643639655756407163072774268155477779040489630087907628265120351860737,15366651932797072963158204309718158849869850255125570518142209))) (.v (184475390265455327234,184470886631468087297,0))) (.b (.v (167179282908287760386,167177031074114074625,0)) (.v (2832504356115720031220860767491,58869910011938007586651744764807302281217,52481)))))) (.b (.b (.b (.b (.b (.v (3020712005285658607213825363970,3020634633738053113933117657089,0)) (.v (3109843612463534224002469222530,1047916053461263358846798949919202314126235082625025,19267691921964783806601345))) (.v (83015480889653476995,1554738365763585,631140176248449))) (.b (.b (.v (2951344635370553649386972663810,2951305949154027919060502728705,0)) (.v (2485875138227602658438909547394,91159049104427694034250599772251751864377336091503567743666669751647781892832523848274628609,56389741390619079692274105265684633975542452230675549472688944797123532833308060396646613801687699314209158218748624503702443120882073840974642197456369810230957435285428071685752759434654503385274164706161060893569))) (.v (3164274666729014954007063744515,3164235980512489223680593940481,0)))) (.b (.b (.b (.v (140373765568476884994,140371513734303199233,0)) (.v (2753315218901418784055753986306,5224636201311295182581389374475763177756316746540206685100994019728112420296798209,115897347313036714297177747186725057843505374172727628033))) (.v (166316801782081527938,203205935848908566529,8321))) (.b (.v (168620513958111375362,168618262123937689601,0)) (.v (151328760666704357506,3179091601013323989318367375361,5888977025))))) (.b (.b (.b (.b (.v (9160761347,9160499201,0)) (.v (201478803204650449283,203494438907131666433,3221371265))) (.v (181881472993645207554,181876969376837705729,0))) (.b (.b (.v (201481288118108970882,1541544209440769,24449)) (.v (2154108038841962844278680214146,27163552669436113072644097,7744120789926155534587590167775212334337314170213496724086823140652047763717614987659337798496394609494606143244524286888748317557836034494918130462072734808945576135629987250809931200026061272534245774420015921424915073))) (.v (2916682880966358624565505442306,59720670448466307084449035555517025673217,488203933073921)))) (.b (.b (.b (.v (3372249310739554704093937541891,1354619078983681,2130846465)) (.v (3332674859704445782343897495298,26980556030654057374291183477021312926383011098730524076758192545966954561060711526950743735479722766981044322305,932456543225625786994856813521554182086180311578369))) (.v (207245900027445821442,207241396410638319617,0))) (.b (.v (205514052678300499971,205511800844126945281,0)) (.v (3283115701266475708913153246595,202629708195872047105,18663210853918651799733633)))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def geometry : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 0) (.v 33425903)) (.b (.v 54658336) (.v 60296934))) (.b (.b (.v 29360784) (.v 0)) (.v 37750623))) (.b (.b (.b (.v 53741407) (.v 73270560)) (.v 0)) (.b (.b (.v 30280175) (.v 38407582)) (.v 88343184)))) (.b (.b (.b (.b (.v 76417519) (.v 68683615)) (.v 81396368)) (.b (.b (.v 0) (.v 64752111)) (.v 32903542))) (.b (.b (.b (.v 80479520) (.v 69730960)) (.v 59643501)) (.b (.b (.v 37357407) (.v 77595936)) (.v 0))))) (.b (.b (.b (.b (.b (.v 40109344) (.v 64225936)) (.b (.v 31328751) (.v 40372063))) (.b (.b (.v 75500958) (.v 35262838)) (.v 0))) (.b (.b (.b (.v 0) (.v 93456879)) (.v 79299872)) (.b (.b (.v 54267622) (.v 0)) (.v 53348191)))) (.b (.b (.b (.b (.v 86114960) (.v 0)) (.v 69207903)) (.b (.b (.v 82838816) (.v 77988496)) (.v 88213999))) (.b (.b (.b (.v 69473901) (.v 60032863)) (.v 31720080)) (.b (.b (.v 0) (.v 73533935)) (.v 57410848)))))) (.b (.b (.b (.b (.b (.b (.v 57148048) (.v 0)) (.b (.v 44435295) (.v 52823328))) (.b (.b (.v 42861856) (.v 64488080)) (.v 32508399))) (.b (.b (.b (.v 72354287) (.v 39849374)) (.v 59510502)) (.b (.b (.v 0) (.v 93325807)) (.v 60556576)))) (.b (.b (.b (.b (.v 0) (.v 78776815)) (.v 44962166)) (.b (.b (.v 84935312) (.v 0)) (.v 68421471))) (.b (.b (.b (.v 61343583) (.v 62129440)) (.v 0)) (.b (.b (.v 54400621) (.v 58722143)) (.v 81658512))))) (.b (.b (.b (.b (.b (.v 29101470) (.v 34345334)) (.b (.v 0) (.v 91228655))) (.b (.b (.v 29624815) (.v 38799199)) (.v 63570576))) (.b (.b (.b (.v 58855142) (.v 0)) (.v 69076831)) (.b (.b (.v 44303648) (.v 57016976)) (.v 59905645)))) (.b (.b (.b (.b (.v 41157920) (.v 81527440)) (.v 86510063)) (.b (.b (.v 54003551) (.v 67372320)) (.v 0))) (.b (.b (.b (.v 0) (.v 93981167)) (.v 46531872)) (.b (.b (.v 30933648) (.v 0)) (.v 48760671))))))) (.b (.b (.b (.b (.b (.b (.b (.v 65144671) (.v 79693088)) (.b (.v 0) (.v 93719023))) (.b (.b (.v 76810735) (.v 80742239)) (.v 68944528))) (.b (.b (.b (.v 72221328) (.v 0)) (.v 37881695)) (.b (.b (.v 29888886) (.v 36176528)) (.v 63834607)))) (.b (.b (.b (.b (.v 57279776) (.v 55578342)) (.v 72616431)) (.b (.b (.v 43255647) (.v 51643680)) (.v 0))) (.b (.b (.b (.v 0) (.v 34998767)) (.v 46400800)) (.b (.b (.v 81920656) (.v 0)) (.v 78384542))))) (.b (.b (.b (.b (.b (.v 0) (.v 65800687)) (.b (.v 87688480) (.v 84411024))) (.b (.b (.v 61080208) (.v 0)) (.v 55052127))) (.b (.b (.b (.v 75106143) (.v 73139488)) (.v 0)) (.b (.b (.v 62786031) (.v 38668127)) (.v 33161872)))) (.b (.b (.b (.b (.v 40634863) (.v 38274911)) (.v 70779536)) (.b (.b (.v 0) (.v 56104557)) (.v 48235808))) (.b (.b (.b (.v 42599712) (.v 85721744)) (.v 83626479)) (.b (.b (.v 39456158) (.v 52171126)) (.v 0)))))) (.b (.b (.b (.b (.b (.b (.v 58594925) (.v 55445343)) (.b (.v 78119568) (.v 0))) (.b (.b (.v 0) (.v 35654127)) (.v 79562016))) (.b (.b (.b (.v 28840310) (.v 34865808)) (.v 72485359)) (.b (.b (.v 75892575) (.v 51774752)) (.v 0)))) (.b (.b (.b (.b (.v 40240991) (.v 49939744)) (.v 0)) (.b (.b (.v 94112239) (.v 61736799)) (.v 59772646))) (.b (.b (.b (.v 76677776) (.v 0)) (.v 37490078)) (.b (.b (.v 70649120) (.v 71697040)) (.v 78645743))))) (.b (.b (.b (.b (.b (.v 92275344) (.v 0)) (.b (.v 59377503) (.v 64881952))) (.b (.b (.v 59114784) (.v 55971558)) (.v 72747503))) (.b (.b (.b (.v 69863919) (.v 50202463)) (.v 70255248)) (.b (.b (.v 0) (.v 36964847)) (.v 48497952)))) (.b (.b (.b (.b (.v 0) (.v 67245677)) (.v 46007584)) (.b (.b (.v 68289168) (.v 0)) (.v 61474655))) (.b (.b (.b (.v 53086047) (.v 82969888)) (.v 0)) (.b (.b (.v 87296495) (.v 79955807)) (.v 33817232)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 28180644) (.v 83362940)) (.b (.v 54792730) (.v 91358004))) (.b (.b (.v 4981556) (.v 9178362)) (.v 46663683))) (.b (.b (.b (.v 62261251) (.v 50858971)) (.v 25690276)) (.b (.b (.v 30016636) (.v 36440067)) (.v 21889844)))) (.b (.b (.b (.b (.v 58066044) (.v 34605059)) (.v 85331850)) (.b (.b (.v 39190692) (.v 51251859)) (.v 47451099))) (.b (.b (.b (.v 42077147) (.v 14156596)) (.v 46269564)) (.b (.b (.v 30545025) (.v 27528155)) (.v 26476708))))) (.b (.b (.b (.b (.b (.v 41554458) (.v 49152820)) (.b (.v 79168636) (.v 37229697))) (.b (.b (.v 92801027) (.v 86641627)) (.v 16122020))) (.b (.b (.b (.v 7736570) (.v 50070652)) (.v 46140379)) (.b (.b (.v 20054836) (.v 17432740)) (.v 48629763)))) (.b (.b (.b (.b (.v 40505226) (.v 27918500)) (.v 89131011)) (.b (.b (.v 58199003) (.v 24118068)) (.v 34210940))) (.b (.b (.b (.v 42338963) (.v 50464771)) (.v 5767988)) (.b (.b (.v 39321764) (.v 73663612)) (.v 26872795)))))) (.b (.b (.b (.b (.b (.b (.v 17826612) (.v 8916218)) (.b (.v 66455555) (.v 80088027))) (.b (.b (.v 74453530) (.v 35783476)) (.v 88081532))) (.b (.b (.b (.v 65275004) (.v 50333699)) (.v 20972340)) (.b (.b (.v 25428132) (.v 56231036)) (.v 49286107)))) (.b (.b (.b (.b (.v 15335588) (.v 35128444)) (.v 38013915)) (.b (.b (.v 90574730) (.v 28049572)) (.v 77858819))) (.b (.b (.b (.v 28972161) (.v 27134939)) (.v 25952420)) (.b (.b (.v 44172412) (.v 37095427)) (.v 13370164))))) (.b (.b (.b (.b (.b (.v 88737795) (.v 83233755)) (.b (.v 15597732) (.v 93063827))) (.b (.b (.v 58983548) (.v 35918977)) (.v 66064266))) (.b (.b (.b (.v 18875188) (.v 16908452)) (.v 90179587)) (.b (.b (.v 56757211) (.v 14943028)) (.v 48366716)))) (.b (.b (.b (.b (.v 53611483) (.v 23200564)) (.v 32769148)) (.b (.b (.v 62523395) (.v 52562907)) (.v 26083492))) (.b (.b (.b (.v 25034916) (.v 85460092)) (.v 86772699)) (.b (.b (.v 5374772) (.v 9440506)) (.v 55314435))))))) (.b (.b (.b (.b (.b (.b (.b (.v 39979011) (.v 57543643)) (.b (.v 15859876) (.v 28705916))) (.b (.b (.v 42730620) (.v 66979843)) (.v 12583732))) (.b (.b (.b (.v 43123508) (.v 39714980)) (.v 31462529)) (.b (.b (.v 82185179) (.v 7209780)) (.v 48106131)))) (.b (.b (.b (.b (.v 79825883) (.v 23069492)) (.v 81265788)) (.b (.b (.v 43386883) (.v 51383259)) (.v 8654074))) (.b (.b (.b (.v 24772772) (.v 55706748)) (.v 47714842)) (.b (.b (.v 20185908) (.v 17170596)) (.v 92932099))))) (.b (.b (.b (.b (.b (.v 24641700) (.v 65930364)) (.b (.v 25824219) (.v 18481972))) (.b (.b (.v 11010868) (.v 27000996)) (.v 63440899))) (.b (.b (.b (.v 74975235) (.v 57676314)) (.v 27787428)) (.b (.b (.v 44042899) (.v 51906563)) (.v 22020916)))) (.b (.b (.b (.b (.v 85591164) (.v 34477185)) (.v 86377268)) (.b (.b (.v 7998714) (.v 51512444)) (.v 63310811))) (.b (.b (.b (.v 59247579) (.v 88608650)) (.v 58328188)) (.b (.b (.v 44566531) (.v 56495067)) (.v 39583908)))))) (.b (.b (.b (.b (.b (.b (.v 41944188) (.v 64096259)) (.b (.v 11797300) (.v 27394212))) (.b (.b (.v 25165988) (.v 35390588)) (.v 54922203))) (.b (.b (.b (.v 41290715) (.v 6816564)) (.v 45877907)) (.b (.b (.v 30672899) (.v 56365594)) (.v 26345636)))) (.b (.b (.b (.b (.v 73795587) (.v 56888283)) (.v 8260858)) (.b (.b (.v 83756156) (.v 68028419)) (.v 87950132))) (.b (.b (.b (.v 19006260) (.v 16646308)) (.v 31983619)) (.b (.b (.v 45485019) (.v 71831434)) (.v 55182460))))) (.b (.b (.b (.b (.b (.v 10224436) (.v 26738852)) (.b (.v 44697603) (.v 60951515))) (.b (.b (.v 25562075) (.v 23986996)) (.v 72877180))) (.b (.b (.b (.v 29754492) (.v 89655299)) (.v 21103412)) (.b (.b (.v 27656356) (.v 82576508)) (.v 62001690)))) (.b (.b (.b (.b (.v 15073444) (.v 49810067)) (.v 75631579)) (.b (.b (.v 30409524) (.v 27263140)) (.v 33035393))) (.b (.b (.b (.v 42993667) (.v 38931419)) (.v 16384164)) (.b (.b (.v 54527100) (.v 28444675)) (.v 33689482))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 92536914) (.v 33429183)) (.b (.v 54789490) (.v 52298466))) (.b (.b (.v 29364024) (.v 9175122)) (.v 57804721))) (.b (.b (.b (.v 53744687) (.v 73273800)) (.v 37617746)) (.b (.b (.v 30149185) (.v 36571057)) (.v 93586146)))) (.b (.b (.b (.b (.v 28576321) (.v 68552625)) (.v 85328610)) (.b (.b (.v 88997970) (.v 51120705)) (.v 6030706))) (.b (.b (.b (.v 10618226) (.v 50594530)) (.v 73009729)) (.b (.b (.v 30541745) (.v 24511858)) (.v 3240))))) (.b (.b (.b (.b (.b (.v 41551218) (.v 49021666)) (.b (.v 31332031) (.v 37226417))) (.b (.b (.v 85067697) (.v 7079282)) (.v 92405842))) (.b (.b (.b (.v 7733330) (.v 90835521)) (.v 79303112)) (.b (.b (.v 62653154) (.v 3240)) (.v 67504049)))) (.b (.b (.b (.b (.v 40501986) (.v 89260114)) (.v 76023729)) (.b (.b (.v 11273586) (.v 36700898)) (.v 84019777))) (.b (.b (.b (.v 42207809) (.v 60036143)) (.v 31723320)) (.b (.b (.v 91750482) (.v 52431425)) (.v 22414706)))))) (.b (.b (.b (.b (.b (.b (.v 57151288) (.v 8912978)) (.b (.v 66586545) (.v 9831794))) (.b (.b (.v 74450290) (.v 55837410)) (.v 32511679))) (.b (.b (.b (.v 41028161) (.v 67635121)) (.v 63177442)) (.b (.b (.v 65667154) (.v 92146241)) (.v 60559816)))) (.b (.b (.b (.b (.v 3240) (.v 78907969)) (.v 12060018)) (.b (.b (.v 90571490) (.v 90964050)) (.v 69601201))) (.b (.b (.b (.v 28968881) (.v 23594354)) (.v 85983314)) (.b (.b (.v 62917185) (.v 58725423)) (.v 84804322))))) (.b (.b (.b (.b (.b (.v 77203377) (.v 6554994)) (.b (.v 86245458) (.v 52693569))) (.b (.b (.v 29628095) (.v 35915697)) (.v 66061026))) (.b (.b (.b (.v 62391010) (.v 3240)) (.v 77334449)) (.b (.b (.v 11535730) (.v 71959266)) (.v 63965761)))) (.b (.b (.b (.b (.v 10356082) (.v 82313954)) (.v 87820865)) (.b (.b (.v 54006831) (.v 67375560)) (.v 26607698))) (.b (.b (.b (.v 89391186) (.v 89524801)) (.v 21497202)) (.b (.b (.v 30936888) (.v 9437266)) (.v 61605809))))))) (.b (.b (.b (.b (.b (.b (.b (.v 65013681) (.v 13501810)) (.b (.v 3240) (.v 75237953))) (.b (.b (.v 84150849) (.v 74188721)) (.v 47055586))) (.b (.b (.b (.v 40895202) (.v 92012626)) (.v 31459249)) (.b (.b (.v 5113202) (.v 36179768)) (.v 47974977)))) (.b (.b (.b (.b (.v 18351474) (.v 64357090)) (.v 45353537)) (.b (.b (.v 70125489) (.v 14681458)) (.v 8650834))) (.b (.b (.b (.v 25296978) (.v 35002047)) (.v 47711602)) (.b (.b (.v 31064802) (.v 60686418)) (.v 93194161))))) (.b (.b (.b (.b (.b (.v 91881554) (.v 49547841)) (.b (.v 20579698) (.v 90309346))) (.b (.b (.v 43516642) (.v 38535250)) (.v 55055407))) (.b (.b (.b (.v 69994417) (.v 57673074)) (.v 60424274)) (.b (.b (.v 43911745) (.v 57935793)) (.v 33165112)))) (.b (.b (.b (.b (.v 40638143) (.v 34473905)) (.v 45220578)) (.b (.b (.v 7995474) (.v 86903361)) (.v 12977522))) (.b (.b (.b (.v 42602952) (.v 88605410)) (.v 32639553)) (.b (.b (.v 65537969) (.v 9700722)) (.v 87425106)))))) (.b (.b (.b (.b (.b (.b (.v 80349761) (.v 55448623)) (.b (.v 44827362) (.v 58458194))) (.b (.b (.v 3240) (.v 35523137)) (.v 12715378))) (.b (.b (.b (.v 4588914) (.v 34869048)) (.v 45746753)) (.b (.b (.v 75368369) (.v 56362354)) (.v 85852242)))) (.b (.b (.b (.b (.v 77072305) (.v 13895026)) (.v 8257618)) (.b (.b (.v 87034433) (.v 67897265)) (.v 47186658))) (.b (.b (.b (.v 29491938) (.v 61866066)) (.v 32114609)) (.b (.b (.v 70652360) (.v 71828194)) (.v 34081345))))) (.b (.b (.b (.b (.b (.v 91488994) (.v 67764306)) (.b (.v 59380783) (.v 64885192))) (.b (.b (.v 19400050) (.v 64619234)) (.v 47319617))) (.b (.b (.b (.v 41814593) (.v 94242737)) (.v 32244450)) (.b (.b (.v 92667986) (.v 36968127)) (.v 61998450)))) (.b (.b (.b (.b (.v 91619410) (.v 49678913)) (.v 12191090)) (.b (.b (.v 54133474) (.v 93847634)) (.v 33032113))) (.b (.b (.b (.v 70387633) (.v 14419314)) (.v 3240)) (.b (.b (.v 87165505) (.v 90703793)) (.v 33686242)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 28183884) (.v 83100878)) (.b (.v 3673133) (.v 91361244))) (.b (.b (.v 81136029) (.v 6947062)) (.v 46794837))) (.b (.b (.b (.v 40763966) (.v 72092717)) (.v 12321014)) (.b (.b (.v 29885646) (.v 36307518)) (.v 47843741)))) (.b (.b (.b (.b (.v 58069284) (.v 55575102)) (.v 32377245)) (.b (.b (.v 19529974) (.v 73401550)) (.v 47582253))) (.b (.b (.b (.v 7867437) (.v 74058141)) (.v 76154062)) (.b (.b (.v 81789502) (.v 53480493)) (.v 78381302))))) (.b (.b (.b (.b (.b (.v 7474221) (.v 49156060)) (.b (.v 88474830) (.v 76546622))) (.b (.b (.v 30802494) (.v 74845229)) (.v 16253174))) (.b (.b (.b (.v 4718838) (.v 74712270)) (.v 8522797)) (.b (.b (.v 43780509) (.v 17563894)) (.v 77464126)))) (.b (.b (.b (.b (.v 53873053) (.v 27921740)) (.v 45089342)) (.b (.b (.v 58202283) (.v 56101277)) (.v 71173326))) (.b (.b (.b (.v 42468558) (.v 60819541)) (.v 82053533)) (.b (.b (.v 39452918) (.v 52167886)) (.v 53218349)))))) (.b (.b (.b (.b (.b (.b (.v 58591645) (.v 22675702)) (.b (.v 31588926) (.v 66325549))) (.b (.b (.v 3542061) (.v 35786716)) (.v 90440910))) (.b (.b (.b (.v 28837070) (.v 71303742)) (.v 45615517)) (.b (.b (.v 11403510) (.v 56234276)) (.v 26217517)))) (.b (.b (.b (.b (.v 15466742) (.v 66192590)) (.v 38017195)) (.b (.b (.v 31197597) (.v 28052812)) (.v 59769406))) (.b (.b (.b (.v 73925182) (.v 39062573)) (.v 37486838)) (.b (.b (.v 63046862) (.v 56623678)) (.v 81004957))))) (.b (.b (.b (.b (.b (.v 29229630) (.v 87559213)) (.b (.v 15728886) (.v 88868046))) (.b (.b (.v 58986788) (.v 55968318)) (.v 33294749))) (.b (.b (.b (.v 41683357) (.v 17039606)) (.v 80216638)) (.b (.b (.v 8129581) (.v 60164509)) (.v 78513358)))) (.b (.b (.b (.b (.v 53614763) (.v 67242397)) (.v 68814030)) (.b (.b (.v 43647550) (.v 84675629)) (.v 13107446))) (.b (.b (.b (.v 25038156) (.v 89916622)) (.v 71568429)) (.b (.b (.v 69339549) (.v 4194550)) (.v 33949781))))))) (.b (.b (.b (.b (.b (.b (.b (.v 76284478) (.v 57546923)) (.b (.v 15991030) (.v 71435470))) (.b (.b (.v 74319054) (.v 50725438)) (.v 63703453))) (.b (.b (.b (.v 43126748) (.v 39846134)) (.v 59507262)) (.b (.b (.v 89787437) (.v 67111325)) (.v 83887310)))) (.b (.b (.b (.b (.v 74583085) (.v 49416605)) (.v 44958926)) (.b (.b (.v 80611413) (.v 9309229)) (.v 6160630))) (.b (.b (.b (.v 10748150) (.v 55709988)) (.v 8391725)) (.b (.b (.v 54397341) (.v 17301750)) (.v 34734654))))) (.b (.b (.b (.b (.b (.v 29098230) (.v 34342094)) (.b (.v 38145069) (.v 84543901))) (.b (.b (.v 75762077) (.v 14549238)) (.v 46924350))) (.b (.b (.b (.v 58851902) (.v 3935277)) (.v 27790668)) (.b (.b (.v 68158670) (.v 52037717)) (.v 59902365)))) (.b (.b (.b (.b (.v 91096270) (.v 66847294)) (.v 86380508)) (.b (.b (.v 19661046) (.v 84280526)) (.v 8784941))) (.b (.b (.b (.v 24906797) (.v 36833693)) (.v 58331428)) (.b (.b (.v 65405502) (.v 56498347)) (.v 22544630)))))) (.b (.b (.b (.b (.b (.b (.v 61211854) (.v 48890430)) (.b (.v 71043485) (.v 9961718))) (.b (.b (.v 75497718) (.v 35259598)) (.v 54925483))) (.b (.b (.b (.v 41421869) (.v 76941725)) (.v 79430862)) (.b (.b (.v 54264382) (.v 4066349)) (.v 26348876)))) (.b (.b (.b (.b (.v 85198933) (.v 9047085)) (.v 5636342)) (.b (.b (.v 78251214) (.v 80871998)) (.v 87953372))) (.b (.b (.b (.v 69470621) (.v 16777462)) (.v 31851070)) (.b (.b (.v 70519853) (.v 28314013)) (.v 55185700))))) (.b (.b (.b (.b (.b (.v 90048925) (.v 13762806)) (.b (.v 77727829) (.v 7605293))) (.b (.b (.v 52956205) (.v 50989469)) (.v 32900302))) (.b (.b (.b (.v 82707662) (.v 36045374)) (.v 59640221)) (.b (.b (.v 27659596) (.v 82445518)) (.v 3804205)))) (.b (.b (.b (.b (.v 15204598) (.v 83494094)) (.v 66718765)) (.b (.b (.v 30412764) (.v 38404342)) (.v 79036990))) (.b (.b (.b (.v 70910526) (.v 38934699)) (.v 16515318)) (.b (.b (.v 54530340) (.v 60293694)) (.v 33556893)))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 1600) (.v 33427543)) (.b (.v 54659936) (.v 60298574))) (.b (.b (.v 29362384) (.v 1600)) (.v 57803121))) (.b (.b (.b (.v 53743047) (.v 73272160)) (.v 1600)) (.b (.b (.v 30147585) (.v 36569457)) (.v 88344784)))) (.b (.b (.b (.b (.v 28574721) (.v 68551025)) (.v 81397968)) (.b (.b (.v 1600) (.v 51119105)) (.v 32905182))) (.b (.b (.b (.v 80481120) (.v 69732560)) (.v 73008129)) (.b (.b (.v 30540145) (.v 77597536)) (.v 1600))))) (.b (.b (.b (.b (.b (.v 40110944) (.v 64227536)) (.b (.v 31330391) (.v 37224817))) (.b (.b (.v 85066097) (.v 35264478)) (.v 1600))) (.b (.b (.b (.v 1600) (.v 90833921)) (.v 79301472)) (.b (.b (.v 54269262) (.v 1600)) (.v 67502449)))) (.b (.b (.b (.b (.v 86116560) (.v 1600)) (.v 76022129)) (.b (.b (.v 82840416) (.v 77990096)) (.v 84018177))) (.b (.b (.b (.v 42206209) (.v 60034503)) (.v 31721680)) (.b (.b (.v 1600) (.v 52429825)) (.v 57412448)))))) (.b (.b (.b (.b (.b (.b (.v 57149648) (.v 1600)) (.b (.v 66584945) (.v 52824928))) (.b (.b (.v 42863456) (.v 64489680)) (.v 32510039))) (.b (.b (.b (.v 41026561) (.v 67633521)) (.v 59512142)) (.b (.b (.v 1600) (.v 92144641)) (.v 60558176)))) (.b (.b (.b (.b (.v 1600) (.v 78906369)) (.v 44963806)) (.b (.b (.v 84936912) (.v 1600)) (.v 69599601))) (.b (.b (.b (.v 28967281) (.v 62131040)) (.v 1600)) (.b (.b (.v 62915585) (.v 58723783)) (.v 81660112))))) (.b (.b (.b (.b (.b (.v 77201777) (.v 34346974)) (.b (.v 1600) (.v 52691969))) (.b (.b (.v 29626455) (.v 35914097)) (.v 63572176))) (.b (.b (.b (.v 58856782) (.v 1600)) (.v 77332849)) (.b (.b (.v 44305248) (.v 57018576)) (.v 63964161)))) (.b (.b (.b (.b (.v 41159520) (.v 81529040)) (.v 87819265)) (.b (.b (.v 54005191) (.v 67373920)) (.v 1600))) (.b (.b (.b (.v 1600) (.v 89523201)) (.v 46533472)) (.b (.b (.v 30935248) (.v 1600)) (.v 61604209))))))) (.b (.b (.b (.b (.b (.b (.b (.v 65012081) (.v 79694688)) (.b (.v 1600) (.v 75236353))) (.b (.b (.v 84149249) (.v 74187121)) (.v 68946128))) (.b (.b (.b (.v 72222928) (.v 1600)) (.v 31457649)) (.b (.b (.v 29890526) (.v 36178128)) (.v 47973377)))) (.b (.b (.b (.b (.v 57281376) (.v 55579982)) (.v 45351937)) (.b (.b (.v 70123889) (.v 51645280)) (.v 1600))) (.b (.b (.b (.v 1600) (.v 35000407)) (.v 46402400)) (.b (.b (.v 81922256) (.v 1600)) (.v 93192561))))) (.b (.b (.b (.b (.b (.v 1600) (.v 49546241)) (.b (.v 87690080) (.v 84412624))) (.b (.b (.v 61081808) (.v 1600)) (.v 55053767))) (.b (.b (.b (.v 69992817) (.v 73141088)) (.v 1600)) (.b (.b (.v 43910145) (.v 57934193)) (.v 33163472)))) (.b (.b (.b (.b (.v 40636503) (.v 34472305)) (.v 70781136)) (.b (.b (.v 1600) (.v 86901761)) (.v 48237408))) (.b (.b (.b (.v 42601312) (.v 85723344)) (.v 32637953)) (.b (.b (.v 65536369) (.v 52172766)) (.v 1600)))))) (.b (.b (.b (.b (.b (.b (.v 80348161) (.v 55446983)) (.b (.v 78121168) (.v 1600))) (.b (.b (.v 1600) (.v 35521537)) (.v 79563616))) (.b (.b (.b (.v 28841950) (.v 34867408)) (.v 45745153)) (.b (.b (.v 75366769) (.v 51776352)) (.v 1600)))) (.b (.b (.b (.b (.v 77070705) (.v 49941344)) (.v 1600)) (.b (.b (.v 87032833) (.v 67895665)) (.v 59774286))) (.b (.b (.b (.v 76679376) (.v 1600)) (.v 32113009)) (.b (.b (.v 70650720) (.v 71698640)) (.v 34079745))))) (.b (.b (.b (.b (.b (.v 92276944) (.v 1600)) (.b (.v 59379143) (.v 64883552))) (.b (.b (.v 59116384) (.v 55973198)) (.v 47318017))) (.b (.b (.b (.v 41812993) (.v 94241137)) (.v 70256848)) (.b (.b (.v 1600) (.v 36966487)) (.v 48499552)))) (.b (.b (.b (.b (.v 1600) (.v 49677313)) (.v 46009184)) (.b (.b (.v 68290768) (.v 1600)) (.v 33030513))) (.b (.b (.b (.v 70386033) (.v 82971488)) (.v 1600)) (.b (.b (.v 87163905) (.v 90702193)) (.v 33818832)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 28182244) (.v 83364540)) (.b (.v 3671533) (.v 91359604))) (.b (.b (.v 81134429) (.v 9180002)) (.v 46793237))) (.b (.b (.b (.v 18612757) (.v 72091117)) (.v 25691876)) (.b (.b (.v 30018236) (.v 36441707)) (.v 47842141)))) (.b (.b (.b (.b (.v 58067644) (.v 22938133)) (.v 32375645)) (.b (.b (.v 39192292) (.v 51253499)) (.v 47580653))) (.b (.b (.b (.v 7865837) (.v 74056541)) (.v 46271164)) (.b (.b (.v 5243413) (.v 53478893)) (.v 26478308))))) (.b (.b (.b (.b (.b (.v 7472621) (.v 49154420)) (.b (.v 79170236) (.v 4325909))) (.b (.b (.v 92802667) (.v 74843629)) (.v 16123620))) (.b (.b (.b (.v 7738210) (.v 50072252)) (.v 8521197)) (.b (.b (.v 43778909) (.v 17434340)) (.v 13238805)))) (.b (.b (.b (.b (.v 53871453) (.v 27920100)) (.v 20709909)) (.b (.b (.v 58200643) (.v 56099677)) (.v 34212540))) (.b (.b (.b (.v 42340603) (.v 60817941)) (.v 82051933)) (.b (.b (.v 39323364) (.v 73665212)) (.v 53216749)))))) (.b (.b (.b (.b (.b (.b (.v 58590045) (.v 8917858)) (.b (.v 66457195) (.v 66323949))) (.b (.b (.v 3540461) (.v 35785076)) (.v 88083132))) (.b (.b (.b (.v 65276604) (.v 14025237)) (.v 45613917)) (.b (.b (.v 25429732) (.v 56232636)) (.v 26215917)))) (.b (.b (.b (.b (.v 15337188) (.v 35130044)) (.v 38015555)) (.b (.b (.v 31195997) (.v 28051172)) (.v 21758485))) (.b (.b (.b (.v 4850197) (.v 39060973)) (.v 25954020)) (.b (.b (.v 44174012) (.v 17695253)) (.v 81003357))))) (.b (.b (.b (.b (.b (.v 88739435) (.v 87557613)) (.b (.v 15599332) (.v 93065467))) (.b (.b (.v 58985148) (.v 23855637)) (.v 33293149))) (.b (.b (.b (.v 41681757) (.v 16910052)) (.v 12452373)) (.b (.b (.v 8127981) (.v 60162909)) (.v 48368316)))) (.b (.b (.b (.b (.v 53613123) (.v 67240797)) (.v 32770748)) (.b (.b (.v 19792405) (.v 84674029)) (.v 26085092))) (.b (.b (.b (.v 25036516) (.v 85461692)) (.v 71566829)) (.b (.b (.v 69337949) (.v 9442146)) (.v 33948181))))))) (.b (.b (.b (.b (.b (.b (.b (.v 10093077) (.v 57545283)) (.b (.v 15861476) (.v 28707516))) (.b (.b (.v 42732220) (.v 23724565)) (.v 63701853))) (.b (.b (.b (.v 43125108) (.v 39716580)) (.v 20840981)) (.b (.b (.v 89785837) (.v 67109725)) (.v 48107771)))) (.b (.b (.b (.b (.v 74581485) (.v 49415005)) (.v 81267388)) (.b (.b (.v 80609813) (.v 9307629)) (.v 8655714))) (.b (.b (.b (.v 24774372) (.v 55708348)) (.v 8390125)) (.b (.b (.v 54395741) (.v 17172196)) (.v 92933739))))) (.b (.b (.b (.b (.b (.v 24643300) (.v 65931964)) (.b (.v 38143469) (.v 84542301))) (.b (.b (.v 75760477) (.v 27002596)) (.v 21627413))) (.b (.b (.b (.v 18743829) (.v 3933677)) (.v 27789028)) (.b (.b (.v 44044539) (.v 52036117)) (.v 59900765)))) (.b (.b (.b (.b (.v 85592764) (.v 6685205)) (.v 86378868)) (.b (.b (.v 8000354) (.v 51514044)) (.v 8783341))) (.b (.b (.b (.v 24905197) (.v 36832093)) (.v 58329788)) (.b (.b (.v 11665941) (.v 56496707)) (.v 39585508)))))) (.b (.b (.b (.b (.b (.b (.v 41945788) (.v 22807061)) (.b (.v 71041885) (.v 27395812))) (.b (.b (.v 25167588) (.v 35392188)) (.v 54923843))) (.b (.b (.b (.v 41420269) (.v 76940125)) (.v 45879547)) (.b (.b (.v 19923477) (.v 4064749)) (.v 26347236)))) (.b (.b (.b (.b (.v 85197333) (.v 9045485)) (.v 8262498)) (.b (.b (.v 83757756) (.v 14811669)) (.v 87951732))) (.b (.b (.b (.v 69469021) (.v 16647908)) (.v 31985259)) (.b (.b (.v 70518253) (.v 28312413)) (.v 55184060))))) (.b (.b (.b (.b (.b (.v 90047325) (.v 26740452)) (.b (.v 77726229) (.v 7603693))) (.b (.b (.v 52954605) (.v 50987869)) (.v 72878780))) (.b (.b (.b (.v 29756092) (.v 89656939)) (.v 59638621)) (.b (.b (.v 27657956) (.v 82578108)) (.v 3802605)))) (.b (.b (.b (.b (.v 15075044) (.v 49811707)) (.v 66717165)) (.b (.b (.v 30411124) (.v 27264740)) (.v 6291989))) (.b (.b (.b (.v 10879509) (.v 38933059)) (.v 16385764)) (.b (.b (.v 54528700) (.v 18219541)) (.v 33555293))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 92538514) (.v 6423635)) (.b (.v 54791090) (.v 52300066))) (.b (.b (.v 29365664) (.v 9176722)) (.v 46662083))) (.b (.b (.b (.v 62259651) (.v 50857371)) (.v 37619346)) (.b (.b (.v 30150825) (.v 36438467)) (.v 93587746)))) (.b (.b (.b (.b (.v 18089043) (.v 34603459)) (.v 85330210)) (.b (.b (.v 88999570) (.v 51250259)) (.v 47449499))) (.b (.b (.b (.v 42075547) (.v 50596130)) (.v 21234771)) (.b (.b (.v 30543385) (.v 27526555)) (.v 4880))))) (.b (.b (.b (.b (.b (.v 41552818) (.v 49023266)) (.b (.v 5506131) (.v 37228057))) (.b (.b (.v 92799427) (.v 86640027)) (.v 92407442))) (.b (.b (.b (.v 7734930) (.v 23331923)) (.v 46138779)) (.b (.b (.v 62654754) (.v 4880)) (.v 48628163)))) (.b (.b (.b (.b (.v 40503586) (.v 89261714)) (.v 89129411)) (.b (.b (.v 58197403) (.v 36702498)) (.v 84021417))) (.b (.b (.b (.v 42337363) (.v 50463171)) (.v 31724960)) (.b (.b (.v 91752082) (.v 9569363)) (.v 26871195)))))) (.b (.b (.b (.b (.b (.b (.v 57152928) (.v 8914578)) (.b (.v 66453955) (.v 80086427))) (.b (.b (.v 74451890) (.v 55839010)) (.v 5899347))) (.b (.b (.b (.v 10486867) (.v 50332099)) (.v 63179042)) (.b (.b (.v 65668754) (.v 24380499)) (.v 49284507)))) (.b (.b (.b (.b (.v 4880) (.v 78909609)) (.v 38012315)) (.b (.b (.v 90573090) (.v 90965650)) (.v 77857219))) (.b (.b (.b (.v 28970521) (.v 27133339)) (.v 85984914)) (.b (.b (.v 20317267) (.v 37093827)) (.v 84805922))))) (.b (.b (.b (.b (.b (.v 88736195) (.v 83232155)) (.b (.v 86247058) (.v 93062227))) (.b (.b (.v 19268691) (.v 35917337)) (.v 66062626))) (.b (.b (.b (.v 62392610) (.v 4880)) (.v 90177987)) (.b (.b (.v 56755611) (.v 71960866)) (.v 22152275)))) (.b (.b (.b (.b (.v 53609883) (.v 82315554)) (.v 87822505)) (.b (.b (.v 62521795) (.v 52561307)) (.v 26609298))) (.b (.b (.b (.v 89392786) (.v 14287955)) (.v 86771099)) (.b (.b (.v 30938528) (.v 9438866)) (.v 55312835))))))) (.b (.b (.b (.b (.b (.b (.b (.v 39977411) (.v 57542043)) (.b (.v 4880) (.v 75239593))) (.b (.b (.v 19137619) (.v 66978243)) (.v 47057186))) (.b (.b (.b (.v 40896802) (.v 92014226)) (.v 31460889)) (.b (.b (.v 82183579) (.v 36181408)) (.v 48104531)))) (.b (.b (.b (.b (.v 79824283) (.v 64358690)) (.v 11928659)) (.b (.b (.v 43385283) (.v 51381659)) (.v 8652434))) (.b (.b (.b (.v 25298578) (.v 23462995)) (.v 47713202)) (.b (.b (.v 31066402) (.v 60688018)) (.v 92930499))))) (.b (.b (.b (.b (.b (.v 91883154) (.v 13632595)) (.b (.v 25822619) (.v 90310946))) (.b (.b (.v 43518242) (.v 38536850)) (.v 63439299))) (.b (.b (.b (.v 74973635) (.v 57674674)) (.v 60425874)) (.b (.b (.v 44041299) (.v 51904963)) (.v 33166752)))) (.b (.b (.b (.b (.v 4457555) (.v 34475545)) (.v 45222178)) (.b (.b (.v 7997074) (.v 24249427)) (.v 63309211))) (.b (.b (.b (.v 59245979) (.v 88607010)) (.v 21365843)) (.b (.b (.v 44564931) (.v 56493467)) (.v 87426706)))))) (.b (.b (.b (.b (.b (.b (.v 17957971) (.v 64094659)) (.b (.v 44828962) (.v 58459794))) (.b (.b (.v 4880) (.v 35524777)) (.v 54920603))) (.b (.b (.b (.v 41289115) (.v 34870688)) (.v 45876307)) (.b (.b (.v 30671299) (.v 56363954)) (.v 85853842)))) (.b (.b (.b (.b (.v 73793987) (.v 56886683)) (.v 8259218)) (.b (.b (.v 11142227) (.v 68026819)) (.v 47188258))) (.b (.b (.b (.v 29493538) (.v 61867666)) (.v 31982019)) (.b (.b (.v 45483419) (.v 71829794)) (.v 22283347))))) (.b (.b (.b (.b (.b (.v 91490594) (.v 67765906)) (.b (.v 44696003) (.v 60949915))) (.b (.b (.v 25560475) (.v 64620834)) (.v 12846163))) (.b (.b (.b (.v 41816233) (.v 89653699)) (.v 32246050)) (.b (.b (.v 92669586) (.v 7341139)) (.v 62000050)))) (.b (.b (.b (.b (.v 91621010) (.v 49808467)) (.v 75629979)) (.b (.b (.v 54135074) (.v 93849234)) (.v 33033753))) (.b (.b (.b (.v 42992067) (.v 38929819)) (.v 4880)) (.b (.b (.v 20448339) (.v 28443075)) (.v 33687842)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 65143071) (.v 83102478)) (.b (.v 2229823) (.v 93717423))) (.b (.b (.v 76809135) (.v 80740639)) (.v 46796477))) (.b (.b (.b (.v 40765566) (.v 1600)) (.v 37880095)) (.b (.b (.v 29887246) (.v 36309118)) (.v 63833007)))) (.b (.b (.b (.b (.v 58070924) (.v 55576702)) (.v 72614831)) (.b (.b (.v 43254047) (.v 73403150)) (.v 656959))) (.b (.b (.b (.v 7869077) (.v 34997167)) (.v 76155662)) (.b (.b (.v 81791102) (.v 3409471)) (.v 78382902))))) (.b (.b (.b (.b (.b (.v 1600) (.v 65799087)) (.b (.v 88476430) (.v 76548222))) (.b (.b (.v 30804094) (.v 919103)) (.v 55050527))) (.b (.b (.b (.v 75104543) (.v 74713870)) (.v 8524437)) (.b (.b (.v 62784431) (.v 38666527)) (.v 77465726)))) (.b (.b (.b (.b (.v 40633263) (.v 38273311)) (.v 45090942)) (.b (.b (.v 1181247) (.v 56102917)) (.v 71174926))) (.b (.b (.b (.v 42470158) (.v 60821181)) (.v 83624879)) (.b (.b (.v 39454518) (.v 52169486)) (.v 2885183)))))) (.b (.b (.b (.b (.b (.b (.v 58593285) (.v 55443743)) (.b (.v 31590526) (.v 132671))) (.b (.b (.v 1967679) (.v 35652527)) (.v 90442510))) (.b (.b (.b (.v 28838670) (.v 71305342)) (.v 72483759)) (.b (.b (.v 75890975) (.v 56235916)) (.v 1600)))) (.b (.b (.b (.b (.v 40239391) (.v 66194190)) (.v 1312319)) (.b (.b (.v 94110639) (.v 61735199)) (.v 59771006))) (.b (.b (.b (.v 73926782) (.v 3147327)) (.v 37488438)) (.b (.b (.v 63048462) (.v 56625278)) (.v 78644143))))) (.b (.b (.b (.b (.b (.v 29231230) (.v 788031)) (.b (.v 59375903) (.v 88869646))) (.b (.b (.v 58988428) (.v 55969918)) (.v 72745903))) (.b (.b (.b (.v 69862319) (.v 50200863)) (.v 80218238)) (.b (.b (.v 8131221) (.v 36963247)) (.v 78514958)))) (.b (.b (.b (.b (.v 1836607) (.v 67244037)) (.v 68815630)) (.b (.b (.v 43649150) (.v 1600)) (.v 61473055))) (.b (.b (.b (.v 53084447) (.v 89918222)) (.v 2491967)) (.b (.b (.v 87294895) (.v 79954207)) (.v 33951421))))))) (.b (.b (.b (.b (.b (.b (.b (.v 76286078) (.v 1443391)) (.b (.v 44433695) (.v 71437070))) (.b (.b (.v 74320654) (.v 50727038)) (.v 32506799))) (.b (.b (.b (.v 72352687) (.v 39847734)) (.v 59508862)) (.b (.b (.v 394815) (.v 93324207)) (.v 83888910)))) (.b (.b (.b (.b (.v 1705535) (.v 78775215)) (.v 44960526)) (.b (.b (.v 80613053) (.v 9310869)) (.v 68419871))) (.b (.b (.b (.v 61341983) (.v 55711628)) (.v 1600)) (.b (.b (.v 54398981) (.v 58720543)) (.v 34736254))))) (.b (.b (.b (.b (.b (.v 29099830) (.v 34343694)) (.b (.v 2360895) (.v 91227055))) (.b (.b (.v 29623215) (.v 38797599)) (.v 46925950))) (.b (.b (.b (.v 58853502) (.v 3016255)) (.v 69075231)) (.b (.b (.v 68160270) (.v 52039357)) (.v 59904005)))) (.b (.b (.b (.b (.v 91097870) (.v 66848894)) (.v 86508463)) (.b (.b (.v 54001951) (.v 84282126)) (.v 8786581))) (.b (.b (.b (.v 1600) (.v 93979567)) (.v 58333068)) (.b (.b (.v 65407102) (.v 1050175)) (.v 48759071)))))) (.b (.b (.b (.b (.b (.b (.v 61213454) (.v 48892030)) (.b (.v 31327151) (.v 40370463))) (.b (.b (.v 75499318) (.v 35261198)) (.v 2623039))) (.b (.b (.b (.v 263743) (.v 93455279)) (.v 79432462)) (.b (.b (.v 54265982) (.v 3278399)) (.v 53346591)))) (.b (.b (.b (.b (.v 85200573) (.v 9048725)) (.v 69206303)) (.b (.b (.v 78252814) (.v 80873598)) (.v 88212399))) (.b (.b (.b (.v 69472261) (.v 60031263)) (.v 31852670)) (.b (.b (.v 1600) (.v 73532335)) (.v 55187340))))) (.b (.b (.b (.b (.b (.v 76415919) (.v 68682015)) (.b (.v 77729469) (.v 7606933))) (.b (.b (.v 2098751) (.v 64750511)) (.v 32901902))) (.b (.b (.b (.v 82709262) (.v 36046974)) (.v 59641861)) (.b (.b (.v 37355807) (.v 82447118)) (.v 2754111)))) (.b (.b (.b (.b (.v 53739807) (.v 83495694)) (.v 525887)) (.b (.b (.v 30278575) (.v 38405942)) (.v 79038590))) (.b (.b (.b (.v 70912126) (.v 1574463)) (.v 37749023)) (.b (.b (.v 54531980) (.v 60295294)) (.v 33424303)))))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def metadata : U1CertificateTable.Table Nat := (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 165399) (.v 5166197)) (.v 3998714)) (.b (.b (.v 4924596) (.v 3699553)) (.v 4961507))) (.b (.b (.b (.v 3113637) (.v 2765435)) (.v 635075)) (.b (.b (.v 1319114) (.v 3007266)) (.v 557230)))) (.b (.b (.b (.b (.v 386597) (.v 6358542)) (.v 2638471)) (.b (.b (.v 2763452) (.v 3912543)) (.v 1933824))) (.b (.b (.b (.v 3748634) (.v 186443)) (.v 2724548)) (.b (.v 884954) (.v 2089430))))) (.b (.b (.b (.b (.b (.v 2458119) (.v 1733109)) (.v 5154068)) (.b (.b (.v 747740) (.v 3485792)) (.v 6206835))) (.b (.b (.b (.v 1290434) (.v 2814525)) (.v 1741268)) (.b (.v 6235676) (.v 6370875)))) (.b (.b (.b (.b (.v 4199427) (.v 6165983)) (.v 36875)) (.b (.b (.v 4447348) (.v 3188266)) (.v 1618355))) (.b (.b (.b (.v 6120797) (.v 2351560)) (.v 3707828)) (.b (.v 2679318) (.v 520199)))))) (.b (.b (.b (.b (.b (.b (.v 1802599) (.v 1831288)) (.v 4481998)) (.b (.b (.v 102427) (.v 848161)) (.v 5510508))) (.b (.b (.b (.v 116195) (.v 749784)) (.v 1077388)) (.b (.b (.v 3613596) (.v 3052703)) (.v 3863469)))) (.b (.b (.b (.b (.v 2040308) (.v 2552471)) (.v 5068027)) (.b (.b (.v 3871667) (.v 4035682)) (.v 4875468))) (.b (.b (.b (.v 4944958) (.v 5600606)) (.v 3371833)) (.b (.v 1667521) (.v 4817947))))) (.b (.b (.b (.b (.b (.v 6227359) (.v 1511673)) (.v 5657837)) (.b (.b (.v 1712548) (.v 5452281)) (.v 315507))) (.b (.b (.b (.v 2515437) (.v 4682831)) (.v 2368106)) (.b (.v 210427) (.v 4412346)))) (.b (.b (.b (.b (.v 151589) (.v 479309)) (.v 422033)) (.b (.b (.v 5674347) (.v 3634692)) (.v 3642113))) (.b (.b (.b (.v 2138636) (.v 6194424)) (.v 4334669)) (.b (.v 3044073) (.v 5039190))))))) (.b (.b (.b (.b (.b (.b (.b (.v 3769159) (.v 4760634)) (.v 4047716)) (.b (.b (.v 5907876) (.v 267821)) (.v 5317949))) (.b (.b (.b (.v 4916317) (.v 2745030)) (.v 1454312)) (.b (.b (.v 2773547) (.v 5878731)) (.v 2167351)))) (.b (.b (.b (.b (.v 864469) (.v 5772722)) (.v 5580158)) (.b (.b (.v 3322669) (.v 4374579)) (.v 3892188))) (.b (.b (.b (.v 4318117) (.v 6512665)) (.v 3670789)) (.b (.v 2081156) (.v 3506992))))) (.b (.b (.b (.b (.b (.v 4260799) (.v 1269943)) (.v 6284678)) (.b (.b (.v 1327430) (.v 4973859)) (.v 1503479))) (.b (.b (.b (.v 1917275) (.v 594270)) (.v 2175547)) (.b (.v 4432996) (.v 3961719)))) (.b (.b (.b (.b (.v 5260550) (.v 6149317)) (.v 229474)) (.b (.b (.v 5289229) (.v 3364001)) (.v 6520904))) (.b (.b (.b (.v 335956) (.v 800190)) (.v 4142110)) (.b (.v 3478233) (.v 1974674)))))) (.b (.b (.b (.b (.b (.b (.v 655439) (.v 3072630)) (.v 5195038)) (.b (.b (.v 415276) (.v 1769580)) (.v 6456749))) (.b (.b (.b (.v 548877) (.v 8241)) (.v 1356150)) (.b (.b (.v 4576227) (.v 2188527)) (.v 2013866)))) (.b (.b (.b (.b (.v 3216147) (.v 3400385)) (.v 2494950)) (.b (.b (.v 4168726) (.v 1204621)) (.v 5694868))) (.b (.b (.b (.v 5686515) (.v 3990080)) (.v 3515269)) (.b (.v 1868234) (.v 5993786))))) (.b (.b (.b (.b (.b (.v 3756989) (.v 893182)) (.v 2322879)) (.b (.b (.v 2261546) (.v 2359848)) (.v 1376634))) (.b (.b (.b (.v 3093114) (.v 3041952)) (.v 2560665)) (.b (.v 684241) (.v 2031987)))) (.b (.b (.b (.b (.v 1311082) (.v 6242471)) (.v 643106)) (.b (.b (.v 663756) (.v 1683498)) (.v 2908908))) (.b (.b (.b (.v 3121916) (.v 5901438)) (.v 4547672)) (.b (.v 3662760) (.v 3021437)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 1966479) (.v 4297633)) (.v 3978229)) (.b (.b (.v 6071756) (.v 787822)) (.v 5125390))) (.b (.b (.b (.v 3933037) (.v 2152855)) (.v 1433827)) (.b (.b (.v 1790267) (.v 4567482)) (.v 1134904)))) (.b (.b (.b (.b (.v 622746) (.v 6292952)) (.v 2097709)) (.b (.b (.v 2902763) (.v 2687526)) (.v 3101467))) (.b (.b (.b (.v 4076394) (.v 1195539)) (.v 2917104)) (.b (.v 1261756) (.v 3257195))))) (.b (.b (.b (.b (.b (.v 3441399) (.v 3160913)) (.v 5465278)) (.b (.b (.v 1055027) (.v 4153964)) (.v 6350352))) (.b (.b (.b (.v 1532157) (.v 238944)) (.v 1982991)) (.b (.v 1647036) (.v 6492190)))) (.b (.b (.b (.b (.v 4633709) (.v 200795)) (.v 180311)) (.b (.b (.v 4754635) (.v 2736466)) (.v 5965232))) (.b (.b (.b (.v 499836) (.v 2408843)) (.v 3806115)) (.b (.v 3498718) (.v 2666990)))))) (.b (.b (.b (.b (.b (.b (.v 4588559) (.v 5616705)) (.v 4838599)) (.b (.b (.v 222717) (.v 1368642)) (.v 5703064))) (.b (.b (.b (.v 308754) (.v 5002397)) (.v 1192267)) (.b (.b (.v 4105074) (.v 5957127)) (.v 5838261)))) (.b (.b (.b (.b (.v 2474590) (.v 3380023)) (.v 1155396)) (.b (.b (.v 4064226) (.v 4347121)) (.v 5309750))) (.b (.b (.b (.v 5301397) (.v 1233157)) (.v 3861317)) (.b (.v 1696038) (.v 5010506))))) (.b (.b (.b (.b (.b (.v 971029) (.v 2445784)) (.v 5944787)) (.b (.b (.v 1905107) (.v 6108138)) (.v 905317))) (.b (.b (.b (.v 2900555) (.v 2831230)) (.v 2437595)) (.b (.v 280076) (.v 1048707)))) (.b (.b (.b (.b (.v 491682) (.v 6016293)) (.v 471195)) (.b (.b (.v 6030786) (.v 6312058)) (.v 122948))) (.b (.b (.b (.v 3285796) (.v 5057587)) (.v 4527225)) (.b (.v 3228478) (.v 2331155))))))) (.b (.b (.b (.b (.b (.b (.b (.v 5735719) (.v 6155611)) (.v 4453481)) (.b (.b (.v 58837) (.v 4797394)) (.v 6022467))) (.b (.b (.b (.v 5899597) (.v 577599)) (.v 950544)) (.b (.b (.v 3449716) (.v 3527625)) (.v 2716349)))) (.b (.b (.b (.b (.v 1606026) (.v 393352)) (.v 5752231)) (.b (.b (.v 3679108) (.v 4809026)) (.v 4133911))) (.b (.b (.b (.v 4731914) (.v 1839437)) (.v 3179274)) (.b (.v 2060671) (.v 4191111))))) (.b (.b (.b (.b (.b (.v 5244079) (.v 1184073)) (.v 6264193)) (.b (.b (.v 1519989) (.v 5645673)) (.v 4289439))) (.b (.b (.b (.v 2158998) (.v 3728310)) (.v 2245198)) (.b (.v 6397956) (.v 6092119)))) (.b (.b (.b (.b (.v 5809548) (.v 1597710)) (.v 372870)) (.b (.b (.v 5481788) (.v 3571822)) (.v 4084747))) (.b (.b (.b (.v 2302516) (.v 6049982)) (.v 4846628)) (.b (.v 2871877) (.v 4228140)))))) (.b (.b (.b (.b (.b (.b (.v 1474839) (.v 3150511)) (.v 5174553)) (.b (.b (.v 608429) (.v 4617114)) (.v 6137346))) (.b (.b (.b (.v 962674) (.v 3814310)) (.v 1577385)) (.b (.b (.v 5559507) (.v 46265)) (.v 5877194)))) (.b (.b (.b (.b (.v 3457870) (.v 5231744)) (.v 4605068)) (.b (.b (.v 4308037) (.v 5210173)) (.v 6215147))) (.b (.b (.b (.v 5928238) (.v 2859984)) (.v 4219787)) (.b (.v 2052639) (.v 6186552))))) (.b (.b (.b (.b (.b (.v 5723549) (.v 4055910)) (.v 2957954)) (.b (.b (.v 2460301) (.v 6435676)) (.v 1896909))) (.b (.b (.b (.v 3334837) (.v 2425624)) (.v 2581112)) (.b (.v 712758) (.v 1569191)))) (.b (.b (.b (.b (.v 2294362) (.v 1995161)) (.v 585913)) (.b (.b (.v 827636) (.v 4539793)) (.v 6483989))) (.b (.b (.b (.v 5088476) (.v 2589020)) (.v 4768951)) (.b (.v 4019199) (.v 5117195))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.v 983199) (.v 5858672)) (.v 4654072)) (.b (.b (.v 4932790) (.v 1782025)) (.v 4981954))) (.b (.b (.b (.v 3277642) (.v 1220909)) (.v 757985)) (.b (.b (.v 1483156) (.v 4048898)) (.v 1106228)))) (.b (.b (.b (.b (.v 430187) (.v 3265269)) (.v 2282067)) (.b (.b (.v 2888387) (.v 2573184)) (.v 2609666))) (.b (.b (.b (.v 3883835) (.v 1177079)) (.v 2753224)) (.b (.v 1069359) (.v 3207826))))) (.b (.b (.b (.b (.b (.v 2621999) (.v 1396957)) (.v 5272881)) (.b (.b (.v 1085707) (.v 4276786)) (.v 6329905))) (.b (.b (.b (.v 1339598) (.v 2650963)) (.v 1761712)) (.b (.v 6542787) (.v 1704232)))) (.b (.b (.b (.b (.v 4391986) (.v 6534628)) (.v 131104)) (.b (.b (.v 4854947) (.v 1127190)) (.v 4404315))) (.b (.b (.b (.v 6477236) (.v 2544357)) (.v 3736504)) (.b (.v 2843360) (.v 1249428)))))) (.b (.b (.b (.b (.b (.b (.v 2785879) (.v 3306319)) (.v 4646040)) (.b (.b (.v 47171) (.v 3620957)) (.v 5530952))) (.b (.b (.b (.v 144874) (.v 913671)) (.v 1163591)) (.b (.b (.v 3777476) (.v 3797890)) (.v 4953311)))) (.b (.b (.b (.b (.v 2232867) (.v 2880071)) (.v 4883669)) (.b (.b (.v 3910619) (.v 5181682)) (.v 5145874))) (.b (.b (.b (.v 5059674) (.v 6505429)) (.v 3420995)) (.b (.v 1675675) (.v 4162592))))) (.b (.b (.b (.b (.b (.v 6391239) (.v 2118109)) (.v 5821879)) (.b (.b (.v 1755596) (.v 1442295)) (.v 364671))) (.b (.b (.b (.v 2707996) (.v 4555857)) (.v 2388553)) (.b (.v 258113) (.v 4904144)))) (.b (.b (.b (.b (.v 329277) (.v 5366950)) (.v 450672)) (.b (.b (.v 5594515) (.v 700474)) (.v 6428073))) (.b (.b (.b (.v 2146830) (.v 5551110)) (.v 4355113)) (.b (.v 3064436) (.v 167445))))))) (.b (.b (.b (.b (.b (.b (.b (.v 4752439) (.v 5444953)) (.v 4211758)) (.b (.b (.v 5916070) (.v 6342005)) (.v 5346625))) (.b (.b (.b (.v 5080322) (.v 6463502)) (.v 921868)) (.b (.b (.v 2802388) (.v 5359155)) (.v 2523790)))) (.b (.b (.b (.b (.v 1057028) (.v 5395589)) (.v 5743914)) (.b (.b (.v 3300181) (.v 3171894)) (.v 3970035))) (.b (.b (.b (.v 4510676) (.v 942272)) (.v 3158830)) (.b (.v 1405313) (.v 3842829))))) (.b (.b (.b (.b (.b (.v 4424679) (.v 469161)) (.v 5608835)) (.b (.b (.v 1313134) (.v 606963)) (.v 3900389))) (.b (.b (.b (.v 1945954) (.v 3785670)) (.v 2195994)) (.b (.v 5416276) (.v 4625393)))) (.b (.b (.b (.b (.v 5375266) (.v 5008649)) (.v 249959)) (.b (.b (.v 5315893) (.v 771410)) (.v 3920864))) (.b (.b (.b (.v 344150) (.v 6178236)) (.v 4170786)) (.b (.v 2851514) (.v 5018663)))))) (.b (.b (.b (.b (.b (.b (.v 819319) (.v 2986760)) (.v 5850396)) (.b (.b (.v 536709) (.v 4781288)) (.v 6014438))) (.b (.b (.b (.v 741436) (.v 172721)) (.v 1548709)) (.b (.b (.v 5252396) (.v 5329239)) (.v 4248464)))) (.b (.b (.b (.b (.v 3408706) (.v 4711592)) (.v 3941356)) (.b (.b (.v 4305949) (.v 3720438)) (.v 6378906))) (.b (.b (.b (.v 5715194) (.v 3826800)) (.v 3543945)) (.b (.v 1888597) (.v 5338431))))) (.b (.b (.b (.b (.b (.v 4740269) (.v 2069021)) (.v 2794198)) (.b (.b (.v 2503269) (.v 2110065)) (.v 1540510))) (.b (.b (.b (.v 3142278) (.v 3584670)) (.v 3236507)) (.b (.v 692270) (.v 2224546)))) (.b (.b (.b (.b (.v 2130357) (.v 6321673)) (.v 565429)) (.b (.b (.v 807149) (.v 1754250)) (.v 857626))) (.b (.b (.b (.v 3130110) (.v 3556071)) (.v 4691108)) (.b (.v 3855157) (.v 4326510)))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.v 2949759) (.v 4596881)) (.v 4027353)) (.b (.b (.v 6079950) (.v 5137960)) (.v 5223555))) (.b (.b (.b (.v 4097042) (.v 1655393)) (.v 778470)) (.b (.b (.v 2466436) (.v 1028387)) (.v 1298667)))) (.b (.b (.b (.b (.v 671910) (.v 95706)) (.v 5108839)) (.b (.b (.v 3080946) (.v 2217194)) (.v 3314471))) (.b (.b (.b (.v 4125558) (.v 4006582)) (.v 2994947)) (.b (.v 1425798) (.v 3834667))))) (.b (.b (.b (.b (.b (.v 3605279) (.v 5473472)) (.v 5629320)) (.b (.b (.v 1278266) (.v 4702831)) (.v 1114429))) (.b (.b (.b (.v 1724716) (.v 2204184)) (.v 2003435)) (.b (.v 2630316) (.v 1491151)))) (.b (.b (.b (.b (.v 4826268) (.v 721110)) (.v 6407711)) (.b (.b (.v 5047506) (.v 2381305)) (.v 6447120))) (.b (.b (.b (.v 508030) (.v 4469874)) (.v 3949551)) (.b (.v 2822875) (.v 1810921)))))) (.b (.b (.b (.b (.b (.b (.v 5571839) (.v 4441151)) (.v 5030996)) (.b (.b (.v 294986) (.v 287988)) (.v 5780907))) (.b (.b (.b (.v 357918) (.v 835673)) (.v 1212714)) (.b (.b (.v 4269116) (.v 1590650)) (.v 6129150)))) (.b (.b (.b (.b (.v 3023588) (.v 3244860)) (.v 1819108)) (.b (.b (.v 4113390) (.v 2024635)) (.v 5666149))) (.b (.b (.b (.v 5493956) (.v 2396748)) (.v 3429066)) (.b (.v 1860080) (.v 5801232))))) (.b (.b (.b (.b (.b (.v 1954309) (.v 3015272)) (.v 6256161)) (.b (.b (.v 1894907) (.v 5936181)) (.v 1347951))) (.b (.b (.b (.v 2929234) (.v 1413668)) (.v 2531989)) (.b (.v 442518) (.v 1241266)))) (.b (.b (.b (.b (.v 1147077) (.v 6418603)) (.v 1005725)) (.b (.b (.v 16428) (.v 5972450)) (.v 1462627))) (.b (.b (.b (.v 3293990) (.v 4895748)) (.v 5203067)) (.b (.v 3470201) (.v 2658833))))))) (.b (.b (.b (.b (.b (.b (.b (.v 1519) (.v 2202030)) (.v 4461635)) (.b (.b (.v 73748) (.v 1012048)) (.v 5387595))) (.b (.b (.b (.v 6063602) (.v 1562150)) (.v 1020155)) (.b (.b (.v 3593109) (.v 3200399)) (.v 3343190)))) (.b (.b (.b (.b (.v 1847749) (.v 458895)) (.v 5424431)) (.b (.b (.v 3607468) (.v 4989539)) (.v 4490310))) (.b (.b (.b (.v 4867115) (.v 5764359)) (.v 3351386)) (.b (.v 1384828) (.v 4383665))))) (.b (.b (.b (.b (.b (.v 5407959) (.v 2011832)) (.v 5637474)) (.b (.b (.v 1616285) (.v 1040729)) (.v 5866949))) (.b (.b (.b (.v 2273714) (.v 4518871)) (.v 2339430)) (.b (.v 87517) (.v 4869338)))) (.b (.b (.b (.b (.v 6002107) (.v 1626386)) (.v 401546)) (.b (.b (.v 5455204) (.v 6100527)) (.v 4719786))) (.b (.b (.b (.v 2310710) (.v 934240)) (.v 4240275)) (.b (.v 3035919) (.v 4363058)))))) (.b (.b (.b (.b (.b (.b (.v 1638719) (.v 2978399)) (.v 5829911)) (.b (.b (.v 729268) (.v 5436114)) (.v 6157793))) (.b (.b (.b (.v 1097875) (.v 5887424)) (.v 2253227)) (.b (.v 5588348) (.v 6300901)))) (.b (.b (.b (.b (.v 3650429) (.v 5539142)) (.v 5280910)) (.b (.b (.v 4498508) (.v 6462131)) (.v 67030))) (.b (.b (.b (.v 6042954) (.v 1876422)) (.v 3564392)) (.b (.v 2486921) (.v 528393))))) (.b (.b (.b (.b (.b (.v 194038) (.v 4662422)) (.v 2966271)) (.b (.b (.v 2695828) (.v 4182804)) (.v 1925628))) (.b (.b (.b (.v 3691276) (.v 3392520)) (.v 2601635)) (.b (.v 876800) (.v 2417105)))) (.b (.b (.b (.b (.v 2937549) (.v 999710)) (.v 614428)) (.b (.b (.v 991516) (.v 5791800)) (.v 30159))) (.b (.b (.b (.v 5096670) (.v 3535758)) (.v 4789395)) (.b (.v 4674557) (.v 5502349))))))))))
def initial (i : Nat) := (U1CertificateTable.get certificate i).1
def upper (i : Nat) := (U1CertificateTable.get certificate i).2.1
def refs (i : Nat) := (U1CertificateTable.get certificate i).2.2
def treeN (k u : Nat) := (U1CertificateTable.get geometry (k*40+u))%131072
def coordN (k u : Nat) := (U1CertificateTable.get geometry (k*40+u))/131072
def columnsN (i : Nat) : Nat × Nat :=
  let co := (U1CertificateTable.get metadata i)%2048
  (co/40,co%40)
def origin (i : Nat) := (U1CertificateTable.get metadata i)/2048
def I (i : Nat) := integers 719 (initial i)
def A (i : Nat) := naturalTwo 719 (initial i)
def U (i : Nat) := unpack 719 (upper i)
def R (i : Nat) := unpack 719 (refs i)
def nodeCheck (i : Nat) := U1NaturalGeometry.treeCheck (r:=40) PN QN treeN (i/40) (i%40) &&
  U1NaturalGeometry.coordinateCheck (r:=40) 719 treeN coordN columnsN (i/40) (i%40)
def sourceCheck (i : Nat) := U1NaturalGeometry.sourceCheck (r:=40) PN QN coordN origin I i
def modCheck (i : Nat) := U1NaturalCertificateTwo.checkRow 719 i A U R &&
  (I i).all (fun e => decide (e.1 < 719))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node0 : U1CertificateChunks.check nodeCheck 1600 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node1 : U1CertificateChunks.check nodeCheck 1600 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node2 : U1CertificateChunks.check nodeCheck 1600 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node3 : U1CertificateChunks.check nodeCheck 1600 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node4 : U1CertificateChunks.check nodeCheck 1600 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node5 : U1CertificateChunks.check nodeCheck 1600 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node6 : U1CertificateChunks.check nodeCheck 1600 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node7 : U1CertificateChunks.check nodeCheck 1600 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node8 : U1CertificateChunks.check nodeCheck 1600 64 8=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node9 : U1CertificateChunks.check nodeCheck 1600 64 9=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node10 : U1CertificateChunks.check nodeCheck 1600 64 10=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node11 : U1CertificateChunks.check nodeCheck 1600 64 11=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node12 : U1CertificateChunks.check nodeCheck 1600 64 12=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node13 : U1CertificateChunks.check nodeCheck 1600 64 13=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node14 : U1CertificateChunks.check nodeCheck 1600 64 14=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node15 : U1CertificateChunks.check nodeCheck 1600 64 15=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node16 : U1CertificateChunks.check nodeCheck 1600 64 16=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node17 : U1CertificateChunks.check nodeCheck 1600 64 17=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node18 : U1CertificateChunks.check nodeCheck 1600 64 18=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node19 : U1CertificateChunks.check nodeCheck 1600 64 19=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node20 : U1CertificateChunks.check nodeCheck 1600 64 20=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node21 : U1CertificateChunks.check nodeCheck 1600 64 21=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node22 : U1CertificateChunks.check nodeCheck 1600 64 22=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node23 : U1CertificateChunks.check nodeCheck 1600 64 23=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node24 : U1CertificateChunks.check nodeCheck 1600 64 24=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Node25 : U1CertificateChunks.check nodeCheck 1600 64 25=true := by
  decide +kernel
lemma nodeChecked : ∀ j : Fin 26, U1CertificateChunks.check nodeCheck 1600 64 j.val=true := by
  intro j
  fin_cases j
  · exact Node0
  · exact Node1
  · exact Node2
  · exact Node3
  · exact Node4
  · exact Node5
  · exact Node6
  · exact Node7
  · exact Node8
  · exact Node9
  · exact Node10
  · exact Node11
  · exact Node12
  · exact Node13
  · exact Node14
  · exact Node15
  · exact Node16
  · exact Node17
  · exact Node18
  · exact Node19
  · exact Node20
  · exact Node21
  · exact Node22
  · exact Node23
  · exact Node24
  · exact Node25
lemma nodeValid : ∀ i < 1600, nodeCheck i=true :=
  U1CertificateChunks.sound nodeCheck 1600 64 (by decide) nodeChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source0 : U1CertificateChunks.check sourceCheck 719 64 0=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source1 : U1CertificateChunks.check sourceCheck 719 64 1=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source2 : U1CertificateChunks.check sourceCheck 719 64 2=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source3 : U1CertificateChunks.check sourceCheck 719 64 3=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source4 : U1CertificateChunks.check sourceCheck 719 64 4=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source5 : U1CertificateChunks.check sourceCheck 719 64 5=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source6 : U1CertificateChunks.check sourceCheck 719 64 6=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source7 : U1CertificateChunks.check sourceCheck 719 64 7=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source8 : U1CertificateChunks.check sourceCheck 719 64 8=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source9 : U1CertificateChunks.check sourceCheck 719 64 9=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source10 : U1CertificateChunks.check sourceCheck 719 64 10=true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Source11 : U1CertificateChunks.check sourceCheck 719 64 11=true := by
  decide +kernel
lemma sourceChecked : ∀ j : Fin 12, U1CertificateChunks.check sourceCheck 719 64 j.val=true := by
  intro j
  fin_cases j
  · exact Source0
  · exact Source1
  · exact Source2
  · exact Source3
  · exact Source4
  · exact Source5
  · exact Source6
  · exact Source7
  · exact Source8
  · exact Source9
  · exact Source10
  · exact Source11
lemma sourceValid : ∀ i < 719, sourceCheck i=true :=
  U1CertificateChunks.sound sourceCheck 719 64 (by decide) sourceChecked
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod0 : U1CertificateChunks.check modCheck 719 16 0=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod1 : U1CertificateChunks.check modCheck 719 16 1=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod2 : U1CertificateChunks.check modCheck 719 16 2=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod3 : U1CertificateChunks.check modCheck 719 16 3=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod4 : U1CertificateChunks.check modCheck 719 16 4=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod5 : U1CertificateChunks.check modCheck 719 16 5=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod6 : U1CertificateChunks.check modCheck 719 16 6=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod7 : U1CertificateChunks.check modCheck 719 16 7=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod8 : U1CertificateChunks.check modCheck 719 16 8=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod9 : U1CertificateChunks.check modCheck 719 16 9=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod10 : U1CertificateChunks.check modCheck 719 16 10=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod11 : U1CertificateChunks.check modCheck 719 16 11=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod12 : U1CertificateChunks.check modCheck 719 16 12=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod13 : U1CertificateChunks.check modCheck 719 16 13=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod14 : U1CertificateChunks.check modCheck 719 16 14=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod15 : U1CertificateChunks.check modCheck 719 16 15=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod16 : U1CertificateChunks.check modCheck 719 16 16=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod17 : U1CertificateChunks.check modCheck 719 16 17=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod18 : U1CertificateChunks.check modCheck 719 16 18=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod19 : U1CertificateChunks.check modCheck 719 16 19=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod20 : U1CertificateChunks.check modCheck 719 16 20=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod21 : U1CertificateChunks.check modCheck 719 16 21=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod22 : U1CertificateChunks.check modCheck 719 16 22=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod23 : U1CertificateChunks.check modCheck 719 16 23=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod24 : U1CertificateChunks.check modCheck 719 16 24=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod25 : U1CertificateChunks.check modCheck 719 16 25=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod26 : U1CertificateChunks.check modCheck 719 16 26=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod27 : U1CertificateChunks.check modCheck 719 16 27=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod28 : U1CertificateChunks.check modCheck 719 16 28=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod29 : U1CertificateChunks.check modCheck 719 16 29=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod30 : U1CertificateChunks.check modCheck 719 16 30=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod31 : U1CertificateChunks.check modCheck 719 16 31=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod32 : U1CertificateChunks.check modCheck 719 16 32=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod33 : U1CertificateChunks.check modCheck 719 16 33=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod34 : U1CertificateChunks.check modCheck 719 16 34=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod35 : U1CertificateChunks.check modCheck 719 16 35=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod36 : U1CertificateChunks.check modCheck 719 16 36=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod37 : U1CertificateChunks.check modCheck 719 16 37=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod38 : U1CertificateChunks.check modCheck 719 16 38=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod39 : U1CertificateChunks.check modCheck 719 16 39=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod40 : U1CertificateChunks.check modCheck 719 16 40=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod41 : U1CertificateChunks.check modCheck 719 16 41=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod42 : U1CertificateChunks.check modCheck 719 16 42=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod43 : U1CertificateChunks.check modCheck 719 16 43=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
abbrev Mod44 : U1CertificateChunks.check modCheck 719 16 44=true := by
  apply U1CertificateChunks.of_fin
  intro t
  fin_cases t <;> decide +kernel
lemma modChecked : ∀ j : Fin 45, U1CertificateChunks.check modCheck 719 16 j.val=true := by
  intro j
  fin_cases j
  · exact Mod0
  · exact Mod1
  · exact Mod2
  · exact Mod3
  · exact Mod4
  · exact Mod5
  · exact Mod6
  · exact Mod7
  · exact Mod8
  · exact Mod9
  · exact Mod10
  · exact Mod11
  · exact Mod12
  · exact Mod13
  · exact Mod14
  · exact Mod15
  · exact Mod16
  · exact Mod17
  · exact Mod18
  · exact Mod19
  · exact Mod20
  · exact Mod21
  · exact Mod22
  · exact Mod23
  · exact Mod24
  · exact Mod25
  · exact Mod26
  · exact Mod27
  · exact Mod28
  · exact Mod29
  · exact Mod30
  · exact Mod31
  · exact Mod32
  · exact Mod33
  · exact Mod34
  · exact Mod35
  · exact Mod36
  · exact Mod37
  · exact Mod38
  · exact Mod39
  · exact Mod40
  · exact Mod41
  · exact Mod42
  · exact Mod43
  · exact Mod44
lemma modValid : ∀ i < 719, modCheck i=true :=
  U1CertificateChunks.sound modCheck 719 16 (by decide) modChecked
lemma kernel : ∀ (F : ZMod 40 → ZMod 40 → ℂ),
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → U1FiniteCyclic.mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → U1FiniteCyclic.mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j := by
  refine U1NaturalGeometry.kernel_two (r:=40) (by decide) 719 PN QN P Q
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    (fun u hu => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    treeN coordN columnsN origin I A U R
    (fun i _ => U1PackedRows.naturalTwo_cast 719 (initial i)) ?_ sourceValid modValid
  intro k hk u hu
  have h := nodeValid (k*40+u) (by omega)
  have hd : (k*40+u)/40=k := by omega
  have hr : (k*40+u)%40=u := by omega
  simpa only [nodeCheck,hd,hr] using h
end Seed23_33_40


namespace U1FiniteCyclic

open scoped BigOperators

variable {G I U V : Type*} [AddCommGroup G] [Fintype I]

lemma commutators (χ : G → I → ℂ)
    (law : ∀ a b t, χ (a+b) t=χ a t*χ b t)
    (fourier : Function.Injective (fun N : I → I → ℂ => fun i j : G =>
      ∑ s, ∑ t, χ i s*(N s t*χ j t)))
    (one a b c : G) (distinct : Function.Injective (χ one)) (P : U → G) (Q : V → G)
    (kernel : ∀ F : G → G → ℂ,
      (∀ k u, F k (P u+one)=F k (P u)) →
      (∀ k v, F k (k-Q v-one)=F k (k-Q v)) →
      (∀ k u, mixed a b c F k (P u)=0) →
      (∀ k v, mixed a b c F k (k-Q v-a)=0) →
      ∀ k i j, F k i=F k j)
    (E : I → I → ℂ)
    (leftOne : ∀ u t, ∑ s, χ (P u) s*((χ one s-χ one t)*E s t)=0)
    (leftMix : ∀ u t, ∑ s, χ (P u) s*
      (((χ a s+χ b s+χ c s)-(χ a t+χ b t+χ c t))*E s t)=0)
    (rightOne : ∀ v s, ∑ t, ((χ one s-χ one t)*E s t)*χ (Q v) t=0)
    (rightMix : ∀ v s, ∑ t,
      (((χ a s+χ b s+χ c s)-(χ a t+χ b t+χ c t))*E s t)*χ (Q v) t=0) :
    ∀ s t, s≠t → E s t=0 := by
  let M (i j : G) := ∑ s, ∑ t, χ i s*(E s t*χ j t)
  let C (f : I → ℂ) (i j : G) := ∑ s, ∑ t, χ i s*(((f s-f t)*E s t)*χ j t)
  let μ (s : I) := χ a s+χ b s+χ c s
  have shift (d i j : G) : M (i+d) j-M i (j+d)=C (χ d) i j := by
    simp only [M,C,law,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have addC (i j : G) : C μ i j=C (χ a) i j+C (χ b) i j+C (χ c) i j := by
    have expand (s t : I) : (μ s-μ t)*E s t =
        (χ a s-χ a t)*E s t+(χ b s-χ b t)*E s t+(χ c s-χ c t)*E s t := by
      dsimp [μ]
      ring
    simp only [C,expand,add_mul,mul_add,Finset.sum_add_distrib]
  have leftZero (f : I → ℂ)
      (h : ∀ u t, ∑ s, χ (P u) s*((f s-f t)*E s t)=0) (u : U) (j : G) : C f (P u) j=0 := by
    dsimp only [C]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t, (∑ s, χ (P u) s*((f s-f t)*E s t))*χ j t := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = 0 := by simp [h]
  have rightZero (f : I → ℂ)
      (h : ∀ v s, ∑ t, ((f s-f t)*E s t)*χ (Q v) t=0) (v : V) (i : G) : C f i (Q v)=0 := by
    dsimp only [C]
    simp only [←Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]
  let F (k u : G) := M u (k-u)
  have unitLeft (k : G) (u : U) : F k (P u+one)=F k (P u) := by
    have h := shift one (P u) (k-P u-one)
    rw [leftZero (χ one) leftOne] at h
    apply sub_eq_zero.mp
    simpa only [F,show P u+(k-P u-one)=k-one by abel,
      show k-P u-one+one=k-P u by abel,
      show k-(P u+one)=k-P u-one by abel] using h
  have unitRight (k : G) (v : V) : F k (k-Q v-one)=F k (k-Q v) := by
    have h := shift one (k-Q v-one) (Q v)
    rw [rightZero (χ one) rightOne] at h
    have hh := sub_eq_zero.mp h
    dsimp only [F]
    rw [show k-(k-Q v-one)=Q v+one by abel,show k-(k-Q v)=Q v by abel]
    simpa only [show k-Q v-one+one=k-Q v by abel] using hh.symm
  have difference (d k u : G) :
      F (k+d-a) (u+d)-F (k+d-a) u=C (χ d) u (k-u-a) := by
    rw [←shift]
    dsimp only [F]
    congr 1 <;> congr 1 <;> abel
  have mixValue (k u : G) : mixed a b c F k u=C μ u (k-u-a) := by
    rw [addC]
    unfold mixed
    have h := difference a k u
    simp only [add_sub_cancel_right] at h
    rw [h,difference b k u,difference c k u]
  have all := kernel F unitLeft unitRight
    (fun k u => (mixValue k (P u)).trans (leftZero μ leftMix u (k-P u-a)))
    (by
      intro k v
      rw [mixValue,show k-(k-Q v-a)-a=Q v by abel]
      exact rightZero μ rightMix v (k-Q v-a))
  have zero (i j : G) : C (χ one) i j=0 := by
    rw [←shift,sub_eq_zero]
    have h := all (i+j+one) (i+one) i
    simpa only [F,show i+j+one-(i+one)=j by abel,
      show i+j+one-i=j+one by abel] using h
  have annihilated : (fun s t => (χ one s-χ one t)*E s t)=(0 : I → I → ℂ) := by
    apply fourier
    funext i j
    simpa only [Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero] using zero i j
  intro s t ne
  have h := congrFun (congrFun annihilated s) t
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (distinct.ne ne))

end U1FiniteCyclic

namespace U1FiniteCyclic

open scoped BigOperators

def Kernel {r : Nat} [NeZero r] (P Q : Finset (ZMod r)) : Prop :=
  ∀ F : ZMod r → ZMod r → ℂ,
    (∀ k u, u∈P → F k (u+1)=F k u) →
    (∀ k v, v∈Q → F k (k-v-1)=F k (k-v)) →
    (∀ k u, u∈P → mixed 2 3 (-1) F k u=0) →
    (∀ k v, v∈Q → mixed 2 3 (-1) F k (k-v-2)=0) →
    ∀ k i j, F k i=F k j

lemma tangent {r b n : Nat} [NeZero r] (P Q : Finset (ZMod r))
    (pCard : P.card+b=r) (qCard : Q.card+n=r) (hKernel : Kernel P Q) :
    ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin 3 → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin 3 → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
        T i j k=∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  classical
  have choose {m : Nat} (F : Finset (ZMod r)) (count : F.card+m=r) :
      ∃ J : Fin m ↪ ZMod r, ∀ i, J i∉F := by
    have size : Fintype.card (Fin m)=Fintype.card (↥(Fᶜ) : Type) := by
      rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,ZMod.card]
      omega
    let e := Fintype.equivOfCardEq size
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),
      fun i => Finset.mem_compl.mp (e i).property⟩
  obtain ⟨Y,avoidY⟩ := choose P pCard
  obtain ⟨Z,avoidZ⟩ := choose Q qCard
  let e := (ZMod.finEquiv r).toEquiv
  let χ (i : ZMod r) (s : Fin r) : ℂ := ZMod.stdAddChar (e s*i)
  have law (a b : ZMod r) (t : Fin r) : χ (a+b) t=χ a t*χ b t := by
    simp only [χ,mul_add,AddChar.map_add_eq_mul]
  have injective : Function.Injective (χ 1) := by
    simpa only [χ,mul_one,Function.comp_def] using ZMod.injective_stdAddChar.comp e.injective
  have orth (i j : ZMod r) : ∑ s, χ i s*χ (-j) s = if i=j then (r:ℂ) else 0 := by
    calc
      _ = ∑ s : Fin r, ZMod.stdAddChar (e s*(i-j)) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← law,← sub_eq_add_neg]
      _ = ∑ t : ZMod r, ZMod.stdAddChar (t*(i-j)) := e.sum_comp (fun t : ZMod r => ZMod.stdAddChar (t*(i-j)))
      _ = _ := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
        by_cases h : i=j <;> simp [h,sub_eq_zero]
  have separates (a b : Fin r → ℂ) (test : ∀ i : ZMod r, ∑ s, χ i s*a s=∑ s, χ i s*b s) : a=b := by
    have eq : (fun j => a (e.symm j))=(fun j => b (e.symm j)) := by
      apply ZMod.dft.injective
      funext i
      rw [ZMod.dft_apply,ZMod.dft_apply]
      simp only [smul_eq_mul]
      rw [← e.sum_comp (fun t : ZMod r => ZMod.stdAddChar (-(t*i))*a (e.symm t)),
        ← e.sum_comp (fun t : ZMod r => ZMod.stdAddChar (-(t*i))*b (e.symm t))]
      simpa only [e.symm_apply_apply,χ,mul_neg] using test (-i)
    funext s
    simpa only [e.symm_apply_apply] using congrFun eq (e s)
  have fourier : Function.Injective (fun N : Fin r → Fin r → ℂ => fun i j : ZMod r =>
      ∑ s, ∑ t, χ i s*(N s t*χ j t)) := by
    intro A B he
    have each (j : ZMod r) : (fun s => ∑ t, A s t*χ j t)=(fun s => ∑ t, B s t*χ j t) := by
      apply separates
      intro i
      simpa only [Finset.mul_sum] using congrFun (congrFun he i) j
    funext s
    apply separates
    intro j
    simpa only [mul_comm (χ j _)] using congrFun (each j) s
  let frame {m : ℕ} (H : Fin m ↪ ZMod r) : Matrix (Fin r) (Fin m) ℂ := fun s j => χ (-(H j)) s
  let dual {m : ℕ} (H : Fin m ↪ ZMod r) : Matrix (Fin m) (Fin r) ℂ := fun j s => χ (H j) s / r
  have frameId {m : ℕ} (H : Fin m ↪ ZMod r) : dual H * frame H=1 := by
    ext i j
    change (∑ s, (χ (H i) s/r)*χ (-(H j)) s)=_
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,orth]
    by_cases h : i=j
    · subst j
      simp [NeZero.ne r]
    · simp [h,H.injective.ne h]
  have embed : Function.Injective (fun N : Matrix (Fin b) (Fin n) ℂ => frame Y*N*(frame Z).transpose) := by
    intro A B eq
    have extract (N : Matrix (Fin b) (Fin n) ℂ) :
        (dual Y)*(frame Y*N*(frame Z).transpose)*(dual Z).transpose=N := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frameId,Matrix.one_mul,Matrix.mul_assoc,
        ← Matrix.transpose_mul,frameId,Matrix.transpose_one,Matrix.mul_one]
    exact (extract A).symm.trans ((congrArg (fun N => (dual Y)*N*(dual Z).transpose) eq).trans (extract B))
  have annihilate {m : ℕ} (A : Finset (ZMod r)) (H : Fin m ↪ ZMod r) (avoid : ∀ j, H j∉A) :
      (Matrix.of (fun (i : A) (t : Fin r) => χ i.val t))*frame H=0 := by
    ext i j
    change (∑ s, χ i.val s*χ (-(H j)) s)=0
    have ne : i.val≠H j := fun h => avoid j (h ▸ i.property)
    rw [orth,if_neg ne]
  let μ (s : Fin r) := χ 2 s+χ 3 s+χ (-1) s
  refine ⟨fun s => ![1,χ 1 s,μ s],frame Y,frame Z,?_⟩
  apply CriticalThreeQuotient.tangent_of_commutators (χ 1) μ injective (frame Y) (frame Z) _ _
    (annihilate P Y avoidY) (annihilate Q Z avoidZ) embed
  apply commutators χ law fourier 1 2 3 (-1) injective Subtype.val Subtype.val
  intro F lu ru lm rm
  exact hKernel F (fun k u hu => lu k ⟨u,hu⟩) (fun k v hv => ru k ⟨v,hv⟩)
    (fun k u hu => lm k ⟨u,hu⟩) (fun k v hv => rm k ⟨v,hv⟩)

end U1FiniteCyclic

namespace U1SeedWitness

open scoped BigOperators

def Spans (b n r : Nat) : Prop :=
  ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
    ∀ T : Fin 3 → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin 3 → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
      T i j k=∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

lemma spans_14_18_23 : Spans 14 18 23 := by
  exact U1FiniteCyclic.tangent Seed14_18_23.P Seed14_18_23.Q (by decide +kernel) (by decide +kernel) Seed14_18_23.kernel

lemma spans_24_37_43 : Spans 24 37 43 := by
  exact U1FiniteCyclic.tangent Seed24_37_43.P Seed24_37_43.Q (by decide +kernel) (by decide +kernel) Seed24_37_43.kernel

lemma spans_16_20_26 : Spans 16 20 26 := by
  exact U1FiniteCyclic.tangent Seed16_20_26.P Seed16_20_26.Q (by decide +kernel) (by decide +kernel) Seed16_20_26.kernel

lemma spans_23_33_40 : Spans 23 33 40 := by
  exact U1FiniteCyclic.tangent Seed23_33_40.P Seed23_33_40.Q (by decide +kernel) (by decide +kernel) Seed23_33_40.kernel

end U1SeedWitness

open Arxiv.«0805.3777»

lemma U1SeedWitness.rank_14_18_23 : IsGenericRank [3,14,18] 23 := by
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide +kernel) U1SeedWitness.spans_14_18_23

lemma U1SeedWitness.rank_24_37_43 : IsGenericRank [3,24,37] 43 := by
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide +kernel) U1SeedWitness.spans_24_37_43

lemma U1SeedWitness.rank_16_20_26 : IsGenericRank [3,16,20] 26 := by
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide +kernel) U1SeedWitness.spans_16_20_26

lemma U1SeedWitness.rank_23_33_40 : IsGenericRank [3,23,33] 40 := by
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide +kernel) U1SeedWitness.spans_23_33_40

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1.H1 := by
  exact ⟨U1SeedWitness.rank_14_18_23,U1SeedWitness.rank_24_37_43,
    U1SeedWitness.rank_16_20_26,U1SeedWitness.rank_23_33_40⟩
