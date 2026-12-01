import OMAStatements.S_oeis_a381810
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # The matrix whose square is its southeast submatrix (A078121) -/
namespace K
open Finset

/- Evaluate the published triangular recursion using only earlier rows. -/
export OMA.S_oeis_a381810 (matrix)

lemma z1 (i : ℕ) : matrix i 0=1 := by cases i <;> simp [matrix]

lemma z2 (i j : ℕ) : matrix (i+1) (j+1)=
    ∑ r∈range (i+1),matrix i r*matrix r j := by
  rw [matrix];exact Fin.sum_univ_eq_sum_range (fun r => matrix i r*matrix r j) _

lemma matrix_above (i j : ℕ) (h : i<j) : matrix i j=0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero => simp [matrix,show j≠0 by omega]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [z2]
        apply sum_eq_zero
        intro r hr
        have er := mem_range.mp hr
        simp [ih r (by omega) j (by omega)]

lemma z7 (i : ℕ) : matrix i i=1 := by
  induction i with
  | zero => simp [matrix]
  | succ i ih =>
    rw [z2,sum_range_succ]
    rw [sum_eq_zero (fun r hr => by rw [matrix_above r i (mem_range.mp hr),mul_zero]),zero_add,ih,one_mul]

lemma z28 (i : ℕ) : matrix (i+1) i=2^i := by
  induction i with
  | zero => simp [z1]
  | succ i ih =>
    rw [z2,sum_range_succ,sum_range_succ]
    rw [sum_eq_zero (fun r hr => by rw [matrix_above r i (mem_range.mp hr),mul_zero]),zero_add]
    rw [z7,z7,ih,pow_succ];ring

export OMA.S_oeis_a381810 (applyRow)

def up (v : ℕ → ℚ) (j : ℕ) := ∑ r∈range j,(matrix j r:ℚ)*v r

lemma z45 (j : ℕ) (v : ℕ → ℚ) : applyRow j v=v j+up v j := by
  simp [applyRow,up,sum_range_succ,z7,add_comm]

export OMA.S_oeis_a381810 (powers)

export OMA.S_oeis_a381810 (signed)

export OMA.S_oeis_a381810 (sweep)

export OMA.S_oeis_a381810 (digits)

export OMA.S_oeis_a381810 (array)

end K

/-! # Polynomial rows of all powers and binary sweeps -/
namespace K
open Finset Polynomial
open scoped Polynomial
noncomputable section

def z54 : Module.End ℚ (ℕ → ℚ) where
  toFun := up
  map_add' f g := by ext j;simp [up,mul_add,sum_add_distrib]
  map_smul' c f := by ext j;simp [up,Finset.mul_sum,mul_left_comm]

def z38 (a j : ℕ) : ℚ := ((z54^a) (fun _ => 1)) j

lemma z23 (a j : ℕ) : z38 (a+1) j=∑ r∈range j,(matrix j r:ℚ)*z38 a r := by
  rw [z38,pow_succ',Module.End.mul_apply]
  rfl

lemma marks_above (a j : ℕ) (h : j<a) : z38 a j=0 := by
  induction a generalizing j with
  | zero => omega
  | succ a ih =>
    rw [z23];apply sum_eq_zero;intro i hi
    rw [ih i (by have := mem_range.mp hi;omega),mul_zero]

lemma marks_diag (j : ℕ) : 0<z38 j j := by
  induction j with
  | zero => norm_num [z38]
  | succ j ih =>
    rw [z23,sum_range_succ,sum_eq_zero (fun i hi => by rw [marks_above j i (mem_range.mp hi),mul_zero]),zero_add,z28]
    positivity

lemma z33 (t j : ℕ) : powers t j=∑ i∈range (t+1),(t.choose i:ℚ)*z38 i j := by
  have act (s : ℕ) : powers s=((z54+1)^s) (fun _ => 1) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      ext i
      rw [powers,z45,pow_succ',Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,←ih]
      exact add_comm _ _
  have h := congrFun (LinearMap.congr_fun ((Commute.one_right z54).add_pow t) (fun _ => (1:ℚ))) j
  rw [act]
  have h' : ((z54+1)^t) (fun _ => (1:ℚ)) j=∑ i∈range (t+1),t.choose i • z38 i j := by
    simpa [z38,-nsmul_eq_mul,Pi.smul_apply] using h
  simpa only [nsmul_eq_mul] using h'

def z39 (j : ℕ) : ℚ[X] := ∑ i∈range (j+1),
    C (z38 i j/(i.factorial:ℚ))*descPochhammer ℚ i

lemma z56 (j t : ℕ) : (z39 j).eval (t:ℚ)=powers t j := by
  have each (i : ℕ) :
      (C (z38 i j/(i.factorial:ℚ))*descPochhammer ℚ i).eval (t:ℚ)=(t.choose i:ℚ)*z38 i j := by
    rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]
    push_cast;field_simp
  rw [z39,eval_finsetSum,z33];simp_rw [each]
  rcases le_total j t with h|h
  · apply sum_subset_zero_on_sdiff (range_mono (by omega : j+1≤t+1)) _ (fun _ _ => rfl)
    intro i hi
    have notj := (mem_sdiff.mp hi).2
    simp only [mem_range] at notj
    rw [marks_above i j (by omega),mul_zero]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega : t+1≤j+1)) _ (fun _ _ => rfl)
    intro i hi
    have nott := (mem_sdiff.mp hi).2
    simp only [mem_range] at nott
    simp [Nat.choose_eq_zero_of_lt (by omega : t<i)]

lemma z49 (j : ℕ) : (z39 j).natDegree=j := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have e := mem_range.mp hi
    exact (natDegree_C_mul_le ..).trans (by rw [descPochhammer_natDegree];omega)
  · apply le_natDegree_of_ne_zero
    rw [z39,sum_range_succ,coeff_add,finsetSum_coeff]
    rw [sum_eq_zero (fun i hi => by rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (by rw [descPochhammer_natDegree];exact mem_range.mp hi),mul_zero]),zero_add,coeff_C_mul]
    have h := (monic_descPochhammer ℚ j).coeff_natDegree
    rw [descPochhammer_natDegree] at h
    rw [h,mul_one];exact div_ne_zero (marks_diag j).ne' (by positivity)

end
end K

/-! # Exact degree after each signed binary update -/
namespace K
open Finset Polynomial
open scoped Polynomial
noncomputable section

def z4 (b : Bool) (v : ℕ → ℚ[X]) (j : ℕ) : ℚ[X] :=
  ∑ r∈range (j+1),C (signed b j r*(matrix j r:ℚ))*v (r+1)

lemma z41 (b : Bool) (j : ℕ) : signed b j j=1 := by
  cases b <;> simp [signed,←two_mul,pow_mul]

lemma sweep_degree (b : Bool) (v : ℕ → ℚ[X]) (a : ℕ) (h : ∀ j,(v j).natDegree=j+a) (j : ℕ) :
    (z4 b v j).natDegree=j+(a+1) := by
  rw [z4,sum_range_succ,z41,z7];simp only [Nat.cast_one,mul_one,map_one,one_mul]
  have small : (∑ r∈range j,C (signed b j r*(matrix j r:ℚ))*v (r+1)).natDegree≤j+a := by
    apply natDegree_sum_le_of_forall_le
    intro r hr
    exact (natDegree_C_mul_le ..).trans (by rw [h];have := mem_range.mp hr;omega)
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [h];omega),h];omega

def z13 (n e : ℕ) : ℕ → ℕ → ℚ[X]
  | 0,j => (z39 j).comp (C 2*X+C (e:ℚ))
  | b+1,j => z4 (n.testBit (n.log2-b)) (z13 n e b) j

lemma z34 (n e b j : ℕ) : (z13 n e b j).natDegree=j+b := by
  induction b generalizing j with
  | zero =>
    simp only [z13,natDegree_comp,z49,Nat.add_zero]
    rw [natDegree_add_C,natDegree_C_mul (by norm_num),natDegree_X,mul_one]
  | succ b ih => exact sweep_degree _ _ b ih j

lemma z43 (n e b j k : ℕ) : (z13 n e b j).eval (k:ℚ)=
    digits n (powers (2*k+e)) b j := by
  induction b generalizing j with
  | zero => simp [z13,digits,eval_comp,←z56]
  | succ b ih =>
    simp only [z13,z4,eval_finsetSum,eval_mul,eval_C,ih,digits,sweep]

lemma valuation_le (n : ℕ) (hn : n≠0) : n.factorization 2≤n.log2 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2))

lemma polynomial_rows (n : ℕ) (hn : n≠0) : ∃ p : ℚ[X],p.natDegree=n.log2+1 ∧
    ∀ k : ℕ,p.eval (k:ℚ)=array n k := by
  refine ⟨z13 n 1 (n.log2-n.factorization 2) (n.factorization 2+1),?_,fun k => z43 ..⟩
  rw [z34];have := valuation_le n hn;omega

end
end K

/-! # The matrix square and the alternating inverse shift -/
namespace K
open Finset

def act (bit : Bool) (j : ℕ) (v : ℕ → ℚ) :=
  ∑ r∈range (j+1),signed bit j r*(matrix j r:ℚ)*v r

lemma z58 (j : ℕ) (v : ℕ → ℚ) : act true j v=applyRow j v := by simp [act,signed,applyRow]

lemma z14 {α : Type*} (b : Bool) (j : ℕ) (S : Finset α) (v : α → ℕ → ℚ) :
    act b j (fun r => ∑ x∈S,v x r)=∑ x∈S,act b j (v x) := by
  simp only [act,mul_sum,sum_comm (s:=range (j+1)) (t:=S)]

lemma act_congr (b : Bool) (j : ℕ) {f g : ℕ → ℚ} (h : ∀ r≤j,f r=g r) :
    act b j f=act b j g := by
  apply sum_congr rfl;intro r hr;rw [h r (by have := mem_range.mp hr;omega)]

lemma signs (b : Bool) (i k j : ℕ) : signed b i k * signed b k j=signed b (i+1) (j+1) := by
  cases b <;> simp only [signed,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [←pow_add,show i+k+(k+j)=(i+j)+2*k by omega,pow_add,pow_mul,
    show i+1+(j+1)=(i+j)+2 by omega,pow_add]
  norm_num [pow_add]

lemma z52 (b : Bool) (j : ℕ) (v : ℕ → ℚ) : act b (j+1) v=
    signed b (j+1) 0*v 0 + act b j (fun i => act b i (fun r => v (r+1))) := by
  unfold act
  rw [sum_range_succ']
  simp only [z1,Nat.cast_one,mul_one]
  rw [add_comm]
  congr 1
  have cut (k : ℕ) (hk : k∈range (j+1)) :
      (∑ r∈range (k+1),signed b k r*(matrix k r:ℚ)*v (r+1))=
      ∑ r∈range (j+1),signed b k r*(matrix k r:ℚ)*v (r+1) := by
    apply sum_subset_zero_on_sdiff (range_mono (by have := mem_range.mp hk;omega : k+1≤j+1)) _ (fun _ _ => rfl)
    intro r hr
    have h := (mem_sdiff.mp hr).2
    simp only [mem_range] at h
    simp [matrix_above k r (by omega)]
  rw [sum_congr rfl (fun k hk => congrArg (fun z : ℚ => signed b j k*(matrix j k:ℚ)*z) (cut k hk))]
  simp_rw [z2,Nat.cast_sum]
  simp only [mul_sum,sum_mul,Nat.cast_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro r _
  have sh := signs b j a r
  rw [←sh]
  ring

end K

/-! # Forward and backward shifts of restricted binary partition counts -/
namespace K
open Finset

/- Partitions of 2^j t into powers of two at most 2^j. Removing the
largest parts leaves an amount 2^j·2s at the preceding cutoff. -/
def z36 : ℕ → ℕ → ℚ
  | 0,_ => 1
  | j+1,t => ∑ s∈range (t+1),z36 j (2*s)

lemma z16 (j : ℕ) : z36 j 0=1 := by induction j <;> simp [z36, *]

def z5 (j : ℕ) : ℚ := if j=0 then 1 else 0

lemma z57 (b : Bool) (j : ℕ) : act b j z5=signed b j 0 := by
  unfold act z5
  simp [mul_ite,z1]

lemma z9 (b : Bool) (j t : ℕ) : act b (j+1) (fun i => z36 i t)=
    signed b (j+1) 0+∑ s∈range (t+1),
      act b j (fun i => act b i (fun r => z36 r (2*s))) := by
  rw [z52]
  simp only [z36,mul_one]
  simp_rw [z14]

lemma z11 (j t : ℕ) : act true j (fun r => z36 r t)=z36 j (t+1) := by
  induction j using Nat.strong_induction_on generalizing t with
  | h j ih =>
    cases j with
    | zero => simp [act,signed,z1,z36]
    | succ j =>
      rw [z9,z36,sum_range_succ' (n:=t+1)]
      simp only [signed,↓reduceIte,mul_zero,z16,add_comm 1]
      rw [add_comm 1]
      congr 1
      apply sum_congr rfl
      intro s _
      rw [act_congr true j (g:=fun i => z36 i (2*s+1)) (fun i hi => ih i (by omega) _),ih j (by omega)]
      congr 1 <;> omega

lemma negative_shifts (j : ℕ) :
    act false j (fun r => z36 r 0)=z5 j ∧
    ∀ t,act false j (fun r => z36 r (t+1))=z36 j t := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [act,signed,z1,z36,z5]
    | succ j =>
      have h0 : act false j (fun i => act false i (fun r => z36 r 0))=signed false j 0 := by
        rw [act_congr false j (g:=z5) (fun i hi => (ih i (by omega)).1),z57]
      have stop : signed false (j+1) 0+signed false j 0=0 := by simp [signed,pow_succ]
      constructor
      · rw [z9]
        simpa [h0,z5] using stop
      · intro t
        rw [z9,sum_range_succ' (n:=t+1)]
        simp only [mul_zero,h0]
        rw [←add_assoc] <;> try skip
        have eq (s : ℕ) : act false j (fun i => act false i (fun r => z36 r (2*(s+1))))=
            z36 j (2*s) := by
          rw [show 2*(s+1)=2*s+1+1 by omega,act_congr false j (g:=fun i => z36 i (2*s+1))
            (fun i hi => (ih i (by omega)).2 _),(ih j (by omega)).2]
        simp_rw [eq]
        rw [z36]
        linarith

end K

/-! # Adding higher binary denominations commutes with the matrix updates -/
namespace K
open Finset

def z15 : ℕ → ℕ → ℕ → ℚ
  | 0,j,q => z36 j q
  | i+1,j,q => ∑ d∈range (q/2^(i+1)+1),z15 i j (q-2^(i+1)*d)

lemma forward_layer (i j q : ℕ) : act true j (fun r => z15 i (r+1) q)=
    z15 (i+1) j (2*q+1) := by
  induction i generalizing q with
  | zero =>
    simp only [z15,z36,z14,z11]
    rw [show (2*q+1)/2^(0+1)=q by omega]
    rw [←sum_range_reflect]
    apply sum_congr rfl;intro x hx
    congr 1;have := mem_range.mp hx;omega
  | succ i ih =>
    change act true j (fun r => ∑ d∈range (q/2^(i+1)+1),z15 i (r+1) (q-2^(i+1)*d))=_
    rw [z14,z15]
    simp_rw [ih]
    let w := 2^(i+1)
    have hw : 0<w := by positivity
    rw [show 2^(i+1+1)=2*w by dsimp [w];ring,←Nat.div_div_eq_div_mul,
      show (2*q+1)/2=q by omega]
    apply sum_congr rfl;intro d hd
    have bound := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ (mem_range.mp hd))
    rw [Nat.mul_comm d w] at bound
    congr 1
    change 2*(q-w*d)+1=2*q+1-2*w*d
    rw [Nat.mul_sub,Nat.mul_assoc];omega

def z32 (i j q : ℕ) : ℚ := if q=0 then 0 else z15 i j (2*q-1)

lemma z42 (i j q : ℕ) : z32 (i+2) j q=
    ∑ d∈range (q/2^(i+1)+1),z32 (i+1) j (q-2^(i+1)*d) := by
  cases q with
  | zero => simp [z32]
  | succ q =>
    let w := 2^(i+1)
    have hw : 0<w := by positivity
    rw [z32,if_neg (by omega),z15,show 2^(i+2)=2*w by dsimp [w];ring,
      ←Nat.div_div_eq_div_mul,show (2*(q+1)-1)/2=q by omega]
    apply sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ (Nat.div_le_div_right (by omega : q≤q+1)))) _ _
    · intro d hd
      have h := mem_sdiff.mp hd
      simp only [mem_range,not_lt] at h
      have a : q/w<d := by omega
      have b : q < d*w := (Nat.div_lt_iff_lt_mul hw).mp a
      simp [z32,show q+1-2^(i+1)*d=0 by change q+1-w*d=0;rw [Nat.mul_comm w];omega]
    · intro d hd
      have b := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ (mem_range.mp hd))
      have b' : w*d≤q := by simpa [Nat.mul_comm] using b
      rw [z32,if_neg (show q+1-2^(i+1)*d≠0 by change q+1-w*d≠0;omega)]
      congr 1
      change 2*(q+1)-1-2*w*d=2*(q+1-w*d)-1
      rw [Nat.mul_sub,Nat.mul_assoc];omega

lemma backward_layer (i j q : ℕ) (hj : 0<j) : act false j (fun r => z15 i (r+1) q)=
    z32 (i+1) j q := by
  induction i generalizing q with
  | zero =>
    cases q with
    | zero =>
      simpa [z32,z15,z16,z5,hj.ne'] using (negative_shifts j).1
    | succ q =>
      change act false j (fun r => ∑ s∈range (q+1+1),z36 r (2*s))=_
      rw [z14,sum_range_succ' (n:=q+1)]
      simp only [mul_zero]
      have h0 := (negative_shifts j).1
      rw [h0,z5,if_neg hj.ne',add_zero]
      have sh (s : ℕ) : act false j (fun r => z36 r (2*(s+1)))=z36 j (2*s+1) := by
        rw [show 2*(s+1)=2*s+1+1 by omega];exact (negative_shifts j).2 _
      simp_rw [sh]
      rw [z32,if_neg (by omega),z15,show (2*(q+1)-1)/2^(0+1)=q by omega,←sum_range_reflect]
      apply sum_congr rfl;intro x hx
      simp only [z15]
      congr 1;have := mem_range.mp hx;omega
  | succ i ih =>
    change act false j (fun r => ∑ d∈range (q/2^(i+1)+1),z15 i (r+1) (q-2^(i+1)*d))=_
    rw [z14,z42]
    simp_rw [ih]

end K

/-! # Following the signed binary digits through the partition layers -/
namespace K
open Finset

def z53 (n t : ℕ) : ℕ → ℕ
  | 0 => t
  | b+1 => if n.testBit (n.log2-b) then 2*z53 n t b+1 else 2*z53 n t b-1

lemma walk_pos (n t b : ℕ) (hn : 0<n) : 0<z53 n t (b+1) := by
  induction b with
  | zero => simp [z53,Nat.testBit_log2 hn.ne']
  | succ b ih => rw [z53];split <;> omega

lemma powers_part (t j : ℕ) : powers t j=z36 j t := by
  induction t generalizing j with
  | zero => simp [powers,z16]
  | succ t ih =>
    rw [powers,←z58,act_congr true j (g:=fun r => z36 r t) (fun r _ => ih r),z11]

lemma digit_layers (n t b j : ℕ) (hn : 0<n) (hj : 0<j) :
    digits n (powers t) b j=z15 b j (z53 n t b) := by
  induction b generalizing j with
  | zero => exact powers_part t j
  | succ b ih =>
    change act _ j (fun r => digits n (powers t) b (r+1))=_
    rw [act_congr _ j (g:=fun r => z15 b (r+1) (z53 n t b)) (fun r _ => ih _ (by omega))]
    by_cases hb : n.testBit (n.log2-b)=true
    · simp only [hb,z53,if_true];exact forward_layer _ _ _
    · have hfalse : n.testBit (n.log2-b)=false := Bool.eq_false_iff.mpr hb
      have hw : z53 n t b≠0 := by
        cases b with
        | zero => simp [Nat.testBit_log2 hn.ne'] at hb
        | succ b => exact (walk_pos n t b hn).ne'
      simp only [hfalse,z53,Bool.false_eq_true,if_false,backward_layer _ _ _ hj,z32,if_neg hw]

lemma walk_prefix (n t b : ℕ) (hn : 0<n) (hb : b≤n.log2+1) :
    z53 n t b+2^b=2^b*t+2*(n/2^(n.log2+1-b))+1 := by
  induction b with
  | zero =>
    have h : n<2^(n.log2+1) := Nat.lt_log2_self
    simp [z53,Nat.div_eq_of_lt h]
  | succ b ih =>
    have hi := ih (by omega)
    let m := n/2^(n.log2-b)
    have he : n/2^(n.log2+1-b)=m/2 := by
      dsimp [m];rw [Nat.div_div_eq_div_mul,←pow_succ];congr 2;omega
    rw [he] at hi
    have e : n.log2+1-(b+1)=n.log2-b := by omega
    rw [e,z53,pow_succ,Nat.mul_right_comm (2^b) 2 t]
    change _=2^b*t*2+2*m+1
    by_cases ht : n.testBit (n.log2-b)=true
    · rw [if_pos ht]
      have hh : m%2=1 := by simpa [m,Nat.testBit_eq_decide_div_mod_eq] using ht
      omega
    · rw [if_neg ht]
      have hh : m%2≠1 := by simpa [m,Nat.testBit_eq_decide_div_mod_eq] using ht
      have hw : 0<z53 n t b := by
        cases b with
        | zero => simp [Nat.testBit_log2 hn.ne'] at ht
        | succ b => exact walk_pos n t b hn
      omega

end K

/-! # Identifying every matrix entry as a restricted binary partition number -/
namespace K
open Finset

/- Partitions of x into powers of two at most 2^j, split by the
multiplicity of the largest permitted z36. -/
export OMA.S_oeis_a381810 (ways)

lemma part_ways (j t : ℕ) : z36 j t=ways j (2^j*t) := by
  induction j generalizing t with
  | zero => simp [z36,ways]
  | succ j ih =>
    rw [z36,ways,Nat.mul_div_cancel_left _ (by positivity),←sum_range_reflect]
    apply sum_congr rfl;intro d hd
    rw [ih,←Nat.mul_sub]
    congr 1
    have h := mem_range.mp hd
    rw [show t+1-1-d=t-d by omega,pow_succ,Nat.mul_assoc]

lemma z24 (i j q : ℕ) : z15 i j q=ways (i+j) (2^j*q) := by
  induction i generalizing q with
  | zero => simpa [z15] using part_ways j q
  | succ i ih =>
    rw [z15,show i+1+j=i+j+1 by omega,ways]
    have ep : 2^(i+j+1)=2^j*2^(i+1) := by rw [←pow_add];congr 1;omega
    rw [ep,Nat.mul_div_mul_left _ _ (by positivity)]
    apply sum_congr rfl;intro d _
    rw [ih,Nat.mul_sub,Nat.mul_assoc]

/- A000123(u), the number of partitions of 2u into powers of two. -/
export OMA.S_oeis_a381810 (binary)

/- The version begun at the even columns of A125790. -/
export OMA.S_oeis_a381810 (evenArray)

lemma scaled_walk (n t : ℕ) (hn : 0<n) :
    2^(n.factorization 2+1)*z53 n t (n.log2-n.factorization 2)+2^(n.log2+1)=
    2^(n.log2+1)*t+2*n := by
  let a := n.factorization 2
  let b := n.log2-a
  let u := n/2^a
  have ha : a≤n.log2 := valuation_le n hn.ne'
  have hu : 2^a*u=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have odd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have pre := walk_prefix n t b hn (by dsimp [b];omega)
  have ex : n.log2+1-b=a+1 := by dsimp [b];omega
  rw [ex,pow_succ,←Nat.div_div_eq_div_mul] at pre
  change z53 n t b+2^b=2^b*t+2*(u/2)+1 at pre
  have uodd : 2*(u/2)+1=u := by omega
  rw [Nat.add_assoc,uodd] at pre
  have exp : a+1+b=n.log2+1 := by dsimp [b];omega
  have h := congrArg (2^(a+1)*·) pre
  simp only [Nat.mul_add,←Nat.mul_assoc,←pow_add,exp] at h
  change 2^(a+1)*z53 n t b+2^(n.log2+1)=2^(n.log2+1)*t+2*n
  have eqn : 2^(a+1)*u=2*n := by rw [pow_succ,←hu];ring
  simpa only [hu,eqn] using h

lemma array_ways (n k : ℕ) (hn : 0<n) :
    array n k=ways (n.log2+1) (2*(2^(n.log2+1)*k+n)) := by
  rw [array,digit_layers _ _ _ _ hn (by omega),z24]
  have ha := valuation_le n hn.ne'
  congr 1
  · omega
  · have h := scaled_walk n (2*k+1) hn
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2 k] at h
    omega

lemma even_ways (n k : ℕ) (hn : 0<n) :
    evenArray n k=ways (n.log2+1) (2*(2^(n.log2+1)*k+(n-2^n.log2))) := by
  rw [evenArray,digit_layers _ _ _ _ hn (by omega),z24]
  have ha := valuation_le n hn.ne'
  congr 1
  · omega
  · have h := scaled_walk n (2*k) hn
    rw [Nat.mul_left_comm _ 2 k] at h
    have lo := Nat.log2_self_le hn.ne'
    omega

end K

/-! # Removing a binary denomination by a single finite difference -/
namespace K
open Finset

lemma z47 (j x : ℕ) (h : x<2^(j+1)) : ways (j+1) x=ways j x := by
  simp [ways,Nat.div_eq_of_lt h]

lemma z40 (j h x : ℕ) (hx : x<2^(j+1)) : ways (j+h) x=ways j x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ,z47,ih]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma z10 (j x : ℕ) (hx : 2*x<2^(j+1)) : ways j (2*x)=binary x := by
  unfold binary
  have bound : 2*x<2^(x.log2+1+1) := by
    have := @Nat.lt_log2_self x
    rw [pow_succ];omega
  by_cases h : j≤x.log2+1
  · rw [←z40 j (x.log2+1-j) (2*x) hx,Nat.add_sub_of_le h]
  · rw [←z40 (x.log2+1) (j-(x.log2+1)) (2*x) bound,Nat.add_sub_of_le (by omega)]

lemma z55 (j x : ℕ) : ways (j+1) (x+2^(j+1))=
    ways j (x+2^(j+1))+ways (j+1) x := by
  let w := 2^(j+1)
  have hw : 0<w := by positivity
  change ways (j+1) (x+w)=_
  rw [ways,ways,Nat.add_div_right _ hw,sum_range_succ']
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl;intro d _
  congr 1
  change x+w-w*(d+1)=x-w*d
  rw [Nat.mul_succ];omega

def z59 (D v h k : ℕ) := ways (D+h) (2*(2^D*k+v))

def pad (f : ℕ → ℚ) (k j : ℕ) := if j≤k then f (k-j) else 0

lemma pad_difference (D v h k j : ℕ) (hv : v<2^D) :
    pad (z59 D v h) k j=pad (z59 D v (h+1)) k j-pad (z59 D v (h+1)) k (j+2^h) := by
  by_cases hj : j≤k
  · rw [pad,if_pos hj,pad,if_pos hj,pad]
    let q := k-j
    let w := 2^h
    have power : 2^(D+h+1)=2*(2^D*w) := by rw [pow_succ,pow_add];ring
    by_cases hp : j+2^h≤k
    · rw [if_pos hp]
      have hq : q=k-(j+w)+w := by dsimp [q,w];omega
      have index : 2*(2^D*q+v)=2*(2^D*(k-(j+w))+v)+2^(D+h+1) := by
        rw [hq,Nat.mul_add,power];ring
      change ways (D+h) (2*(2^D*q+v))=ways (D+h+1) (2*(2^D*q+v))-ways (D+h+1) _
      rw [index,z55];ring
    · rw [if_neg hp,sub_zero]
      have hq : q+1≤w := by dsimp [q,w];omega
      have small : 2*(2^D*q+v)<2^(D+h+1) := by
        rw [power]
        have bound := Nat.mul_le_mul_left (2^D) hq
        rw [Nat.mul_succ] at bound
        omega
      exact (z47 _ _ small).symm
  · simp [pad,hj,show ¬j+2^h≤k from fun hh => hj ((Nat.le_add_right j _).trans hh)]

end K

/-! # Thue–Morse inversion of the two binary partition columns -/
namespace K
open Finset

/- Each block is the previous block followed by its sign reversal. -/
export OMA.S_oeis_a381810 (signBlock)

export OMA.S_oeis_a381810 (thue)

lemma sign_stable (h d j : ℕ) (hj : j<2^h) : signBlock (h+d) j=signBlock h j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd : j<2^(h+d) := hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simpa [Nat.add_succ,signBlock,hd] using ih

lemma sign_thue (h j : ℕ) (hj : j<2^h) : signBlock h j=thue j := by
  unfold thue
  have hx := @Nat.lt_log2_self j
  by_cases he : h≤j.log2+1
  · simpa only [Nat.add_sub_of_le he] using (sign_stable h (j.log2+1-h) j hj).symm
  · have he' : j.log2+1≤h := by omega
    simpa only [Nat.add_sub_of_le he'] using sign_stable (j.log2+1) (h-(j.log2+1)) j hx

lemma inversion (D v h k : ℕ) (hv : v<2^D) :
    (∑ j∈range (2^h),signBlock h j*pad (z59 D v h) k j)=z59 D v 0 k := by
  induction h with
  | zero => simp [signBlock,pad]
  | succ h ih =>
    rw [←ih,pow_succ,Nat.mul_two,sum_range_add]
    simp only [signBlock]
    have small (j : ℕ) (hj : j∈range (2^h)) : j<2^h := mem_range.mp hj
    have first := sum_congr (s₁:=range (2^h)) rfl (fun j hj =>
      congrArg (·*pad (z59 D v (h+1)) k j) (if_pos (small j hj) :
      (if j<2^h then signBlock h j else -signBlock h (j-2^h))=signBlock h j))
    rw [first,←sum_add_distrib]
    apply sum_congr rfl;intro j hj
    rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
      pad_difference D v h k j hv,Nat.add_comm (2^h) j]
    ring

lemma convolution (D v k : ℕ) (hv : v<2^D) :
    ways D (2*(2^D*k+v))=∑ j∈range (k+1),thue j*binary (2^D*(k-j)+v) := by
  let h := k.log2+1
  have hk : k<2^h := Nat.lt_log2_self
  change z59 D v 0 k=_
  rw [←inversion D v h k hv]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega : k+1≤2^h)) _ _
  · intro j hj
    have hp := (mem_sdiff.mp hj).2
    simp only [mem_range] at hp
    simp [pad,show ¬j≤k by omega]
  · intro j hj
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [sign_thue _ _ (by omega),pad,if_pos hle,z59,z10]
    have qm : k-j+1≤2^h := by omega
    have bound := Nat.mul_le_mul_left (2^D) qm
    rw [Nat.mul_succ] at bound
    rw [pow_succ,pow_add]
    omega

end K

/-! # Shift operators for restricted binary denominations -/
namespace K
open Finset

def sh (d : ℕ) (f : ℕ → ℚ) (x : ℕ) := pad f x d

lemma sh_add (a b : ℕ) (f : ℕ → ℚ) (x : ℕ) : sh a (sh b f) x=sh (a+b) f x := by
  simp only [sh,pad,Nat.sub_sub]
  split_ifs <;> first | rfl | omega

lemma sh_sum {ι : Type*} (a : ℕ) (S : Finset ι) (f : ι → ℕ → ℚ) (x : ℕ) :
    sh a (fun t => ∑ i∈S,f i t) x=∑ i∈S,sh a (f i) x := by
  by_cases h : a≤x <;> simp [sh,pad,h]

def z60 (w : ℕ) (f : ℕ → ℚ) (x : ℕ) := ∑ d∈range (x/w+1),sh (w*d) f x

lemma coin_bound (w : ℕ) (hw : 0<w) (f : ℕ → ℚ) (x m : ℕ) (hm : x/w≤m) :
    z60 w f x=∑ d∈range (m+1),sh (w*d) f x := by
  apply sum_subset_zero_on_sdiff (range_mono (by omega : x/w+1≤m+1)) _ (fun _ _ => rfl)
  intro d hd
  have h := (mem_sdiff.mp hd).2
  simp only [mem_range] at h
  have hd' : x<d*w := (Nat.div_lt_iff_lt_mul hw).mp (by omega)
  simp [sh,pad,if_neg (show ¬w*d≤x by rw [Nat.mul_comm];omega)]

lemma ways_coin (j x : ℕ) : ways (j+1) x=z60 (2^(j+1)) (ways j) x := by
  apply sum_congr rfl;intro d hd
  have bound := (Nat.le_div_iff_mul_le (by positivity : 0<2^(j+1))).mp (Nat.le_of_lt_succ (mem_range.mp hd))
  simp [sh,pad,Nat.mul_comm d _ ▸ bound]

def z31 (f : ℕ → ℚ) (x : ℕ) := ∑ s∈range (x+1),f s

lemma z48 (d : ℕ) (f : ℕ → ℚ) (x : ℕ) : z31 (sh d f) x=sh d (z31 f) x := by
  by_cases h : d≤x
  · rw [sh,pad,if_pos h]
    change (∑ s∈range (x+1),sh d f s)=_
    rw [show x+1=d+(x-d+1) by omega,sum_range_add,
      sum_eq_zero (fun s hs => by simp [sh,pad,Nat.not_le.mpr (mem_range.mp hs)]),zero_add]
    simp [z31,sh,pad]
  · simp only [z31,sh,pad,if_neg h]
    apply sum_eq_zero;intro s hs
    simp [if_neg (show ¬d≤s by have := mem_range.mp hs;omega)]

lemma pref_coin (w : ℕ) (hw : 0<w) (f : ℕ → ℚ) (x : ℕ) :
    z31 (z60 w f) x=z60 w (z31 f) x := by
  unfold z31
  rw [sum_congr rfl (fun s hs => coin_bound w hw f s (x/w)
    (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hs)))),sum_comm]
  exact sum_congr rfl (fun d _ => z48 (w*d) f x)

lemma ways_pair (j x b : ℕ) (hb : b<2) : ways (j+1) (2*x+b)=z31 (ways j) x := by
  induction j generalizing x with
  | zero =>
    simp [ways,z31,show (2*x+b)/2=x by omega]
  | succ j ih =>
    let w := 2^(j+1)
    have hw : 0<w := by positivity
    have hpow : 2^(j+1+1)=2*w := by rw [pow_succ,Nat.mul_comm]
    rw [ways,hpow,←Nat.div_div_eq_div_mul,show (2*x+b)/2=x by omega]
    have hfun : ways (j+1)=z60 w (ways j) := funext (ways_coin j)
    rw [hfun,pref_coin _ hw,z60]
    apply sum_congr rfl;intro d hd
    have bound := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ (mem_range.mp hd))
    have bd : w*d≤x := by rwa [Nat.mul_comm]
    rw [sh,pad,if_pos bd,show 2*x+b-2*w*d=2*(x-w*d)+b by rw [Nat.mul_sub,Nat.mul_assoc];omega]
    rw [←hfun];exact ih _

end K

/-! # Binary partition numbers modulo four -/
namespace K
open Finset

lemma z21 (n : ℕ) : binary (n+1)=binary n+binary ((n+1)/2) := by
  let j := (n+1).log2+1
  have bound : n+1<2^j := Nat.lt_log2_self
  have big (x : ℕ) (hx : x≤n+1) : 2*x<2^(j+1+1) := by
    rw [pow_succ,pow_succ];omega
  rw [←z10 (j+1) (n+1) (big _ (by omega)),←z10 (j+1) n (big _ (by omega))]
  have pair (x : ℕ) : ways (j+1) (2*x)=z31 (ways j) x := by simpa using ways_pair j x 0 (by decide)
  rw [pair,pair,z31,sum_range_succ];congr 1
  have ev (r : ℕ) (hr : r<2) : ways j (2*((n+1)/2)+r)=z31 (ways (j-1)) ((n+1)/2) := by
    exact ways_pair _ _ _ hr
  have hb : 2*((n+1)/2)<2^(j+1) := by rw [pow_succ];omega
  rw [←z10 j _ hb]
  calc
    ways j (n+1)=ways j (2*((n+1)/2)+(n+1)%2) := by congr 1;omega
    _ = z31 (ways (j-1)) _ := ev _ (by omega)
    _ = ways j (2*((n+1)/2)) := by simpa using (ev 0 (by decide)).symm

/- An exact rational equality with integral quotient. -/
export OMA.S_oeis_a381810 (congr4)

lemma z51 {x y : ℚ} {r s : ℤ} (hx : congr4 x r) (hy : congr4 y s) :
    congr4 (x+y) (r+s) := by
  obtain ⟨a,ha⟩ := hx;obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩;push_cast;linarith

lemma congr4_change {x : ℚ} {r s : ℤ} (hx : congr4 x r) (hrs : r%4=s%4) : congr4 x s := by
  obtain ⟨a,ha⟩ := hx
  have he : r=4*(r/4-s/4)+s := by omega
  refine ⟨a+(r/4-s/4),?_⟩
  have hq := congrArg (fun z : ℤ => (z:ℚ)) he
  push_cast at hq ⊢
  linarith

/- Equals one precisely when the binary valuation is even. -/
def z22 (n : ℕ) : ℕ := (n.factorization 2+1)%2

lemma z8 (m : ℕ) : z22 (2*m+1)=1 := by
  simp [z22,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*m+1 by omega)]

lemma z20 (m : ℕ) (hm : 0<m) : z22 (2*m)+z22 m=1 := by
  simp only [z22,Nat.factorization_mul (by decide : 2≠0) hm.ne',Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two]
  omega

lemma z30 (n : ℕ) (hn : 0<n) : congr4 (binary n) (2*(z22 n:ℤ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n;exact ⟨0,by decide +kernel⟩
    let m := n/2
    have hm : 0<m := by dsimp [m];omega
    have lt : m<n := by dsimp [m];omega
    have gd := z20 m hm
    have gm : z22 m<2 := Nat.mod_lt _ (by decide : 0<2)
    by_cases ho : n%2=0
    · have en : n=2*m := by dsimp [m];omega
      have ep : 2*m=2*(m-1)+1+1 := by omega
      have prev := ih (2*(m-1)+1) (by omega) (by omega)
      rw [z8] at prev
      rw [en,ep,z21,←ep,show 2*m/2=m by omega]
      apply congr4_change (z51 prev (ih m lt hm))
      omega
    · have en : n=2*m+1 := by dsimp [m];omega
      rw [en,z8,z21,show (2*m+1)/2=m by omega]
      apply congr4_change (z51 (ih (2*m) (by omega) (by omega)) (ih m lt hm))
      omega

lemma good_shift (n k : ℕ) (hn : 0<n) :
    z22 (2^(n.log2+1)*k+n)=z22 n := by
  let a := n.factorization 2
  let u := n/2^a
  have ha : a≤n.log2 := valuation_le n hn.ne'
  have hu : 2^a*u=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have odd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have uv : 0<u := Nat.pos_of_ne_zero (fun hz => odd (hz ▸ dvd_zero 2))
  let v := 2^(n.log2-a)*k
  have eqn : 2^(n.log2+1)*k+n=2^a*(2*v+u) := by
    dsimp [v];rw [Nat.mul_add,hu]
    have e : 2^a*(2*2^(n.log2-a))=2^(n.log2+1) := by
      rw [Nat.mul_comm 2 _,←pow_succ,←pow_add];congr 1;omega
    rw [←Nat.mul_assoc 2,←Nat.mul_assoc, e]
  rw [eqn]
  simp only [z22,Nat.factorization_mul (by positivity : 2^a≠0) (by omega : 2*v+u≠0),
    Finsupp.add_apply,Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*v+u by omega),Nat.add_zero]
  rfl

end K

/-! # The diagonal sums modulo four -/
namespace K
open Finset

lemma sign_values (h j : ℕ) : signBlock h j=1 ∨ signBlock h j= -1 := by
  induction h generalizing j with
  | zero => simp [signBlock]
  | succ h ih =>
    rw [signBlock];split
    · exact ih _
    · rcases ih (j-2^h) with e|e <;> simp [e]

lemma sign_residue (x : ℚ) (s : ℤ) (j : ℕ) (hx : congr4 x (2*s)) :
    congr4 (thue j*x) (2*s) := by
  rcases sign_values (j.log2+1) j with h|h
  · rwa [thue,h,one_mul]
  · obtain ⟨a,ha⟩ := hx
    rw [thue,h,neg_one_mul];refine ⟨-a-s,?_⟩;push_cast at *;linarith

lemma z50 {f : ℕ → ℚ} {g : ℕ → ℤ} (m : ℕ) (h : ∀ i<m,congr4 (f i) (g i)) :
    congr4 (∑ i∈range m,f i) (∑ i∈range m,g i) := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    exact z51 (ih (fun i hi => h i (by omega))) (h _ (by omega))

lemma z35 (n k : ℕ) (hn : 0<n) : congr4 (array n k) (2*(k+1)*(z22 n:ℤ)) := by
  rw [array_ways n k hn,convolution _ _ _ Nat.lt_log2_self]
  have h (j : ℕ) : congr4 (thue j*binary (2^(n.log2+1)*(k-j)+n)) (2*(z22 n:ℤ)) := by
    apply sign_residue
    have h := z30 (2^(n.log2+1)*(k-j)+n) (by omega)
    rwa [good_shift n _ hn] at h
  have hsum := z50 (k+1) (g:=fun _ => 2*(z22 n:ℤ)) (fun j _ => h j)
  simpa [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_left_comm,mul_assoc] using hsum

export OMA.S_oeis_a381810 (diagonal)

def z12 (N : ℕ) : ℤ := ∑ i∈range N,((N-i:ℕ):ℤ)*z22 (i+1)

lemma diagonal_residue (N : ℕ) : congr4 (diagonal N) (2*z12 N) := by
  rw [diagonal,z12,mul_sum]
  apply z50
  intro i hi
  have e : N-1-i+1=N-i := by omega
  have h := z35 (i+1) (N-1-i) (by omega)
  push_cast at *
  rw [←Nat.cast_one (R:=ℤ),←Nat.cast_add,e] at h
  simpa [mul_assoc] using h

def z0 (n : ℕ) : ℤ := ∑ i∈range n,(z22 (i+1):ℤ)

lemma z17 (n : ℕ) : z12 (n+1)=z12 n+z0 (n+1) := by
  rw [z12,sum_range_succ,z12,z0,sum_range_succ]
  simp only [Nat.add_sub_cancel_left,Nat.cast_one,one_mul]
  rw [←add_assoc,←sum_add_distrib]
  congr 1
  apply sum_congr rfl;intro i hi
  have e : n+1-i=(n-i)+1 := by have := mem_range.mp hi;omega
  rw [e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma z18 (n : ℕ) : (z12 (n+2))%2=(z12 n+(z22 (n+2):ℤ))%2 := by
  rw [z17,z17]
  have h : z0 (n+2)=z0 (n+1)+z22 (n+2) := sum_range_succ ..
  rw [h];omega

lemma z46 (n : ℕ) : (z12 (2*n+1))%2=((n:ℤ)+1)%2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega,z18,
      show 2*n+1+2=2*(n+1)+1 by omega,z8]
    push_cast;omega

lemma z19 (n : ℕ) : (z12 (2*n))%2=((n:ℤ)-z0 n)%2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,z18,show 2*n+2=2*(n+1) by omega]
    have h := z20 (n+1) (by omega)
    have e : z0 (n+1)=z0 n+z22 (n+1) := sum_range_succ ..
    rw [e];push_cast;omega

lemma z3 (n : ℕ) : z0 (2*n)=2*(n:ℤ)-z0 n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have step (k : ℕ) : z0 (k+1)=z0 k+z22 (k+1) := sum_range_succ ..
    rw [show 2*(n+1)=2*n+1+1 by omega,step,step,step n,ih,z8,
      show 2*n+1+1=2*(n+1) by omega]
    have h := z20 (n+1) (by omega)
    push_cast;omega

/- Binary digit sum modulo two, A010060. -/
export OMA.S_oeis_a381810 (morseBit)

lemma count_bit (n : ℕ) : (z0 n)%2=(morseBit n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n;decide +kernel
    · have hi := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
      rw [morseBit,if_neg hn]
      have step (k : ℕ) : z0 (k+1)=z0 k+z22 (k+1) := sum_range_succ ..
      by_cases he : n%2=0
      · have eqn : n=2*(n/2) := by omega
        nth_rw 1 [eqn]
        rw [z3,he];push_cast;omega
      · have eqn : n=2*(n/2)+1 := by omega
        nth_rw 1 [eqn]
        rw [step,z8,z3,show n%2=1 by omega];push_cast;omega

lemma z27 (n : ℕ) :
    congr4 (diagonal (4*n+1)) 2 ∧
    (morseBit n=1 → congr4 (diagonal (4*n)) 2 ∧ congr4 (diagonal (4*n+2)) 2) := by
  constructor
  · apply congr4_change (diagonal_residue _)
    have h := z46 (2*n)
    rw [show 2*(2*n)+1=4*n+1 by omega] at h
    push_cast at h;omega
  · intro bit
    have h := count_bit n
    rw [bit] at h
    have even := z19 (2*n)
    have odd := z19 (2*n+1)
    have e : z0 (2*n+1)=z0 (2*n)+z22 (2*n+1) := sum_range_succ ..
    rw [z3,show 2*(2*n)=4*n by omega] at even
    rw [e,z3,z8,show 2*(2*n+1)=4*n+2 by omega] at odd
    constructor <;> apply congr4_change (diagonal_residue _) <;> push_cast at * <;> omega

end K

/-! # Kernel certificate for the divisibility counterexample of A381810

The two tables are checked against the exact matrix and power recursions.
A finite certificate keeps evaluation of the example inexpensive. -/
namespace K
open Finset

private def matrixTable : List (List ℕ) :=
  [[1],
   [1, 1],
   [1, 2, 1],
   [1, 4, 4, 1],
   [1, 10, 16, 8, 1],
   [1, 36, 84, 64, 16, 1],
   [1, 202, 656, 680, 256, 32, 1],
   [1, 1828, 8148, 10816, 5456, 1024, 64, 1],
   [1, 27338, 167568, 274856, 174336, 43680, 4096, 128, 1],
   [1, 692004, 5866452, 11622976, 8909648, 2794496, 349504, 16384, 256, 1],
   [1, 30251722, 356855440, 841185704, 758606080, 286025376, 44732416, 2796160, 65536, 512, 1],
   [1, 2320518948, 38315189204, 106355219008, 110682080080, 48787989504, 9160150336, 715800576, 22369536, 262144, 1024, 1]]

private def powerTable : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 2, 4, 10, 36, 202, 1828, 27338, 692004, 30251722, 2320518948, 316359580362],
   [1, 3, 9, 35, 201, 1827, 27337, 692003, 30251721, 2320518947, 316359580361, 77477180493603],
   [1, 4, 16, 84, 656, 8148, 167568, 5866452, 356855440, 38315189204, 7352635371152, 2547660633170900],
   [1, 5, 25, 165, 1625, 25509, 664665, 29559717, 2290267225, 314039061413, 77160820913241, 34317392762489765],
   [1, 6, 36, 286, 3396, 64350, 2026564, 109082974, 10243585092, 1704787839326, 509106367263812, 275575947307878750],
   [1, 7, 49, 455, 6321, 140231, 5174449, 326603719, 35994670257, 7036275790791, 2470183452677297, 1573137497080468423],
   [1, 8, 64, 680, 10816, 274856, 11622976, 841185704, 106355219008, 23864250939816, 9621710438390336, 7041080261872007592],
   [1, 9, 81, 969, 17361, 497097, 23693265, 1933411785, 275723872209, 69808185542089, 31769732129318865, 26251969869802505673],
   [1, 10, 100, 1330, 26500, 844018, 44758660, 4064686834, 645268192900, 181906966455026, 92203545302072964, 84879038882540856050],
   [1, 11, 121, 1771, 38841, 1361899, 79523257, 7953317867, 1390748777913, 431945546350571, 241258554545388985, 244779396712068825067],
   [1, 12, 144, 2300, 55056, 2107260, 134333200, 14669468540, 2801267204880, 950251272532860, 579775338831438608, 642662865556736504700],
   [1, 13, 169, 2925, 75881, 3147885, 217520745, 25751085165, 5331487951465, 1961077085413485, 1297561549772589673, 1559958608883428335725],
   [1, 14, 196, 3654, 102116, 4563846, 339781092, 43342891398, 9670152859108, 3833375973464454, 2733732254589152740, 3542596598553893788038],
   [1, 15, 225, 4495, 134625, 6448527, 514581985, 70360548751, 16827975149025, 7151526985713039, 5467942764791539169, 7597523442906885375375],
   [1, 16, 256, 5456, 174336, 8909648, 758606080, 110682080080, 28248268433664, 12811397736563536, 10454071039837169920, 15503268487730897486672],
   [1, 17, 289, 6545, 222241, 12070289, 1092226081, 169368653201, 45943934602273, 22148021690928529, 19210889607930498081, 30285198750659240103313],
   [1, 18, 324, 7770, 279396, 16069914, 1540012644, 252916821786, 72664702894692, 37102130590326554, 34087724788065731172, 56922718531451158372122],
   [1, 19, 361, 9139, 346921, 21065395, 2131275049, 369544320691, 112098780912937, 60433813172754099, 58627069012738350377, 103376085859047987713715],
   [1, 20, 400, 10660, 426000, 27232036, 2900634640, 529511512868, 169113346755600, 95992670850767652, 98050625423845411856, 182045273723167199124260],
   [1, 21, 441, 12341, 517881, 34764597, 3888631033, 745480585013, 250038579895545, 149055009243316021, 159900357829527969017, 311802975754271943999285],
   [1, 22, 484, 14190, 623876, 43878318, 5142361092, 1032914589102, 363000196856836, 226739841407444398, 254871828751453862916, 520779056150578674558382]]

private def cell (tbl : List (List ℕ)) (i j : ℕ) := ((tbl[i]?).getD [])[j]?.getD 0

private lemma matrixTable_ok (i j : ℕ) (hi : i<12) (hj : j<12) :
    matrix i j=cell matrixTable i j := by
  have z : ∀ j : Fin 12, (if j.val=0 then 1 else 0)=cell matrixTable 0 j := by decide +kernel
  have left : ∀ i : Fin 12, cell matrixTable i 0=1 := by decide +kernel
  have step : ∀ i j : Fin 11, cell matrixTable (i.val+1) (j.val+1)=
      ∑ r∈range (i.val+1),cell matrixTable i r*cell matrixTable r j := by decide +kernel
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero => rw [matrix];exact z ⟨j,hj⟩
    | succ i =>
      cases j with
      | zero => rw [z1];exact (left ⟨_,hi⟩).symm
      | succ j =>
        rw [z2,step ⟨i,by omega⟩ ⟨j,by omega⟩]
        apply sum_congr rfl;intro r hr
        have h := mem_range.mp hr
        simp [ih i (by omega) r (by omega) (by omega),ih r (by omega) j (by omega) (by omega)]

private lemma powersTable_ok (t j : ℕ) (ht : t≤21) (hj : j<12) :
    powers t j=(cell powerTable t j:ℕ) := by
  have z : ∀ j : Fin 12, cell powerTable 0 j=1 := by decide +kernel
  have step : ∀ t : Fin 21, ∀ j : Fin 12, cell powerTable (t.val+1) j=
      ∑ r∈range (j.val+1),cell matrixTable j r*cell powerTable t r := by decide +kernel
  induction t generalizing j with
  | zero => simp [powers,z ⟨j,hj⟩]
  | succ t ih =>
    rw [powers,applyRow,step ⟨t,by omega⟩ ⟨j,hj⟩,Nat.cast_sum]
    apply sum_congr rfl;intro r hr
    have h := mem_range.mp hr
    simp [Nat.cast_mul,matrixTable_ok j r hj (by omega),ih r (by omega) (by omega)]

lemma z6 : array 1024 10=520779056150578674558382 := by
  have va : (1024:ℕ).factorization 2=10 := by decide +kernel
  rw [array,va]
  change powers 21 11=_
  rw [powersTable_ok 21 11 (by decide) (by decide)]
  decide +kernel

end K

/-! # Clearing the binary denominators and sampling a residue class -/
namespace K
open Finset PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

/- One independent residue choice for each binary z36. -/
export OMA.S_oeis_a381810 (geomP)

export OMA.S_oeis_a381810 (box)

export OMA.S_oeis_a381810 (sect)

lemma z29 (c m : ℕ) : (1-Polynomial.X^c)*geomP c m=1-Polynomial.X^(c*m) := by
  induction m with
  | zero => simp [geomP]
  | succ m ih =>
    rw [geomP,sum_range_succ,mul_add,←geomP,ih,Nat.mul_succ,pow_add];ring

lemma z25 (j : ℕ) : mk (ways (j+1))*(1-X^(2^(j+1)))=mk (ways j) := by
  ext n
  simp only [mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_mk]
  by_cases h : 2^(j+1)≤n
  · rw [if_pos h]
    have eqn := z55 j (n-2^(j+1))
    rw [Nat.sub_add_cancel h] at eqn
    linarith
  · simp [h,z47 j n (by omega)]

lemma z44 : mk (ways 0)*(1-X)=1 := by
  ext n
  cases n with
  | zero => simp [mul_sub,ways]
  | succ n => simp [mul_sub,coeff_succ_mul_X,ways]

lemma ways_box (D j : ℕ) (hj : j≤D) :
    mk (ways j)*(1-X^(2^(D+1)))^(j+1)=(box D j:ℚ⟦X⟧) := by
  have ident (i : ℕ) (hi : i≤D+1) : (1-X^(2^i))*(geomP (2^i) (2^(D+1-i)):ℚ⟦X⟧)=1-X^(2^(D+1)) := by
    have h := congrArg (fun p : ℚ[X] => (p:ℚ⟦X⟧)) (z29 (2^i) (2^(D+1-i)))
    simpa [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,←pow_add,Nat.add_sub_of_le hi] using h
  induction j with
  | zero =>
    rw [pow_one,←ident 0 (by omega)]
    simpa [←mul_assoc,z44,box] 
  | succ j ih =>
    rw [pow_succ]
    nth_rw 2 [←ident (j+1) (by omega)]
    calc
      _ = (mk (ways (j+1))*(1-X^(2^(j+1))))*(1-X^(2^(D+1)))^(j+1)*
          (geomP (2^(j+1)) (2^(D+1-(j+1))):ℚ⟦X⟧) := by ring
      _ = _ := by rw [z25,ih (by omega)];simp [box,prod_range_succ,Polynomial.coe_mul]

lemma sect_step (w v : ℕ) (hv : v<w) (f : ℚ⟦X⟧) :
    sect w v (f*(1-X^w))=sect w v f*(1-X) := by
  ext k
  cases k with
  | zero => simp [sect,mul_sub,coeff_mul_X_pow',hv.not_ge]
  | succ k =>
    simp only [sect,coeff_mk,mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_succ_mul_X]
    rw [Nat.mul_succ,if_pos (by omega),show w*k+w+v-w=w*k+v by omega]

lemma sect_pow (w v m : ℕ) (hv : v<w) (f : ℚ⟦X⟧) :
    sect w v (f*(1-X^w)^m)=sect w v f*(1-X)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,←mul_assoc,sect_step _ _ hv,ih,pow_succ,mul_assoc]

lemma section_box (D v : ℕ) (hv : v<2^D) :
    mk (fun k => ways D (2*(2^D*k+v)))*(1-X)^(D+1)=sect (2^(D+1)) (2*v) (box D D) := by
  have h : 2*v<2^(D+1) := by rw [pow_succ];omega
  rw [←ways_box D D le_rfl,sect_pow _ _ _ h];congr 1
  ext k;simp only [sect,coeff_mk]
  congr 1;rw [pow_succ];ring

end
end K

/-! # Degree and binomial coefficients of the row numerators -/
namespace K
open Finset PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

lemma z37 (c m : ℕ) : (geomP c m).natDegree≤c*(m-1) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [Polynomial.natDegree_X_pow]
  exact Nat.mul_le_mul_left _ (by have := mem_range.mp hd;omega)

lemma box_degree (D j : ℕ) (hj : j≤D) :
    (box D j).natDegree+2^(j+1)≤(j+1)*2^(D+1)+1 := by
  have bd (i : ℕ) (hi : i≤D+1) :
      (geomP (2^i) (2^(D+1-i))).natDegree+2^i≤2^(D+1) := by
    have hp : 0<2^(D+1-i) := by positivity
    have e : 2^i*(2^(D+1-i)-1)+2^i=2^(D+1) := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,show 2^(D+1-i)-1+1=2^(D+1-i) by omega,←pow_add,Nat.add_sub_of_le hi]
    have h := z37 (2^i) (2^(D+1-i))
    omega
  induction j with
  | zero =>
    have h := bd 0 (by omega)
    simp [box] at *;omega
  | succ j ih =>
    have prev := ih (by omega)
    have h := bd (j+1) (by omega)
    have split : box D (j+1)=box D j*geomP (2^(j+1)) (2^(D+1-(j+1))) := prod_range_succ ..
    rw [split,pow_succ (n:=j+1),Nat.succ_mul]
    have deg := Polynomial.natDegree_mul_le (p:=box D j) (q:=geomP (2^(j+1)) (2^(D+1-(j+1))))
    omega

lemma z26 (m : ℕ) : (1-(X:ℚ⟦X⟧))^m =
    ∑ j∈range (m+1),X^j*C (((-1:ℚ)^j)*(m.choose j:ℚ)) := by
  rw [sub_eq_neg_add,add_pow]
  apply sum_congr rfl;intro j _
  simp only [map_mul,map_pow,map_neg,map_one,one_pow,mul_one,map_natCast]
  rw [show -(X:ℚ⟦X⟧)=(-1)*X by ring,mul_pow];ring

lemma row_coefficient (f : ℕ → ℚ) (m k : ℕ) :
    coeff k (mk f*(1-X)^m)=∑ j∈range (k+1),(m.choose j:ℚ)*f (k-j)*(-1)^j := by
  rw [z26,mul_sum,map_sum]
  have ew (j : ℕ) : coeff k (mk f*(X^j*C ((-1:ℚ)^j*(m.choose j:ℚ))))=
      if j≤k then (m.choose j:ℚ)*f (k-j)*(-1)^j else 0 := by
    rw [←mul_assoc,coeff_mul_C,coeff_mul_X_pow']
    split <;> simp [coeff_mk] <;> ring
  simp_rw [ew]
  by_cases h : k≤m
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega : k+1≤m+1)) _ _
    · intro j hj;have h := (mem_sdiff.mp hj).2;simp only [mem_range] at h;rw [if_neg (by omega)]
    · intro j hj;rw [if_pos (by have := mem_range.mp hj;omega)]
  · apply sum_subset_zero_on_sdiff (range_mono (by omega : m+1≤k+1)) _ _
    · intro j hj;have hh := (mem_sdiff.mp hj).2;simp only [mem_range] at hh
      simp [Nat.choose_eq_zero_of_lt (by omega : m<j)]
    · intro j hj;rw [if_pos (by have := mem_range.mp hj;omega)]

lemma row_tail (n k : ℕ) (hn : 0<n) (hk : n.log2+1≤k) :
    coeff k (mk (array n)*(1-X)^(n.log2+1+1))=0 := by
  let D := n.log2+1
  let w := 2^(D+1)
  have eqn : array n=fun k => ways D (2*(2^D*k+n)) := funext (fun k => array_ways n k hn)
  rw [eqn,section_box _ _ Nat.lt_log2_self,sect,coeff_mk,Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hh := box_degree D D le_rfl
  have bound := Nat.mul_le_mul_left w hk
  change w*D≤w*k at bound
  change (box D D).natDegree<w*k+2*n
  change (box D D).natDegree+w≤(D+1)*w+1 at hh
  rw [Nat.succ_mul,Nat.mul_comm D w] at hh;omega

end
end K

/-! # Kurkov's conjectures about the binary partition array (OEIS A381810) -/
namespace K
open Finset PowerSeries
open scoped Polynomial PowerSeries
noncomputable section

lemma main :
    (∀ n : ℕ, 0<n → ∃ p : ℚ[X], p.natDegree=n.log2+1 ∧ ∀ k : ℕ,p.eval (k:ℚ)=array n k) ∧
    (∀ n : ℕ, 0<n → array n 0=binary n) ∧
    (∀ n k : ℕ, 0<n → array n k=
      ∑ j∈range (k+1),thue j*binary (2^(n.log2+1)*(k-j)+n)) ∧
    (∀ n k : ℕ, 0<n → evenArray n k=
      ∑ j∈range (k+1),thue j*binary (2^(n.log2+1)*(k-j)+(n-2^n.log2))) ∧
    (Nat.Coprime 11 105 ∧ array 1024 10=520779056150578674558382 ∧
      ¬∃ z : ℤ, array 1024 10=22*(z:ℚ)) ∧
    (∀ n : ℕ, 0<n →
      mk (array n)*(1-X)^(n.log2+2)=sect (2^(n.log2+2)) (2*n) (box (n.log2+1) (n.log2+1)) ∧
      mk (evenArray n)*(1-X)^(n.log2+2)=sect (2^(n.log2+2)) (2*(n-2^n.log2)) (box (n.log2+1) (n.log2+1))) ∧
    (∀ n k : ℕ, 0<n →
      coeff k (mk (array n)*(1-X)^(n.log2+2))=
        if k<n.log2+1 then ∑ j∈range (k+1),((n.log2+2).choose j:ℚ)*array n (k-j)*(-1)^j else 0) ∧
    (∀ n : ℕ, congr4 (diagonal (4*n+1)) 2 ∧
      (morseBit n=1 → congr4 (diagonal (4*n)) 2 ∧ congr4 (diagonal (4*n+2)) 2)) := by
  refine ⟨fun n hn => polynomial_rows n hn.ne',?_,?_,?_,?_,?_,?_,z27⟩
  · intro n hn;simpa [binary] using array_ways n 0 hn
  · intro n k hn;rw [array_ways n k hn,convolution _ _ _ Nat.lt_log2_self]
  · intro n k hn;rw [even_ways n k hn,convolution _ _ _ ((Nat.sub_le _ _).trans_lt Nat.lt_log2_self)]
  · refine ⟨by decide,z6,?_⟩
    rw [z6];rintro ⟨z,h⟩
    have hi : (520779056150578674558382:ℤ)=22*z := by exact_mod_cast h
    omega
  · intro n hn
    have ea := funext (fun k => array_ways n k hn)
    have eb := funext (fun k => even_ways n k hn)
    rw [ea,eb];exact ⟨section_box _ _ Nat.lt_log2_self,section_box _ _ ((Nat.sub_le _ _).trans_lt Nat.lt_log2_self)⟩
  · intro n k hn;split
    · exact row_coefficient ..
    · exact row_tail n k hn (by omega)

end
end K

theorem OMA.solution : type_of% @OMA.S_oeis_a381810.main := K.main
