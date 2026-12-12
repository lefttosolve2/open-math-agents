import FormalConjectures.ErdosProblems.«60»
import Mathlib

/-
A disproof of the two copies variant of Erdős 60.

For arbitrarily large q = 4^k the order q²+q+2 admits a graph above
the extremal number with fewer than two copies of the four cycle.

This is a joint Left to Solve proof. The source references at each stage
identify the team contributions, including the estimates on defects and
the assembly of the power bound, the trace argument and the final packing
and completion. The new steps here bound the largest deficit by a constant,
pass to saturated rows and exclude the remaining perfect matching in
characteristic three.

Suppose every graph with one more edge than an extremal graph has at
least two squares at these orders. Adding any absent edge to an extremal
graph gives two distinct paths of length three between its endpoints.
Splitting a point in a polarity graph also forces a lower bound on the
extremal edge count. We use these facts to study an extremal graph.

The degree and merger arguments first bound all deficits by a sublinear
power of q. Weighted incidence estimates in Narrow then exclude any large
maximum deficit. Saturating loops leaves only small nonnegative residual
deficits. If any remain, the packing argument gives a completion by one
point with too few loops for the trace bound. Otherwise the missing pairs
form a matching whose permutation matrix would be a square modulo three
despite having determinant minus one.

The argument studies simple graphs with no square at critical orders q²+q+2.
It uses ideas of Howe, Huffman, Kohlmeyer and Kruer on degree deficits and
completion, together with the LTS work credited in the individual sections.
-/
section
-- Source: https://wiki.lefttosolve.com/api/lemmas/27b2885c74395072bfb7 (via LTS Wiki)
open Finset Matrix
namespace CriticalDegrees
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem row (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2)
    (hd : ∀ i, ∑ j, A i j = q+1-f i)
    (hb : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (i : V) : ∑ j, B i j = 1 + q*f i + ∑ z, A i z*f z := by
  have rows : ∑ j, (A*A) i j = (q+1-f i)*(q+1) - ∑ z, A i z*f z := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hd, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hd]
  have total := sum_congr (s₁ := univ) rfl (fun j _ => hb i j)
  simp only [sum_add_distrib, rows, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_eq, mem_univ, if_true, hn] at total
  linarith only [total]
theorem budget (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (asym : ∀ i j, A i j = A j i)
    (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (hq : 1 ≤ q) (edges : q*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j) :
    (∑ i, f i) ≤ 2*q-4 ∧ (∑ i, (f i)^2) ≤ 5*q^2 := by
  have hi : ∑ i, f i ≤ 2*q-4 := by
    simp_rw [deg] at edges
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hn] at edges
    linarith only [edges]
  refine ⟨hi, ?_⟩
  have hs : (∑ i, ∑ z, A i z*f z) = (q+1)*(∑ i, f i) - ∑ i, (f i)^2 := by
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, show ∑ z, A z i = q+1-f i by
      rw [← deg i]; exact sum_congr rfl fun z _ => asym z i]
    ring
  have tot : 0 ≤ ∑ i, ∑ j, B i j := sum_nonneg fun i _ => sum_nonneg fun j _ => bb i j
  simp_rw [row A B f q hn deg gram] at tot
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn, ← mul_sum,hs] at tot
  linarith only [hq, tot, mul_le_mul_of_nonneg_left hi (by omega : 0 ≤ 2*q+1)]
theorem moments (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (asym : ∀ i j, A i j = A j i) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (rows : ∀ i, ∑ j, B i j = 1 + q*f i + ∑ j, A i j*f j)
    (H : Finset V) :
    let h : ℤ := H.card
    let N := ∑ j ∈ H, -f j
    let r := fun i => ∑ j ∈ H, A i j
    (∑ i, r i) = (q+1)*h+N ∧ (∑ i, (r i)^2) ≤ h^2+q*h+N ∧
    q*N-h ≤ (∑ i, r i*f i) := by
  intro h N r
  have col (j : V) : ∑ i, A i j = q+1-f j := by
    rw [← deg j]
    exact sum_congr rfl fun i _ => asym i j
  refine ⟨?_, ?_, ?_⟩
  · unfold r h N
    rw [sum_comm (f := fun i j => A i j)]
    simp_rw [col]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_neg_distrib]
    ring
  · have hu : (∑ i, (r i)^2) = ∑ j ∈ H, ∑ k ∈ H, (A*A) j k := by
      simp only [r, pow_two, Matrix.mul_apply]
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      rw [asym i j]
    rw [hu]
    calc
      _ ≤ ∑ j ∈ H, (h + (q-f j)) := by
        refine sum_le_sum fun j hj => ?_
        have aux := sum_congr (s₁ := H) rfl fun k _ => gram j k
        have nn : 0 ≤ ∑ k ∈ H, B j k := sum_nonneg fun k _ => bb j k
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
          sum_ite_eq, hj, if_true] at aux
        unfold h
        linarith only [aux,nn]
      _ = _ := by
        unfold N h
        rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, sum_neg_distrib]
        simp only [nsmul_eq_mul]
        ring
  · unfold N r
    simp_rw [sum_mul]
    rw [sum_comm, mul_sum, show h = ∑ _j ∈ H, (1:ℤ) by simp [h], ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have nn : 0 ≤ ∑ k, B j k := sum_nonneg fun k _ => bb j k
    rw [rows] at nn
    rw [show ∑ i, A i j * f i = ∑ i, A j i*f i by
      exact sum_congr rfl fun i _ => by rw [asym i j]]
    linarith only [nn]
omit [DecidableEq V] in
set_option maxHeartbeats 1200000 in
theorem centered (f r : V → ℤ) (q h N : ℤ) (hq : 42 ≤ q)
    (hh : 0 ≤ h) (hhN : h ≤ N) (hn : (Fintype.card V : ℤ) = q^2+q+2)
    (hF : (∑ i, f i) ≤ 2*q-4) (hQ : (∑ i, (f i)^2) ≤ 5*q^2)
    (hr : (∑ i, r i) = (q+1)*h+N)
    (hr2 : (∑ i, (r i)^2) ≤ h^2+q*h+N)
    (hrf : q*N-h ≤ (∑ i, r i*f i)) :
    N ≤ 6*q := by
  have hq1 : 0 ≤ q+1 := by omega
  have hpos : 0 ≤ N := by omega
  have moment : 0 ≤ (q+1)^2 * ((∑ i, (r i)^2) - 2*(∑ i, r i*f i) + ∑ i, (f i)^2)
      - 2*(q+1)*h*((∑ i, r i) - ∑ i, f i) + (q^2+q+2)*h^2 := by
    rw [← hn, show (Fintype.card V : ℤ)*h^2 = ∑ _i : V, h^2 by
      rw [sum_const,card_univ,nsmul_eq_mul]]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    linarith only [sq_nonneg ((q+1)*(r i - f i)-h)]
  have energy : (∑ i, (r i)^2) - 2*(∑ i, r i*f i) + ∑ i, (f i)^2 ≤
      h^2+(-q+3)*N+5*q^2 := by
    linarith only [hr2,hrf,hQ, mul_le_mul_of_nonneg_left hhN (by omega : 0 ≤ q+2)]
  have cross : (q^2+q+2)*h^2 - 2*(q+1)*h*((∑ i, r i) - ∑ i, f i) ≤
      (q+1)^2 * (4*N-h^2) := by
    have aux : 2*(q+1)*h * (∑ i, f i) ≤ 2*(q+1)*h * (2*(q+1)) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [hr]
    linarith only [aux, mul_le_mul_of_nonneg_left hhN (sq_nonneg (q+1)),
      mul_nonneg (by omega : 0 ≤ q-1) (sq_nonneg h), show 0 ≤ (q+1)*h*N by positivity]
  have hn' : 0 ≤ (q+1)^2 * ((-q+7)*N+5*q^2) := by
    linarith only [moment,cross,mul_le_mul_of_nonneg_left energy (sq_nonneg (q+1))]
  have hprod := nonneg_of_mul_nonneg_right hn' (show 0 < (q+1)^2 by positivity)
  by_contra! hg
  linarith only [hprod, mul_lt_mul_of_pos_left hg (by omega : 0 < q-7),
    mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ q-42)]
theorem local_bound (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (rows : ∀ i, ∑ j, B i j = 1 + q*f i + ∑ j, A i j*f j)
    (hq : 1 ≤ q) (x : V) :
    let H := univ.filter fun j => f j < 0
    let r := ∑ j ∈ H, A x j
    let P := ∑ j, max (f j) 0
    0 ≤ r ∧ r ≤ q+1-f x ∧ (q-1-max (f x) 0)*r ≤ P := by
  intro H r P
  have ann (i j : V) : 0 ≤ A i j := by rcases ab i j with h|h <;> omega
  have hr : 0 ≤ r := sum_nonneg fun j _ => ann x j
  have hs : r ≤ q+1-f x := by
    rw [← deg]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ H) fun j _ _ => ann x j
  refine ⟨hr, hs, ?_⟩
  let w := fun j => max (f j) 0
  have wp (j : V) : 0 ≤ w j := le_max_right ..
  have low (j : V) (hj : j ∈ H) : q-1 ≤ ∑ y, A j y*w y := by
    have hn : 0 ≤ ∑ y, B j y := sum_nonneg fun y _ => bb j y
    rw [rows] at hn
    have hj' : f j < 0 := (mem_filter.mp hj).2
    have := mul_le_mul_of_nonneg_left (show f j ≤ -1 by omega) (show 0 ≤ q by omega)
    refine le_trans (b := ∑ y, A j y*f y) (by linarith) ?_
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left ..) (ann j y)
  have cnt (y : V) : (∑ j ∈ H, A x j * A j y) ≤ 1 + if x=y then r else 0 := by
    by_cases he : x=y
    · subst y
      rw [if_pos rfl]
      have hb : (∑ j ∈ H, A x j * A j x) ≤ r := sum_le_sum fun j _ => by
        rcases ab j x with h|h <;> rw [h] <;> simp [ann]
      omega
    · rw [if_neg he,add_zero]
      have hh : (∑ j ∈ H, A x j*A j y) ≤ (A*A) x y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ H) fun j _ _ => mul_nonneg (ann x j) (ann j y)
      have := gram x y
      rw [if_neg he] at this
      linarith only [hh,this,bb x y]
  have hmain : (q-1)*r ≤ P + r*w x := by
    calc
      _ = ∑ j ∈ H, A x j*(q-1) := by unfold r; rw [← sum_mul, mul_comm]
      _ ≤ ∑ j ∈ H, A x j*(∑ y, A j y*w y) := by
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (low j hj) (ann x j)
      _ = ∑ y, (∑ j ∈ H, A x j*A j y)*w y := by
        simp_rw [mul_sum, ← mul_assoc, sum_mul]
        rw [sum_comm]
      _ ≤ ∑ y, (1 + if x=y then r else 0)*w y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (cnt y) (wp y)
      _ = _ := by
        simp only [add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
        rfl
  change (q-1-w x)*r ≤ P
  linarith only [hmain]
omit [DecidableEq V] in
theorem signed (f : V → ℤ) :
    let H := univ.filter fun i => f i < 0
    (∑ i, max (f i) 0) = (∑ i, f i) + ∑ i ∈ H, -f i := by
  intro H
  unfold H
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega
theorem frequency (q k P r : ℤ) (hq : 42 ≤ q) (hp : P ≤ 8*q)
    (hr : 0 ≤ r) (hd : r ≤ q+1-k) (hc : (q-1-max k 0)*r ≤ P) :
    r^2 ≤ 10*q := by
  by_cases h : k ≤ 0
  · rw [max_eq_right h] at hc
    have hh : r ≤ 9 := by
      by_contra! hg
      nlinarith only [hq,hp,hc,mul_lt_mul_of_pos_left hg (by omega : 0 < q-1)]
    nlinarith
  · rw [max_eq_left (by omega : 0 ≤ k)] at hc
    have hs := mul_le_mul_of_nonneg_right hd hr
    have hrq : r ≤ q := by omega
    linarith
set_option maxHeartbeats 1400000 in
theorem mass (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (asym : ∀ i j, A i j = A j i)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (hq : 100000 ≤ q) (edges : q*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j) :
    let N := ∑ i ∈ univ.filter (fun i => f i < 0), -f i
    N^2 ≤ 810*q ∧ 10*N ≤ q ∧ 10*(∑ i, max (f i) 0) ≤ 21*q-40 := by
  intro N
  let H := univ.filter fun i => f i < 0
  let h : ℤ := H.card
  let r := fun i => ∑ j ∈ H, A i j
  let P := ∑ i, max (f i) 0
  have hh : 0 ≤ h := by unfold h; positivity
  have hhN : h ≤ N := by
    change (H.card : ℤ) ≤ ∑ j ∈ H, -f j
    rw [show (H.card : ℤ) = ∑ _i ∈ H, (1:ℤ) by simp]
    apply sum_le_sum
    intro i hi
    have : f i < 0 := (mem_filter.mp hi).2
    omega
  have rows := row A B f q hn deg gram
  obtain ⟨hF,hQ⟩ := budget A B f q hn asym bb deg gram (by omega) edges
  obtain ⟨hr,hr2,hrf⟩ := moments A B f q asym bb deg gram rows H
  have hN := centered f r q h N (by omega) hh hhN hn hF hQ hr hr2 hrf
  have hp : P = (∑ i, f i) + N := signed f
  have hp8 : P ≤ 8*q := by omega
  have hne : (univ : Finset V).Nonempty := by
    rw [← card_pos,card_univ]
    have hc : (0:ℤ) < Fintype.card V := by rw [hn]; positivity
    exact_mod_cast hc
  obtain ⟨x,_,hx⟩ := exists_max_image univ r hne
  have loc := local_bound A B f q ab bb deg gram rows (by omega)
  have hhx : 0 ≤ r x ∧ r x ≤ q+1-f x ∧ (q-1-max (f x) 0)*r x ≤ P := loc x
  have hx2 := frequency q (f x) P (r x) (by omega) hp8 hhx.1 hhx.2.1 hhx.2.2
  have inc : (q-1)*N ≤ r x * P := by
    calc
      _ ≤ q*N - h := by linarith only [hhN]
      _ ≤ ∑ i, r i*f i := hrf
      _ ≤ ∑ i, r x*max (f i) 0 := by
        apply sum_le_sum
        intro i hi
        have hn' : 0 ≤ r i := (loc i).1
        exact (mul_le_mul_of_nonneg_left (le_max_left (f i) 0) hn').trans
          (mul_le_mul_of_nonneg_right (hx i hi) (le_max_right ..))
      _ = _ := by unfold P; rw [mul_sum]
  have hnx : N ≤ 9*r x := by
    by_contra! hg
    linarith only [inc, mul_lt_mul_of_pos_left hg (by omega : 0 < q-1),
      mul_le_mul_of_nonneg_left hp8 hhx.1, mul_nonneg hhx.1 (by omega : 0 ≤ q-9)]
  have hs : N^2 ≤ 810*q := by
    nlinarith only [hx2,mul_self_le_mul_self (by omega : 0 ≤ N) hnx]
  have ht : 10*N ≤ q := by
    by_contra! hg
    nlinarith only [hs,mul_self_lt_mul_self (by omega : 0 ≤ q) hg,
      mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ q-81000)]
  exact ⟨hs,ht,by change 10*P ≤ _; omega⟩
theorem spread (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (x : V) (S : Finset V) (hs : ∀ j ∈ S, A x j = 1)
    (w : V → ℤ) (hw : ∀ y, 0 ≤ w y) :
    (∑ j ∈ S, ∑ y, A j y*w y) ≤ (∑ y, w y) + (S.card-1:ℤ)*w x := by
  have ann (i j : V) : 0 ≤ A i j := by rcases ab i j with h|h <;> omega
  have localSum (y : V) : (∑ j ∈ S, A j y) ≤ 1 + if x=y then (S.card:ℤ)-1 else 0 := by
    by_cases he : x=y
    · rw [if_pos he, show 1 + ((S.card:ℤ)-1) = S.card by omega]
      calc
        _ ≤ ∑ _j ∈ S, (1:ℤ) := by
          apply sum_le_sum
          intro j _
          rcases ab j y with h|h <;> omega
        _ = _ := by simp
    · rw [if_neg he,add_zero]
      have hg := gram x y
      rw [if_neg he] at hg
      calc
        _ = ∑ j ∈ S, A x j * A j y := sum_congr rfl fun j hj => by rw [hs j hj,one_mul]
        _ ≤ (A*A) x y := sum_le_sum_of_subset_of_nonneg (subset_univ S)
          fun j _ _ => mul_nonneg (ann x j) (ann j y)
        _ ≤ 1 := by linarith only [hg,bb x y]
  rw [sum_comm]
  calc
    _ ≤ ∑ y, (1 + if x=y then (S.card:ℤ)-1 else 0)*w y := by
      apply sum_le_sum
      intro y _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (localSum y) (hw y)
    _ = _ := by simp [add_mul,ite_mul,sum_add_distrib]
set_option maxHeartbeats 900000 in
theorem fiber (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (asym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (rows : ∀ i, ∑ j, B i j = 1 + q*f i + ∑ j, A i j*f j)
    (hq : 0 ≤ q) (i x : V) (hi : f i ≤ -2) (hxi : A x i = 1) :
    let S := univ.filter fun j => f j < 0 ∧ A x j = 1
    let h : ℤ := S.card
    let d := q+1-f x
    h ≤ d ∧ q*(h+1) ≤ (∑ y, max (f y) 0) + (d-h) + (h-1)*max (f x) 0 := by
  intro S h d
  have ann (u v : V) : 0 ≤ A u v := by rcases ab u v with e|e <;> omega
  have hs (j : V) (hj : j ∈ S) : A x j = 1 := (mem_filter.mp hj).2.2
  have his : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega,hxi⟩
  have hem : (∑ y ∈ S, A x y) = h := by
    calc
      _ = ∑ _y ∈ S, (1:ℤ) := sum_congr rfl hs
      _ = _ := by simp [h]
  have ht : h ≤ d := by
    rw [← hem, show d = ∑ y, A x y from (deg x).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ => ann x y
  refine ⟨ht,?_⟩
  let w := fun y => max (f y) 0 + (A x y - if y ∈ S then A x y else 0)
  have hw (y : V) : 0 ≤ w y := by
    have := ann x y
    unfold w
    split <;> omega
  have hwx : w x = max (f x) 0 := by simp [w,diag]
  have htot : ∑ y, w y = (∑ y, max (f y) 0) + (d-h) := by
    unfold w
    rw [sum_add_distrib, sum_sub_distrib, deg, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, hem, d]
  have hw' (y : V) : f y + A y x ≤ w y := by
    rw [asym y x]
    unfold w
    split
    next hy =>
      have := (mem_filter.mp hy).2.1
      rw [hs y hy]
      omega
    next => omega
  have each (j : V) (hj : j ∈ S) : q + (if i=j then q else 0) ≤ ∑ y, A j y*w y := by
    have hjf := (mem_filter.mp hj).2.1
    have hn : j ≠ x := by
      intro he
      have hh := hs j hj
      rw [he,diag] at hh
      omega
    have hg := gram j x
    rw [if_neg hn] at hg
    have hb : B j x ≤ ∑ y, B j y := single_le_sum (fun y _ => bb j y) (mem_univ _)
    rw [rows] at hb
    have hk : q + (if i=j then q else 0) ≤ -q * f j := by
      split
      next eq => subst j; nlinarith
      next => nlinarith
    calc
      _ ≤ (∑ y, A j y*f y) + (A*A) j x := by linarith only [hk,hb,hg]
      _ = ∑ y, A j y*(f y + A y x) := by simp only [Matrix.mul_apply,mul_add,sum_add_distrib]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hw' y) (ann j y)
  have he := (sum_le_sum each).trans (spread A B f q ab bb gram x S hs w hw)
  rw [htot,hwx,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos his] at he
  unfold h
  linarith only [he]
theorem small_fiber (N h d : ℤ) (hn : 2 ≤ N) (hd : h ≤ d)
    (ht : (h-2)*d+3 ≤ N-2) : 5*(h-1) ≤ 2*(N-2) := by
  by_cases hh : h ≤ 1
  · omega
  have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ h-2 by omega)
  nlinarith only [ht,hm,sq_nonneg (4*(h-1)-5)]
theorem gap (q N P W : ℤ) (hq : 100000 ≤ q) (hn : 2 ≤ N) (hN : 10*N ≤ q)
    (hp : P ≤ 2*q-4+N) (hw : 2*q-1 ≤ W)
    (he : 5*((q-1)*N+1) ≤ (5+2*(N-2))*P + 3*(N-2)*(P-W)) : False := by
  have hnp : 0 ≤ N-2 := by omega
  have hm : 2*P + 3*(P-W) ≤ 5*(q-2) := by omega
  linarith only [hp,he,mul_le_mul_of_nonneg_left hm hnp]
set_option maxHeartbeats 1600000 in
theorem upper (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (asym : ∀ i j, A i j = A j i)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (hq : 100000 ≤ q) (edges : q*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j)
    (diag : ∀ i, A i i = 0) (i : V) : -1 ≤ f i := by
  by_contra! he
  have hi : f i ≤ -2 := by omega
  let H := univ.filter fun j => f j < 0
  let N := ∑ j ∈ H, -f j
  let w := fun j => max (f j) 0
  let P := ∑ j, w j
  let W := ∑ x, A i x*w x
  let h := fun x => ∑ j ∈ H, A x j
  have hiH : i ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have ha (u v : V) : 0 ≤ A u v := by rcases ab u v with a|a <;> omega
  have hhN : (H.card:ℤ)+1 ≤ N := by
    have hem : (H.card:ℤ) + 1 = ∑ j ∈ H, (1+(if i=j then 1 else 0):ℤ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,if_pos hiH]
    rw [hem]
    refine sum_le_sum fun j hj => ?_
    have hjf : f j < 0 := (mem_filter.mp hj).2
    split
    next eq => subst j; omega
    next => omega
  have hn' : 2 ≤ N := by
    have : 0 < H.card := card_pos.mpr ⟨i,hiH⟩
    omega
  have hN : 10*N ≤ q := (mass A B f q hn asym ab bb deg gram hq edges).2.1
  have hF := (budget A B f q hn asym bb deg gram (by omega) edges).1
  have hp : P ≤ 2*q-4+N := by
    rw [show P = (∑ j, f j) + N from signed f]
    omega
  have rows := row A B f q hn deg gram
  have hw : 2*q-1 ≤ W := by
    have hnn : 0 ≤ ∑ y, B i y := sum_nonneg fun y _ => bb i y
    rw [rows] at hnn
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ q by omega)
    exact le_trans (by linarith only [hm,hnn] : 2*q-1 ≤ ∑ y, A i y*f y)
      (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left ..) (ha i y))
  have hb (x : V) : h x ≤ (H.card:ℤ) := by
    calc
      _ ≤ ∑ _j ∈ H, (1:ℤ) := sum_le_sum fun j _ => by
        rcases ab x j with a|a <;> omega
      _ = _ := by simp
  have hm (x : V) (hxi : A x i = 1) (hx : 0 < f x) : 5*(h x-1) ≤ 2*(N-2) := by
    let S := univ.filter fun j => f j < 0 ∧ A x j = 1
    have hc : h x = (S.card:ℤ) := by
      calc
        _ = ∑ j ∈ H, (if A x j = 1 then 1 else 0 : ℤ) := by
          refine sum_congr rfl fun j _ => ?_
          rcases ab x j with a|a <;> simp [a]
        _ = _ := by
          rw [← sum_filter]
          simp [H,filter_filter,S]
    obtain ⟨hd,hs⟩ := fiber A B f q ab bb gram asym diag deg rows (by omega) i x hi hxi
    change q*((S.card:ℤ)+1) ≤ P + (q+1-f x-S.card) + ((S.card:ℤ)-1)*max (f x) 0 at hs
    rw [max_eq_left hx.le] at hs
    rw [hc]
    apply small_fiber N _ (q+1-f x) hn' hd
    linarith only [hs,hp]
  have each (x : V) :
      5*(h x*f x) ≤ (5+2*(N-2))*w x + 3*(N-2)*(w x-A i x*w x) := by
    have hn0 : 0 ≤ h x := sum_nonneg fun j _ => ha x j
    by_cases hx : 0 < f x
    · have hwe : w x = f x := max_eq_left hx.le
      rw [hwe]
      rcases ab i x with hx0|hx1
      · rw [hx0,zero_mul,sub_zero]
        have hbd : 5*h x ≤ 5+2*(N-2)+3*(N-2) := by have := hb x; omega
        linarith only [mul_le_mul_of_nonneg_right hbd hx.le]
      · rw [hx1,one_mul,sub_self,mul_zero,add_zero]
        have hlocal := hm x ((asym x i).trans hx1) hx
        linarith only [mul_le_mul_of_nonneg_right hlocal hx.le]
    · rw [show w x = 0 from max_eq_right (by omega)]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hn0 (not_lt.mp hx)]
  have hsum := sum_le_sum (s := univ) (fun x _ => each x)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at hsum
  have hrf : q*N-H.card ≤ ∑ x, h x*f x :=
    (moments A B f q asym bb deg gram rows H).2.2
  apply gap q N P W hq hn' hN hp hw
  exact le_trans (by linarith only [hhN,hrf] : 5*((q-1)*N+1) ≤ 5*(∑ x, h x*f x)) hsum
omit [DecidableEq V] in
theorem paired (g : V → V → ℤ) (sym : ∀ i j, g i j = g j i)
    (diag : ∀ i, g i i = 0) : Even (∑ i, ∑ j, g i j) := by
  let e := Fintype.equivFin V
  let a := fun i j => if e i < e j then g i j else 0
  have eq (i j : V) : g i j = a i j + a j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [a,h,not_lt.mpr h.le]
    · have := e.injective h
      subst j
      simp [a,diag]
    · simp [a,h,not_lt.mpr h.le,sym j i]
  refine ⟨∑ i, ∑ j, a i j,?_⟩
  calc
    _ = ∑ i, ∑ j, (a i j+a j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => eq i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => a j i)]
omit [DecidableEq V] in
theorem triangle_even (C : Matrix V V ℤ)
    (sym : ∀ i j, C i j = C j i) (diag : ∀ i, C i i = 0) (x : V) :
    Even (∑ y, C x y * (C*C) x y) := by
  simp only [Matrix.mul_apply,mul_sum]
  apply paired (fun y z => C x y * (C x z*C z y))
  · intro y z
    rw [sym z y]
    ring
  · intro y
    rw [diag]
    ring
set_option maxHeartbeats 950000 in
theorem dominated (C : Matrix V V ℤ) (q : ℤ) (u : V)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (hq : 1 ≤ q) (he : Even q)
    (sym : ∀ i j, C i j = C j i) (diag : ∀ i, C i i = 0)
    (bits : ∀ i j, C i j = 0 ∨ C i j = 1) (isol : ∀ i, C u i = 0)
    (off : ∀ i j, i ≠ j → (C*C) i j ≤ 1)
    (x : V) (hx : x ≠ u) (hdeg : q+1 ≤ ∑ y, C x y) :
    ∃ y : V, y ≠ u ∧ (∑ z, C y z) ≤ q ∧ C x y = 1 := by
  by_contra! no
  let d := ∑ y, C x y
  have hsum : (q+1)*d ≤ ∑ y, (C*C) x y := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    unfold d
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    rcases bits x y with z|o
    · rw [z,zero_mul,mul_zero]
    · have hy : y ≠ u := by
        rintro rfl
        rw [sym,isol] at o
        omega
      have hn' : q < ∑ z, C y z := by
        by_contra! h
        exact no y hy h o
      rw [o,mul_one,one_mul]
      omega
  let cap := fun y => 1 - (if y=u then (1:ℤ) else 0) + (if y=x then d-1 else 0)
  have hcap (y : V) : (C*C) x y ≤ cap y := by
    by_cases hy : y=u
    · subst y
      have hzero : (C*C) x u = 0 := by
        rw [Matrix.mul_apply]
        exact sum_eq_zero fun z _ => by rw [sym z u,isol,mul_zero]
      simp [hzero,cap,Ne.symm hx]
    by_cases hyx : y=x
    · subst y
      have heq : (C*C) x x = d := by
        rw [Matrix.mul_apply]
        apply sum_congr rfl
        intro z _
        rw [sym z x]
        rcases bits x z with h|h <;> rw [h] <;> simp
      simp [heq,cap,hx]
    simpa [cap,hy,hyx] using off x y (Ne.symm hyx)
  have ht : ∑ y, cap y = q*(q+1)+d := by
    simp only [cap,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,
      sum_const,card_univ,nsmul_eq_mul,hn]
    ring
  have hclaim : ∑ y, (C*C) x y ≤ q*(q+1)+d := ht ▸ sum_le_sum (fun y _ => hcap y)
  have hd : d = q+1 := by
    change q+1 ≤ d at hdeg
    by_contra! h
    linarith only [hclaim,hsum,mul_lt_mul_of_pos_left
      (by omega : q+1 < d) (by omega : 0 < q)]
  have exactCap (y : V) : (C*C) x y = cap y := by
    by_contra hne
    have hh := sum_lt_sum (s := univ) (fun j _ => hcap j) ⟨y,mem_univ y,lt_of_le_of_ne (hcap y) hne⟩
    rw [ht,hd] at hh
    rw [hd] at hsum
    linarith
  have heq : (∑ y, C x y * (C*C) x y) = d := by
    refine sum_congr rfl fun y _ => ?_
    rw [exactCap y]
    by_cases hu : y=u
    · subst y; rw [sym x u,isol,zero_mul]
    by_cases hxy : y=x
    · subst y; rw [diag,zero_mul]
    simp [cap,hu,hxy]
  have hp := triangle_even C sym diag x
  rw [heq,hd] at hp
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := he
  omega
set_option maxHeartbeats 700000 in
theorem dominate_count (C : Matrix V V ℤ) (q : ℤ) (u : V)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (hq : 1 ≤ q) (he : Even q)
    (sym : ∀ i j, C i j = C j i) (diag : ∀ i, C i i = 0)
    (bits : ∀ i j, C i j = 0 ∨ C i j = 1) (isol : ∀ i, C u i = 0)
    (off : ∀ i j, i ≠ j → (C*C) i j ≤ 1)
    (g : V → ℤ) (gu : g u = 0) (gd : ∀ x, x ≠ u → ∑ y, C x y = q+1-g x) :
    q+1 ≤ ((univ.filter fun y => 0 < g y).card:ℤ) := by
  let S := univ.filter fun y => 0 < g y
  let cost := fun x y => C x y + (if x=y then 1 else 0)
  have cn (x y : V) : 0 ≤ cost x y := by
    unfold cost
    rcases bits x y with z|o <;> split <;> omega
  have bound (x : V) : (1:ℤ) - (if x=u then 1 else 0) ≤ ∑ y ∈ S, cost x y := by
    by_cases hx : x=u
    · rw [if_pos hx,sub_self]
      exact sum_nonneg fun y _ => cn x y
    rw [if_neg hx,sub_zero]
    by_cases hg : 0 < g x
    · have hm : x ∈ S := mem_filter.mpr ⟨mem_univ _,hg⟩
      refine le_trans ?_ (single_le_sum (f := cost x) (fun y _ => cn x y) hm)
      simp [cost,diag]
    obtain ⟨y,hy,hd,hc⟩ := dominated C q u hn hq he sym diag bits isol off x hx
      (by rw [gd x hx]; omega)
    rw [gd y hy] at hd
    have hm : y ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    refine le_trans ?_ (single_le_sum (f := cost x) (fun z _ => cn x z) hm)
    unfold cost
    split <;> omega
  have bound' (y : V) (hy : y ∈ S) : ∑ x, cost x y ≤ q+1 := by
    have hyg : 0 < g y := (mem_filter.mp hy).2
    have hyu : y ≠ u := by rintro rfl; omega
    unfold cost
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
    rw [show ∑ x, C x y = ∑ x, C y x by exact sum_congr rfl fun x _ => sym x y,gd y hyu]
    omega
  have h := sum_le_sum (s := univ) fun x _ => bound x
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hn,sum_ite_eq',if_pos (mem_univ _),
    sum_comm] at h
  have ht := h.trans (sum_le_sum bound')
  rw [sum_const,nsmul_eq_mul] at ht
  change q+1 ≤ (S.card:ℤ)
  by_contra! hno
  linarith only [ht,mul_le_mul_of_nonneg_right (show (S.card:ℤ) ≤ q by omega)
    (show 0 ≤ q+1 by omega)]
omit [DecidableEq V] in
theorem point (g : V → ℤ) (x : V) (q : ℤ)
    (hc : q+1 ≤ ((univ.filter fun y => 0 < g y).card:ℤ)) :
    g x + q ≤ ∑ y, max (g y) 0 := by
  let p := fun y => max (g y) 0 - (if 0 < g y then 1 else 0)
  have hp (y : V) : 0 ≤ p y := by unfold p; split <;> omega
  have hb := single_le_sum (f := p) (fun y _ => hp y) (mem_univ x)
  unfold p at hb
  rw [sum_sub_distrib, ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hb
  split at hb <;> omega
set_option maxHeartbeats 1000000 in
theorem isolate (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (asym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (hq : 1 ≤ q) (he : Even q)
    (hF : (∑ i, f i) ≤ 2*q-4) (hf : ∀ i, -1 ≤ f i)
    (u : V) :
    let J := univ.filter fun y => f y < 0 ∧ A u y = 0
    let d := q+1-f u
    ∀ x, x ≠ u → f x + A u x ≤ 2*d-5+J.card := by
  intro J d
  let C : Matrix V V ℤ := Matrix.of fun i j => if i=u ∨ j=u then 0 else A i j
  let g := fun y => f y + A u y - (if y=u then f u else 0)
  have gu : g u = 0 := by simp [g,diag]
  have gx (x : V) (hx : x ≠ u) : g x = f x + A u x := by simp [g,hx]
  have sym (i j : V) : C i j = C j i := by
    simp only [C,of_apply,asym j i,or_comm]
  have di (i : V) : C i i = 0 := by simp [C,diag]
  have bits (i j : V) : C i j = 0 ∨ C i j = 1 := by
    simp only [C,of_apply]
    split
    · exact Or.inl rfl
    · exact ab i j
  have isol (j : V) : C u j = 0 := by simp [C]
  have ca (i j : V) : 0 ≤ C i j ∧ C i j ≤ A i j := by
    simp only [C,of_apply]
    rcases ab i j with z|o <;> split <;> omega
  have off (i j : V) (h : i ≠ j) : (C*C) i j ≤ 1 := by
    have hh := gram i j
    rw [if_neg h] at hh
    refine le_trans (b := (A*A) i j) ?_ (by linarith only [hh,bb i j])
    rw [mul_apply,mul_apply]
    apply sum_le_sum
    intro k _
    exact mul_le_mul (ca i k).2 (ca k j).2 (ca k j).1 ((ca i k).1.trans (ca i k).2)
  have gd (x : V) (hx : x ≠ u) : ∑ y, C x y = q+1-g x := by
    have eq (y : V) : C x y = A x y - (if y=u then A x u else 0) := by
      by_cases h : y=u <;> simp [C,h,hx]
    simp_rw [eq]
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),deg,gx x hx,asym x u]
    ring
  have hc := dominate_count C q u hn hq he sym di bits isol off g gu gd
  have hJ : (∑ y ∈ univ.filter (fun y => g y < 0), -g y) ≤ (J.card:ℤ) := by
    calc
      _ ≤ ∑ y ∈ J, (1:ℤ) := by
        unfold J
        rw [sum_filter,sum_filter]
        apply sum_le_sum
        intro y _
        by_cases hy : y = u
        · subst y; rw [gu]; split_ifs <;> omega
        rw [gx y hy]
        have := hf y
        rcases ab u y with z|o <;> split_ifs <;> omega
      _ = _ := by simp
  have hg : ∑ y, g y = (∑ y, f y) + d - f u := by
    unfold g
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),deg]
  intro x hx
  have := point g x q hc
  rw [signed g,hg,gx x hx] at this
  unfold d at *
  omega
set_option maxHeartbeats 850000 in
theorem triple (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (asym : ∀ i j, A i j = A j i)
    (J : Finset V) (w : V → ℤ) (hw : ∀ i, 0 ≤ w i) (t : ℤ) (ht : 0 ≤ t)
    (mass : 2*(∑ i, w i) < 3*t) (atom : ∀ x, (∑ i, w i) + 2*w x < 3*t)
    (low : ∀ j ∈ J, t ≤ ∑ y, A j y*w y) :
    (J.card:ℤ) ≤ 2 := by
  let W := ∑ i, w i
  have mult (x : V) : (∑ j ∈ J, A j x) ≤ 2 := by
    let S := J.filter fun j => A x j = 1
    have hs : S ⊆ J := filter_subset _ _
    have hh : ∑ j ∈ J, A j x = (S.card:ℤ) := by
      calc
        _ = ∑ j ∈ J, (if A x j = 1 then 1 else 0 : ℤ) := sum_congr rfl fun j _ => by
          rw [asym j x]
          rcases ab x j with z|z <;> simp [z]
        _ = _ := by rw [← sum_filter];simp [S]
    rw [hh]
    by_contra! hg
    have hc : (S.card:ℤ)*t ≤ W + (S.card-1:ℤ)*w x := by
      have h := spread A B f q ab bb gram x S (fun j hj => (mem_filter.mp hj).2) w hw
      have hl := sum_le_sum (s := S) (fun j hj => low j (hs hj))
      rw [sum_const,nsmul_eq_mul] at hl
      exact hl.trans h
    have hm : w x ≤ W := single_le_sum (f := w) (fun y _ => hw y) (mem_univ x)
    have hx : W + 2*w x < 3*t := atom x
    have := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ S.card by omega)
      (show 0 ≤ t-w x by omega)
    linarith only [hx,this,hc]
  have hl := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,sum_comm] at hl
  have hu : (J.card:ℤ)*t ≤ 2*(∑ i, w i) := by
    refine hl.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (mult x) (hw x)
  by_contra! h
  linarith only [hu,mass,mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ J.card by omega) ht]
set_option maxHeartbeats 1500000 in
theorem second (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (asym : ∀ i j, A i j = A j i)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (hq : 100000 ≤ q) (edges : q*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j)
    (diag : ∀ i, A i i = 0) (he : Even q) (u : V) (hd : 3*(q+1-f u) ≤ q) :
    let J := univ.filter fun y => f y < 0 ∧ A u y = 0
    (J.card:ℤ) ≤ 2 ∧
    ∀ x, x ≠ u → q+4-2*(q+1-f u)+A u x ≤ q+1-f x := by
  intro J
  let H := univ.filter fun y => f y < 0
  let m : ℤ := H.card
  let d := q+1-f u
  let w := fun y => if y=u then 0 else max (f y) 0
  let W := ∑ y, w y
  let N := ∑ i ∈ H, -f i
  have jsub : J ⊆ H := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have hj0 : (J.card:ℤ) ≤ m := by unfold m; exact_mod_cast card_le_card jsub
  have hm : m ≤ N := by
    unfold m N
    rw [show (H.card:ℤ) = ∑ _i ∈ H, (1:ℤ) by simp]
    apply sum_le_sum
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  have ann (i j : V) : 0 ≤ A i j := by rcases ab i j with h|h <;> omega
  have wn (y : V) : 0 ≤ w y := by unfold w; split <;> omega
  have hN : 10*N ≤ q := (mass A B f q hn asym ab bb deg gram hq edges).2.1
  have hF := (budget A B f q hn asym bb deg gram (by omega) edges).1
  have hf := upper A B f q hn asym ab bb deg gram hq edges diag
  have hi := isolate A B f q ab bb gram asym diag deg hn (by omega) he hF hf u
  have hu : 0 < f u := by omega
  have hW : W ≤ q+d-5+N := by
    have eq (i : V) : w i = max (f i) 0 - (if i=u then f u else 0) := by
      by_cases h : i=u
      · subst i; simp [w,max_eq_left hu.le]
      simp [w,h]
    unfold W
    simp_rw [eq]
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),signed]
    change (∑ i, f i) + N - f u ≤ _
    unfold d
    omega
  have hJ : (J.card:ℤ) ≤ 2 := by
    refine triple A B f q ab bb gram asym J w wn (q-1) (by omega) ?_ ?_ ?_
    · change 2*W < _
      unfold d at hW
      omega
    · intro x
      change W + 2*w x < _
      have hx : w x ≤ max 0 (2*d-5+(J.card:ℤ)) := by
        by_cases h : x=u
        · subst x; simp [w]
        have hxx : f x + A u x ≤ 2*d-5+J.card := hi x h
        have := ann u x
        rw [show w x = max (f x) 0 from if_neg h]
        omega
      unfold d at *
      omega
    · intro j hj
      obtain ⟨hjf,huj⟩ := (mem_filter.mp hj).2
      have hs : 0 ≤ ∑ x, B j x := sum_nonneg fun x _ => bb j x
      rw [row A B f q hn deg gram] at hs
      have hneg := mul_le_mul_of_nonneg_left (show f j ≤ -1 by omega) (by omega : 0 ≤ q)
      refine le_trans (b := ∑ x, A j x*f x) (by linarith only [hs,hneg]) ?_
      refine sum_le_sum fun x _ => ?_
      by_cases h : x=u
      · subst x; rw [asym j u,huj,zero_mul,zero_mul]
      rw [show w x = max (f x) 0 from if_neg h]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) (ann j x)
  refine ⟨hJ,?_⟩
  intro x hx
  have : f x + A u x ≤ 2*(q+1-f u)-5+J.card := hi x hx
  omega
open SimpleGraph
omit [Fintype V] [DecidableEq V] in
theorem unique_common_neighbor_of_c4_free {G : SimpleGraph V} (h : (cycleGraph 4).Free G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  let f : Fin 4 → V := ![a, x, b, y]
  have hax' := hax.ne
  have hbx' := hbx.ne
  have hay' := hay.ne
  have hby' := hby.ne
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f]
  apply h
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  have hpattern : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨
      (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 2) := by decide
  intro i j hij
  rcases hpattern i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hax
  · exact hbx
  · exact hay
  · exact hby
  · exact hax.symm
  · exact hbx.symm
  · exact hay.symm
  · exact hby.symm
set_option maxHeartbeats 1200000 in
theorem graph_bounds (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 100000 ≤ q)
    (hn : Fintype.card V = q^2+q+2)
    (hfree : (cycleGraph 4).Free G)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) :
    (∀ i, G.degree i ≤ q+2) ∧
    ((univ.filter fun i => q+1 < G.degree i).card)^2 ≤ 810*q ∧
    10*(∑ i, (q+1-G.degree i)) ≤ 21*q-40 ∧
    (Even q → ∀ u, 3*G.degree u ≤ q →
      ((univ.filter fun y => q+1 < G.degree y ∧ ¬G.Adj u y).card ≤ 2) ∧
      ∀ x, x ≠ u → q+4+(if G.Adj u x then 1 else 0) ≤ G.degree x+2*G.degree u) := by
  let A : Matrix V V ℤ := Matrix.of fun i j => if G.Adj i j then 1 else 0
  let f := fun i => (q:ℤ)+1-G.degree i
  let B : Matrix V V ℤ := Matrix.of fun i j =>
    1 + (if i=j then (q:ℤ)-f i else 0) - (A*A) i j
  have asym (i j : V) : A i j = A j i := by simp only [A,of_apply,G.adj_comm]
  have ab (i j : V) : A i j = 0 ∨ A i j = 1 := by
    simp only [A,of_apply]
    split <;> simp
  have diag (i : V) : A i i = 0 := by simp [A]
  have deg' (i : V) : (∑ j, A i j) = (G.degree i : ℤ) := by
    simp only [A,of_apply,← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  have bb (i j : V) : 0 ≤ B i j := by
    simp only [B,of_apply,sub_nonneg]
    by_cases he : i=j
    · subst j
      rw [if_pos rfl,mul_apply]
      have eq : ∑ k, A i k*A k i = ∑ k, A i k := by
        refine sum_congr rfl fun k _ => ?_
        rw [asym k i]
        rcases ab i k with h|h <;> rw [h] <;> simp
      rw [eq,deg']
      unfold f
      omega
    · rw [if_neg he,add_zero,mul_apply]
      let S := univ.filter fun k => G.Adj i k ∧ G.Adj j k
      have hs : S.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨_,hx1,hx2⟩ := mem_filter.mp hx
        obtain ⟨_,hy1,hy2⟩ := mem_filter.mp hy
        exact unique_common_neighbor_of_c4_free hfree he hx1 hx2 hy1 hy2
      have eq : ∑ k, A i k * A k j = (S.card:ℤ) := by
        calc
          _ = ∑ k, (if G.Adj i k ∧ G.Adj j k then (1:ℤ) else 0) := by
            refine sum_congr rfl fun k _ => ?_
            rw [asym k j]
            by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj j k <;> simp [A,h1,h2]
          _ = _ := by rw [← sum_filter]; simp [S]
      rw [eq]
      exact_mod_cast hs
  have hd (i : V) : ∑ j, A i j = (q:ℤ)+1-f i := by rw [deg']; unfold f; omega
  have hg (i j : V) : (A*A) i j + B i j = 1 + if i=j then (q:ℤ)-f i else 0 := by
    simp only [B,of_apply]
    ring
  have hs : (q:ℤ)*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j := by
    simp_rw [deg']
    rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges]
    exact_mod_cast hedge
  have hn' : (Fintype.card V:ℤ) = (q:ℤ)^2+q+2 := by exact_mod_cast hn
  have hq' : (100000:ℤ) ≤ q := by exact_mod_cast hq
  have hf := upper A B f q hn' asym ab bb hd hg hq' hs diag
  obtain ⟨hneg,_,hpos⟩ := mass A B f q hn' asym ab bb hd hg hq' hs
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · have := hf i
    unfold f at this
    omega
  · have eq : (∑ i ∈ univ.filter (fun i => f i < 0), -f i) =
        ((univ.filter fun i => q+1 < G.degree i).card:ℤ) := by
      rw [show (univ.filter fun i => f i < 0) = (univ.filter fun i => q+1 < G.degree i) by
        ext i; simp only [mem_filter,mem_univ,true_and,f]; omega]
      rw [← show (∑ _i ∈ univ.filter (fun i => q+1 < G.degree i), (1:ℤ)) =
          ((univ.filter fun i => q+1 < G.degree i).card:ℤ) by simp]
      refine sum_congr rfl fun i hi => ?_
      have := hf i
      have h := (mem_filter.mp hi).2
      unfold f at *
      omega
    rw [eq] at hneg
    exact_mod_cast hneg
  · have eq (i : V) : max (f i) 0 = ((q+1-G.degree i : ℕ):ℤ) := by unfold f; omega
    simp_rw [eq] at hpos
    rw [← Nat.cast_sum] at hpos
    omega
  · intro he u hu
    have he' : Even (q:ℤ) := by
      obtain ⟨l,hl⟩ := he
      exact ⟨l, by exact_mod_cast hl⟩
    have hd' : 3*((q:ℤ)+1-f u) ≤ q := by unfold f; omega
    obtain ⟨hJ,hg'⟩ := second A B f q hn' asym ab bb hd hg hq' hs diag he' u hd'
    constructor
    · have eq : (univ.filter fun y => f y < 0 ∧ A u y = 0) =
          (univ.filter fun y => q+1 < G.degree y ∧ ¬G.Adj u y) := by
        ext y
        by_cases h : G.Adj u y <;> simp [A,f,h]
        omega
      rw [eq] at hJ
      omega
    · intro x hx
      have ht := hg' x hx
      by_cases h : G.Adj u x <;> simp [A,f,h] at ht ⊢ <;> omega
end CriticalDegrees
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/b39f33cfde49057e7a85 (via LTS Wiki)
open Finset
namespace PencilCompletion
variable {V : Type*} [DecidableEq V]
structure Patch (q : ℕ) (D : Finset V) (L : V → Finset V) : Prop where
  size : ∀ i ∈ D, (L i).card = q+1
  meet : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (L i ∩ L j).card = 1
  symm : ∀ i ∈ D, ∀ j ∈ D, i ∈ L j ↔ j ∈ L i
structure Witness (D : Finset V) (L : V → Finset V) (x b : V) : Prop where
  old : x ∈ D
  fresh : b ∉ D
  inc : b ∈ L x
  rest : ∀ a ∈ L x, a ≠ b → a ∈ D
variable {q : ℕ} {D : Finset V} {L : V → Finset V} {x b : V}
omit [DecidableEq V] in
theorem only {S : Finset V} {a y : V} (hc : S.card = 1) (ha : a ∈ S) (hy : y ∈ S) :
    a = y := card_le_one.mp hc.le a ha y hy
theorem Witness.count (w : Witness D L x b) (p : Patch q D L) :
    (L x ∩ D).card = q := by
  have he : L x ∩ D = (L x).erase b := by
    ext a
    rw [mem_inter,mem_erase]
    exact ⟨fun h => ⟨fun e => w.fresh (e ▸ h.2),h.1⟩,
      fun h => ⟨h.2,w.rest a h.2 h.1⟩⟩
  rw [he,card_erase_of_mem w.inc,p.size x w.old]
  omega
theorem Patch.through (p : Patch q D L) (hx : x ∈ D) {j : V} (hj : j ∈ L x ∩ D) :
    x ∈ L j :=
  (p.symm x hx j (mem_inter.mp hj).2).mpr (mem_inter.mp hj).1
theorem Patch.avoid (p : Patch q D L) (hx : x ∈ D) {j k y : V}
    (hj : j ∈ L x ∩ D) (hk : k ∈ L x ∩ D) (hjk : j ≠ k)
    (hy : y ∈ L j) (hz : y ∈ L k) : y = x :=
  only (p.meet j (mem_inter.mp hj).2 k (mem_inter.mp hk).2 hjk)
    (mem_inter.mpr ⟨hy,hz⟩) (mem_inter.mpr ⟨p.through hx hj,p.through hx hk⟩)
variable [Fintype V]
def fill (D : Finset V) (L : V → Finset V) (x : V) : Finset V :=
  ((L x ∩ D).biUnion fun j => (L j).erase x)ᶜ
theorem mem_fill {y : V} : y ∈ fill D L x ↔
    ∀ j ∈ L x ∩ D, y ∈ L j → y = x := by
  simp only [fill,mem_compl,mem_biUnion,mem_erase]
  constructor
  · intro h j hj hy
    by_contra hn
    exact h ⟨j,hj,hn,hy⟩
  · rintro h ⟨j,hj,hn,hy⟩
    exact hn (h j hj hy)
theorem fill_size (p : Patch q D L) (w : Witness D L x b)
    (hn : Fintype.card V = q^2+q+1) : (fill D L x).card = q+1 := by
  have hd : (↑(L x ∩ D) : Set V).PairwiseDisjoint (fun j => (L j).erase x) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hy hz
    exact (mem_erase.mp hy).1 (p.avoid w.old hi hj hij
      (mem_erase.mp hy).2 (mem_erase.mp hz).2)
  have he (i : V) (hi : i ∈ L x ∩ D) : ((L i).erase x).card = q := by
    rw [card_erase_of_mem (p.through w.old hi),p.size i (mem_inter.mp hi).2]
    omega
  rw [fill, card_compl,card_biUnion hd,hn,sum_congr rfl he,sum_const,nsmul_eq_mul,w.count p,Nat.cast_id,pow_two]
  omega
theorem forced (p : Patch q D L) (w : Witness D L x b)
    (hn : Fintype.card V = q^2+q+1) {K : Finset V} (hs : K.card = q+1)
    (hx : x ∈ K) (hc : ∀ j ∈ L x ∩ D, (K ∩ L j).card = 1) :
    K = fill D L x := by
  apply eq_of_subset_of_card_le _ (by rw [hs,fill_size p w hn])
  intro y hy
  refine mem_fill.mpr fun j hj hjy => ?_
  exact only (hc j hj) (mem_inter.mpr ⟨hy,hjy⟩)
    (mem_inter.mpr ⟨hx,p.through w.old hj⟩)
theorem meet_gap (p : Patch q D L) (w : Witness D L x b)
    {K : Finset V} (hk : K.card = q+1) (hx : x ∉ K)
    (hit : ∀ j ∈ L x ∩ D, (K ∩ L j).card = 1) :
    (K ∩ fill D L x).card = 1 := by
  have hd : (↑(L x ∩ D) : Set V).PairwiseDisjoint (fun j => K ∩ L j) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hy hz
    have e := p.avoid w.old hi hj hij (mem_inter.mp hy).2 (mem_inter.mp hz).2
    exact hx (e ▸ (mem_inter.mp hy).1)
  have he : K \ fill D L x = (L x ∩ D).biUnion (fun j => K ∩ L j) := by
    ext y
    rw [mem_sdiff,mem_biUnion]
    constructor
    · rintro ⟨hy,h⟩
      by_contra hn
      apply h
      exact mem_fill.mpr fun j hj hji => False.elim (hn ⟨j,hj,mem_inter.mpr ⟨hy,hji⟩⟩)
    · rintro ⟨j,hj,h⟩
      obtain ⟨hy,hji⟩ := mem_inter.mp h
      refine ⟨hy,fun h' => ?_⟩
      exact hx ((mem_fill.mp h' j hj hji) ▸ hy)
  have h := card_sdiff_add_card_inter K (fill D L x)
  rw [he,card_biUnion hd,sum_congr rfl hit,sum_const,nsmul_eq_mul,Nat.cast_id,
    mul_one,w.count p,hk] at h
  omega
theorem fill_meet (p : Patch q D L) (w : Witness D L x b)
    {a : V} (ha : a ∈ D) : (L a ∩ fill D L x).card = 1 := by
  by_cases hx : x ∈ L a
  · have hi : a ∈ L x ∩ D := mem_inter.mpr ⟨(p.symm x w.old a ha).mp hx,ha⟩
    have eq : L a ∩ fill D L x = {x} := by
      ext y
      rw [mem_singleton,mem_inter]
      exact ⟨fun h => mem_fill.mp h.2 a hi h.1, fun e => e.symm ▸ And.intro hx (mem_fill.mpr fun _ _ _ => rfl)⟩
    rw [eq,card_singleton]
  refine meet_gap p w (p.size a ha) hx ?_
  intro j hj
  exact p.meet a ha j (mem_inter.mp hj).2 (fun e => hx (e.symm ▸ p.through w.old hj))
omit [Fintype V] in
theorem misses (w : Witness D L x b) {K : Finset V} (h : (L x ∩ K).card = 1) :
    b ∈ K ↔ ∀ a ∈ L x ∩ D, a ∉ K := by
  constructor
  · intro hb a ha hk
    obtain ⟨hl,hd⟩ := mem_inter.mp ha
    have e := only h (mem_inter.mpr ⟨hl,hk⟩) (mem_inter.mpr ⟨w.inc,hb⟩)
    exact w.fresh (e ▸ hd)
  · intro hn
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (L x ∩ K).card)
    obtain ⟨hl,hk⟩ := mem_inter.mp ha
    by_cases he : a=b
    · exact he ▸ hk
    exact False.elim (hn a (mem_inter.mpr ⟨hl,w.rest a hl he⟩) hk)
theorem fill_old (p : Patch q D L) (w : Witness D L x b)
    {a : V} (ha : a ∈ D) : a ∈ fill D L x ↔ b ∈ L a := by
  by_cases he : a=x
  · subst a; exact iff_of_true (mem_fill.mpr fun _ _ _ => rfl) w.inc
  rw [mem_fill,misses w (p.meet x w.old a ha (Ne.symm he))]
  constructor
  · intro h j hj hj'
    exact he (h j hj ((p.symm j (mem_inter.mp hj).2 a ha).mp hj'))
  · intro h j hj hj'
    exact False.elim (h j hj ((p.symm j (mem_inter.mp hj).2 a ha).mpr hj'))
theorem fill_symm (p : Patch q D L) (w : Witness D L x b)
    {c y : V} (v : Witness D L y c) : c ∈ fill D L x ↔ b ∈ fill D L y := by
  have hne : c ≠ x := fun h => v.fresh (h.symm ▸ w.old)
  rw [mem_fill,misses w (fill_meet p v w.old)]
  constructor
  · intro h j hj hj'
    exact hne (h j hj ((fill_old p v (mem_inter.mp hj).2).mp hj'))
  · intro h j hj hj'
    exact False.elim (h j hj ((fill_old p v (mem_inter.mp hj).2).mpr hj'))
theorem fill_pair (p : Patch q D L) (hn : Fintype.card V = q^2+q+1)
    (w : Witness D L x b) {c y : V} (v : Witness D L y c) (hne : b ≠ c) :
    (fill D L x ∩ fill D L y).card = 1 := by
  have hy : y ∉ fill D L x := by
    intro h
    exact w.fresh (v.rest b ((fill_old p w v.old).mp h) hne)
  refine meet_gap p v (fill_size p w hn) hy ?_
  intro j hj
  rw [inter_comm]
  exact fill_meet p w (mem_inter.mp hj).2
theorem enlarge (p : Patch q D L) (hn : Fintype.card V = q^2+q+1)
    (E : Finset V) (M : V → Finset V)
    (old : ∀ i ∈ D, M i = L i)
    (new : ∀ b ∈ E, b ∉ D → ∃ x, Witness D L x b ∧ M b = fill D L x) :
    Patch q E M := by
  constructor
  · intro i hi
    by_cases h : i ∈ D
    · rw [old i h,p.size i h]
    obtain ⟨x,w,hx⟩ := new i hi h
    rw [hx,fill_size p w hn]
  · intro i hi j hj hij
    by_cases h : i ∈ D
    · rw [old i h]
      by_cases h' : j ∈ D
      · rw [old j h',p.meet i h j h' hij]
      obtain ⟨x,w,hx⟩ := new j hj h'
      rw [hx,fill_meet p w h]
    obtain ⟨x,w,hx⟩ := new i hi h
    rw [hx]
    by_cases h' : j ∈ D
    · rw [old j h',inter_comm,fill_meet p w h']
    obtain ⟨y,v,hy⟩ := new j hj h'
    rw [hy,fill_pair p hn w v hij]
  · intro i hi j hj
    by_cases h : i ∈ D
    · rw [old i h]
      by_cases h' : j ∈ D
      · rw [old j h',p.symm i h j h']
      obtain ⟨x,w,hx⟩ := new j hj h'
      rw [hx,fill_old p w h]
    obtain ⟨x,w,hx⟩ := new i hi h
    rw [hx]
    by_cases h' : j ∈ D
    · rw [old j h',fill_old p w h']
    obtain ⟨y,v,hy⟩ := new j hj h'
    rw [hy,fill_symm p v w]
theorem complete (p : Patch q D L) (hn : Fintype.card V = q^2+q+1)
    (wit : ∀ b, b ∉ D → ∃ x, Witness D L x b) :
    ∃ M, Patch q univ M ∧ (∀ i ∈ D, M i = L i) ∧
      ∀ b, b ∉ D → ∃ x, Witness D L x b ∧ M b = fill D L x := by
  classical
  let M := fun i => if h : i ∈ D then L i else fill D L (wit i h).choose
  have old (i : V) (h : i ∈ D) : M i = L i := dif_pos h
  have new (i : V) (h : i ∉ D) : ∃ x, Witness D L x i ∧ M i = fill D L x :=
    ⟨_,(wit i h).choose_spec,dif_neg h⟩
  exact ⟨M,enlarge p hn _ M old (fun b _ => new b),old,new⟩
theorem exists_witness (F : V → Finset V) (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (old : ∀ i ∈ D, ∀ j, j ≠ i → (j ∈ L i ↔ j ∈ F i))
    (hb : b ∉ D) (hd : 2*(Dᶜ).card < (F b).card) :
    ∃ x, Witness D L x b := by
  by_contra no
  let E := (Dᶜ).erase b
  let U := fun c => F b ∩ F c
  have sub : F b ∩ D ⊆ E.biUnion U := by
    intro x hx
    obtain ⟨hxb,hxD⟩ := mem_inter.mp hx
    have ne : b ≠ x := fun e => hb (e.symm ▸ hxD)
    have hl := (old x hxD b ne).mpr ((sym x b).mp hxb)
    by_contra hn
    apply no
    refine ⟨x,hxD,hb,hl,?_⟩
    intro a ha hab
    by_contra had
    have ha' : a ∈ F x := (old x hxD a (fun e => had (e.symm ▸ hxD))).mp ha
    exact hn (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hab,mem_compl.mpr had⟩,
      mem_inter.mpr ⟨hxb,(sym a x).mp ha'⟩⟩)
  have h1 : (F b ∩ D).card ≤ (Dᶜ).card := by
    calc
      _ ≤ ∑ c ∈ E, (U c).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _c ∈ E, 1 := sum_le_sum fun c hc => thin b c (Ne.symm (mem_erase.mp hc).1)
      _ = E.card := by simp
      _ ≤ _ := card_le_card (erase_subset ..)
  have h2 : (F b \ D).card ≤ (Dᶜ).card :=
    card_le_card fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have := card_sdiff_add_card_inter (F b) D
  omega
theorem graph_completion (p : Patch q D L) (hn : Fintype.card V = q^2+q+1)
    (F : V → Finset V) (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (diag : ∀ i, i ∉ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (old : ∀ i ∈ D, ∀ j, j ≠ i → (j ∈ L i ↔ j ∈ F i))
    (hd : ∀ b, b ∉ D → 2*(Dᶜ).card < (F b).card) :
    ∃ M, Patch q univ M ∧ ∀ i, F i ⊆ M i := by
  obtain ⟨M,mp,hold,hnew⟩ := complete p hn (fun b hb => exists_witness F sym thin old hb (hd b hb))
  refine ⟨M,mp,?_⟩
  have known (i : V) (hi : i ∈ D) (a : V) (hne : a ≠ i) :
      a ∈ M i ↔ a ∈ F i := by rw [hold i hi]; exact old i hi a hne
  have ms (a b : V) : a ∈ M b ↔ b ∈ M a := mp.symm a (mem_univ _) b (mem_univ _)
  intro b c hcb
  have hne : c ≠ b := fun e => diag b (e ▸ hcb)
  by_cases hb : b ∈ D
  · exact (known b hb c hne).mpr hcb
  by_cases hc : c ∈ D
  · exact (ms c b).mpr ((known c hc b (Ne.symm hne)).mpr ((sym c b).mp hcb))
  obtain ⟨x,w,_⟩ := hnew b hb
  have hnxc : x ≠ c := fun e => hc (e ▸ w.old)
  have hnx : b ≠ x := fun e => hb (e.symm ▸ w.old)
  have hcx : c ∉ L x := fun h => hc (w.rest c h hne)
  have hmeet : (L x ∩ M c).card = 1 := by
    rw [← hold x w.old]
    exact mp.meet x (mem_univ _) c (mem_univ _) hnxc
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (L x ∩ M c).card)
  obtain ⟨hax,hac⟩ := mem_inter.mp ha
  by_cases he : a=b
  · subst a; exact (ms c b).mpr hac
  have had := w.rest a hax he
  have hna : a ≠ x := by
    intro e
    subst a
    have h := (ms x c).mp hac
    exact hcx (hold x w.old ▸ h)
  have hca : c ≠ a := fun e => hc (e.symm ▸ had)
  have hbx : b ∈ F x := (old x w.old b hnx).mp w.inc
  have hax' : a ∈ F x := (old x w.old a hna).mp hax
  have hac' : a ∈ F c := (sym c a).mp ((known a had c hca).mp ((ms a c).mp hac))
  exact False.elim (he (card_le_one.mp (thin x c hnxc) a (mem_inter.mpr ⟨hax',hac'⟩)
    b (mem_inter.mpr ⟨hbx,(sym c b).mp hcb⟩)))
end PencilCompletion
open Finset PencilCompletion
namespace NearPlane
variable {V : Type*} [Fintype V] [DecidableEq V]
def df (q : ℕ) (F : V → Finset V) (x : V) := q+1-(F x).card
def cost (q : ℕ) (F : V → Finset V) (x : V) := ∑ i ∈ F x, df q F i
structure Setup (q : ℕ) (F : V → Finset V) : Prop where
  order : Fintype.card V = q^2+q+1
  large : 100000 ≤ q
  even : Even q
  sym : ∀ i j, i ∈ F j ↔ j ∈ F i
  diag : ∀ i, i ∉ F i
  thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1
  cap : ∀ i, (F i).card ≤ q+1
  loss : 4 * ((∑ i, df q F i)+16) ≤ 5*q
def gap (F : V → Finset V) (x : V) :=
  univ.filter fun y => y ≠ x ∧ Disjoint (F x) (F y)
def low (q : ℕ) (F : V → Finset V) := univ.filter fun i => (F i).card ≤ q
def typical (q : ℕ) (F : V → Finset V) :=
  univ.filter fun i => (F i).card = q+1 ∧ cost q F i = 1
def good (q : ℕ) (F : V → Finset V) :=
  univ.filter fun i => (F i).card = q+1 ∧ 4*(F i ∩ low q F).card < q
variable {q : ℕ} {F : V → Finset V} {x : V}
theorem even_inside (S : Finset V) (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (diag : ∀ i ∈ S, i ∉ F i) : Even (∑ y ∈ S, (S ∩ F y).card) := by
  let e := Fintype.equivFin V
  let a := fun i j => if e i < e j ∧ j ∈ F i then (1 : ℕ) else 0
  have hr (i : V) (hi : i ∈ S) : (S ∩ F i).card = ∑ j ∈ S, (a i j + a j i) := by
    have h : S ∩ F i = S.filter fun j => j ∈ F i := by ext; simp
    rw [h,card_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [a,h,not_lt.mpr h.le]
    · have := e.injective h
      subst j
      simp [a,diag i hi]
    · simp [a,h,not_lt.mpr h.le,sym i j]
  refine ⟨∑ i ∈ S, ∑ j ∈ S, a i j,?_⟩
  rw [sum_congr rfl hr]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i)]
theorem gap_count (h : Setup q F) (hx : (F x).card = q+1) :
    (gap F x).card = cost q F x := by
  let U := fun j => (F j).erase x
  have hd : (↑(F x) : Set V).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (mem_erase.mp hy).1 (card_le_one.mp (h.thin i j hij)
      y (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2⟩)
      x (mem_inter.mpr ⟨(h.sym i x).mp hi,(h.sym j x).mp hj⟩))
  have he (i : V) (hi : i ∈ F x) : (U i).card + df q F i = q := by
    have hx' := (h.sym i x).mp hi
    have := card_pos.mpr ⟨x,hx'⟩
    have := h.cap i
    rw [show U i = (F i).erase x from rfl,card_erase_of_mem hx',df]
    omega
  have eq : ((F x).biUnion U)ᶜ = insert x (gap F x) := by
    ext y
    simp only [mem_compl,mem_biUnion,U,mem_erase,mem_insert,gap,mem_filter,
      mem_univ,true_and,disjoint_left]
    by_cases e : y=x
    · simp [e]
    simp only [e,ne_eq,not_false_eq_true,true_and,false_or]
    constructor
    · intro ha j hj hy
      exact ha ⟨j,hj,(h.sym j y).mp hy⟩
    · rintro ha ⟨j,hj,hy⟩
      exact ha hj ((h.sym y j).mp hy)
  have hs := sum_congr rfl he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,hx,add_mul,one_mul] at hs
  have hc := congrArg Finset.card eq
  have hn : x ∉ gap F x := by simp [gap]
  rw [card_insert_of_notMem hn,card_compl,h.order,card_biUnion hd,pow_two] at hc
  unfold cost
  omega
theorem odd_has_gap (S : Finset V) (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (diag : ∀ i ∈ S, i ∉ F i) (he : Even q) (hs : S.card = q+1)
    (cap : ∀ i ∈ S, (S ∩ F i).card ≤ 1) :
    ∃ i ∈ S, Disjoint S (F i) := by
  by_contra no
  have hr (i : V) (hi : i ∈ S) : (S ∩ F i).card = 1 := by
    have hh := cap i hi
    have hn : 0 < (S ∩ F i).card := by
      by_contra h
      apply no
      exact ⟨i,hi,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
    omega
  obtain ⟨k,hk⟩ := even_inside S sym diag
  rw [sum_congr rfl hr,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hs] at hk
  obtain ⟨m,hm⟩ := he
  omega
theorem has_gap (h : Setup q F) (hx : (F x).card = q+1) :
    ∃ y ∈ F x, y ∈ gap F x := by
  have ne (i : V) (hi : i ∈ F x) : x ≠ i := fun e => h.diag x (e.symm ▸ hi)
  obtain ⟨i,hi,hg⟩ := odd_has_gap (F x) h.sym (fun i _ => h.diag i) h.even hx
    (fun i hi => h.thin x i (ne i hi))
  exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _, Ne.symm (ne i hi),hg⟩⟩
theorem swap (h : Setup q F) (S : Finset V) (f : V → ℕ) :
    (∑ i ∈ S, ∑ j ∈ F i, f j) = ∑ j, (F j ∩ S).card * f j := by
  have he (i : V) (_ : i ∈ S) :
      (∑ j ∈ F i, f j) = ∑ j, if i ∈ F j then f j else 0 := by
    rw [← sum_filter]
    have eq : univ.filter (fun j => i ∈ F j) = F i := by
      ext j; simp only [mem_filter,mem_univ,true_and,h.sym i j]
    rw [eq]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have eq : S.filter (fun i => i ∈ F j) = F j ∩ S := by ext; simp [and_comm]
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id]
theorem count_low (q : ℕ) (F : V → Finset V) (S : Finset V) :
    (S ∩ low q F).card ≤ ∑ i ∈ S, df q F i := by
  have eq : S ∩ low q F = S.filter fun i => (F i).card ≤ q := by ext; simp [low]
  rw [eq,card_filter]
  apply sum_le_sum
  intro i _
  unfold df
  split <;> omega
theorem typical_bound (h : Setup q F) (S : Finset V) :
    2*S.card ≤ (S ∩ typical q F).card + 2*(S ∩ low q F).card + ∑ i ∈ S, cost q F i := by
  have eq (A : Finset V) : S ∩ A = S.filter fun i => i ∈ A := by ext; simp
  rw [eq,eq (low q F),card_filter,card_filter,Finset.mul_sum,← sum_add_distrib,
    ← sum_add_distrib,show 2*S.card = ∑ _i ∈ S, 2 by simp [mul_comm]]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ low q F
  · rw [if_pos hi]
    omega
  have hc := h.cap i
  have hdeg : (F i).card = q+1 := by simp [low] at hi; omega
  obtain ⟨y,_,hy⟩ := has_gap h hdeg
  have hp : 0 < (gap F i).card := card_pos.mpr ⟨y,hy⟩
  rw [gap_count h hdeg] at hp
  by_cases he : cost q F i = 1
  · rw [if_pos (show i ∈ typical q F from mem_filter.mpr ⟨mem_univ _,hdeg,he⟩)]
    omega
  omega
theorem many (h : Setup q F) (hx : x ∈ good q F) :
    q < 4*(F x ∩ typical q F).card := by
  obtain ⟨_,hd,ht⟩ := mem_filter.mp hx
  have h1 :
      (∑ y ∈ F x, cost q F y) ≤ (∑ i, df q F i) + (F x).card * df q F x := by
    unfold cost
    rw [swap h]
    calc
      _ ≤ ∑ i, (df q F i + if i=x then (F x).card * df q F x else 0) := by
        refine sum_le_sum fun i _ => ?_
        by_cases e : i=x
        · subst i
          simp
        rw [if_neg e,add_zero]
        exact (Nat.mul_le_mul_right _ (h.thin i x e)).trans_eq (one_mul _)
      _ = _ := by simp [sum_add_distrib]
  have h2 := typical_bound h (F x)
  rw [show df q F x = 0 by simp [df,hd],mul_zero] at h1
  have := h.loss
  omega
theorem typical_good (h : Setup q F) (hx : x ∈ typical q F) : x ∈ good q F := by
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hx
  have hl : (F x ∩ low q F).card ≤ cost q F x := count_low q F (F x)
  have := h.large
  exact mem_filter.mpr ⟨mem_univ _,hd,by omega⟩
theorem transfer (h : Setup q F) {y z t : V} (hy : y ∈ typical q F)
    (ht : t ∈ gap F y) (hz : (F z).card = q+1)
    (hyx : y ∈ F x) (hxz : Disjoint (F x) (F z)) : t ∈ F z := by
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hy
  have hg := (gap_count h hd).trans hc
  have hn := disjoint_left.mp hxz hyx
  have hxy := (h.sym y x).mp hyx
  by_contra no
  have sub : F z ⊆ ((F y).erase x).biUnion fun k => F z ∩ F k := by
    intro a ha
    have he : a ≠ y := fun e => hn (e ▸ ha)
    have hm : ¬ Disjoint (F y) (F a) := by
      intro dis
      have eq := only hg (mem_filter.mpr ⟨mem_univ _,he,dis⟩) ht
      exact no (eq ▸ ha)
    obtain ⟨k,hk,hka⟩ := not_disjoint_iff.mp hm
    have hne : k ≠ x := fun e => disjoint_left.mp hxz
      ((h.sym k a).mp hka |> fun r => e ▸ r) ha
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨hne,hk⟩,mem_inter.mpr ⟨ha,(h.sym k a).mp hka⟩⟩
  have hlt : (F z).card ≤ q := by
    calc
      _ ≤ ∑ k ∈ (F y).erase x, (F z ∩ F k).card :=
        (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _k ∈ (F y).erase x, 1 := by
        apply sum_le_sum
        intro k hk
        apply h.thin
        intro e
        exact hn (e.symm ▸ (h.sym k y).mp (mem_erase.mp hk).2)
      _ = q := by simp [card_erase_of_mem hxy,hd]
  omega
theorem gap_low (h : Setup q F) {t : V} (hx : x ∈ typical q F)
    (htx : t ∈ F x) (ht : t ∈ gap F x) : t ∈ low q F := by
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hx
  have hg := (gap_count h hd).trans hc
  have h1 := many h (typical_good h hx)
  have h2 := h.large
  have hn : ∃ z ∈ F x ∩ typical q F, z ≠ t := by
    by_contra no
    have hsub : F x ∩ typical q F ⊆ {t} := fun z hz =>
      mem_singleton.mpr (by by_contra ne; exact no ⟨z,hz,ne⟩)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨z,hz,hzt⟩ := hn
  obtain ⟨hzx,hz'⟩ := mem_inter.mp hz
  obtain ⟨w,hwz,hw⟩ := has_gap h (mem_filter.mp hz').2.1
  by_contra no
  have := h.cap t
  have hreg : (F t).card = q+1 := by simp [low] at no; omega
  have hwt := transfer h hz' hw hreg hzx (mem_filter.mp ht).2.2
  have he := card_le_one.mp (h.thin z t hzt) w (mem_inter.mpr ⟨hwz,hwt⟩)
    x (mem_inter.mpr ⟨(h.sym z x).mp hzx,(h.sym t x).mp htx⟩)
  subst w
  obtain ⟨_,hxz,hdis⟩ := mem_filter.mp hw
  exact hzt (only hg (mem_filter.mpr ⟨mem_univ _,Ne.symm hxz,hdis.symm⟩) ht)
theorem good_patch (h : Setup q F) : Patch q (good q F) F := by
  refine ⟨fun i hi => (mem_filter.mp hi).2.1,?_,fun i _ j _ => h.sym i j⟩
  intro x hx z hz hxz
  obtain ⟨_,hd,ht⟩ := mem_filter.mp hx
  obtain ⟨_,he,hu⟩ := mem_filter.mp hz
  have hc := h.thin x z hxz
  by_contra hn
  have dis : Disjoint (F x) (F z) := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  have hsub : F x ∩ typical q F ⊆ (F z ∩ low q F).biUnion (fun t => F x ∩ F t) := by
    intro y hy
    obtain ⟨hyx,hy'⟩ := mem_inter.mp hy
    obtain ⟨t,hty,hg⟩ := has_gap h (mem_filter.mp hy').2.1
    exact mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨transfer h hy' hg he hyx dis,gap_low h hy' hty hg⟩,
      mem_inter.mpr ⟨hyx,(h.sym t y).mp hty⟩⟩
  have hh : (F x ∩ typical q F).card ≤ (F z ∩ low q F).card := by
    calc
      _ ≤ ∑ t ∈ F z ∩ low q F, (F x ∩ F t).card :=
        (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _t ∈ F z ∩ low q F, 1 := by
        apply sum_le_sum
        intro t ht
        have hh := (mem_filter.mp (mem_inter.mp ht).2).2
        apply h.thin
        intro e; subst t; omega
      _ = _ := by simp
  have := many h hx
  omega
theorem typical_low (h : Setup q F) (hx : x ∈ typical q F) :
    ∃ b ∈ F x, b ∈ low q F ∧ (F b).card = q ∧ Disjoint (F x) (F b) ∧
      ∀ j ∈ F x, j ∈ low q F → j = b := by
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hx
  obtain ⟨b,hb,hg⟩ := has_gap h hd
  have hl := gap_low h hx hb hg
  have hq := (mem_filter.mp hl).2
  have hle : df q F b ≤ cost q F x := single_le_sum (f := df q F) (fun _ _ => Nat.zero_le _) hb
  have ht : (F x ∩ low q F).card ≤ cost q F x := count_low q F (F x)
  unfold df at hle
  refine ⟨b,hb,hl,by omega,(mem_filter.mp hg).2.2,fun j hj hj' => ?_⟩
  exact card_le_one.mp (ht.trans hc.le) j (mem_inter.mpr ⟨hj,hj'⟩) b (mem_inter.mpr ⟨hb,hl⟩)
def bad (q : ℕ) (F : V → Finset V) :=
  univ.filter fun i => (F i).card = q+1 ∧ q ≤ 4*(F i ∩ low q F).card
theorem few_bad (h : Setup q F) : (bad q F).card ≤ 5 := by
  by_contra hn
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (by omega : 6 ≤ (bad q F).card)
  have hh : 6*q ≤ 4*(∑ i ∈ S, (F i ∩ low q F).card) := by
    rw [mul_sum,show 6*q = ∑ _i ∈ S, q by simp [hc]]
    exact sum_le_sum fun i hi => (mem_filter.mp (hS hi)).2.2
  have union_loss (L S : Finset V) :
      (∑ i ∈ S, (F i ∩ L).card) ≤ (S.biUnion (fun i => F i ∩ L)).card + S.card^2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let U := S.biUnion fun j => F j ∩ L
      have hsub : (F i ∩ L) ∩ U ⊆ S.biUnion fun j => F i ∩ F j := by
        intro y hy
        obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
        obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hy2
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨(mem_inter.mp hy1).1,(mem_inter.mp hyj).1⟩⟩
      have ha : ((F i ∩ L) ∩ U).card ≤ S.card := by
        calc
          _ ≤ ∑ j ∈ S, (F i ∩ F j).card := (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _j ∈ S, 1 := sum_le_sum fun j hj => h.thin i j (fun e => hi (e.symm ▸ hj))
          _ = _ := by simp
      have hu := card_union_add_card_inter (F i ∩ L) U
      rw [sum_insert hi,card_insert_of_notMem hi,biUnion_insert,add_sq]
      unfold U at hu ha
      omega
  have hu := union_loss (low q F) S
  have hsub : S.biUnion (fun i => F i ∩ low q F) ⊆ low q F := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hi).2
  have hs := card_le_card hsub
  have hl := count_low q F univ
  rw [univ_inter] at hl
  rw [hc] at hu
  have := h.loss
  have := h.large
  omega
def clean (q : ℕ) (F : V → Finset V) :=
  typical q F \ (bad q F).biUnion F
def covered (q : ℕ) (F : V → Finset V) :=
  low q F ∩ (clean q F).biUnion F
theorem many_clean (h : Setup q F) : 75*q^2 ≤ 100*(clean q F).card := by
  have ht := typical_bound h univ
  rw [univ_inter,univ_inter,card_univ,h.order] at ht
  have hl := count_low q F univ
  rw [univ_inter] at hl
  have hs : (∑ i, cost q F i) ≤ (q+1)*(∑ i, df q F i) := by
    unfold cost
    rw [swap h,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [inter_univ]
    exact Nat.mul_le_mul_right _ (h.cap i)
  have hb : ((bad q F).biUnion F).card ≤ 5*(q+1) := by
    calc
      _ ≤ ∑ i ∈ bad q F, (F i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ bad q F, (q+1) := sum_le_sum fun i _ => h.cap i
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; exact Nat.mul_le_mul_right _ (few_bad h)
  have hy : (typical q F).card ≤ (clean q F).card + 5*(q+1) := by
    have h1 := card_sdiff_add_card_inter (typical q F) ((bad q F).biUnion F)
    have h2 : (typical q F ∩ (bad q F).biUnion F).card ≤ ((bad q F).biUnion F).card :=
      card_le_card inter_subset_right
    unfold clean; omega
  nlinarith [h.loss,Nat.mul_le_mul_left (q+1) h.loss,h.large,Nat.mul_le_mul_left q h.large]
theorem few_missing (h : Setup q F) :
    ∀ b, 2*((good q F ∪ covered q F)ᶜ).card + 12 < (F b).card := by
  have hy : clean q F ⊆ (covered q F).biUnion F := by
    intro x hx
    obtain ⟨b,hb,hl,_⟩ := typical_low h (mem_sdiff.mp hx).1
    exact mem_biUnion.mpr ⟨b,mem_inter.mpr ⟨hl,mem_biUnion.mpr ⟨x,hx,hb⟩⟩,(h.sym b x).mp hb⟩
  have hz : (clean q F).card ≤ (covered q F).card*q := by
    calc
      _ ≤ ∑ b ∈ covered q F, (F b).card := (card_le_card hy).trans card_biUnion_le
      _ ≤ ∑ _b ∈ covered q F, q := sum_le_sum fun _ hb => (mem_filter.mp (mem_inter.mp hb).1).2
      _ = _ := by simp
  have hc : 75*q ≤ 100*(covered q F).card := by
    have hp : 0 < q := by have := h.large; omega
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith [many_clean h]
  have hsub : (good q F ∪ covered q F)ᶜ ⊆ (low q F \ covered q F) ∪ bad q F := by
    intro x hx
    have ha := mem_compl.mp hx
    by_cases hl : x ∈ low q F
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hl,fun hc => ha (mem_union_right _ hc)⟩)
    have := h.cap x
    have hd : (F x).card = q+1 := by simp [low] at hl; omega
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd,?_⟩)
    exact le_of_not_gt (fun e => ha (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd,e⟩)))
  have hall := (card_le_card hsub).trans (card_union_le _ _)
  have hle : covered q F ⊆ low q F := inter_subset_left ..
  rw [card_sdiff_of_subset hle] at hall
  have hl := count_low q F univ
  rw [univ_inter] at hl
  intro b
  have hb : q + (low q F).card ≤ (∑ i, df q F i) + (F b).card := by
    have hc := count_low q F (univ.erase b)
    have he := sum_erase_add univ (df q F) (mem_univ b)
    have hs : low q F ⊆ insert b (univ.erase b ∩ low q F) := by
      intro i hi
      by_cases e : i=b
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,hi⟩)
    have ht := (card_le_card hs).trans (card_insert_le _ _)
    rw [show df q F b = q+1-(F b).card from rfl] at he
    omega
  have := h.loss
  have := h.large
  have := few_bad h
  have := card_le_card hle
  omega
theorem witnessed (h : Setup q F) {b : V} (hb : b ∈ covered q F) :
    ∃ x, Witness (good q F) F x b ∧ insert b (F b) = fill (good q F) F x := by
  obtain ⟨hl,hy⟩ := mem_inter.mp hb
  obtain ⟨x,hx,hbx⟩ := mem_biUnion.mp hy
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  obtain ⟨a,_,_,hs,hd,hu⟩ := typical_low h ht
  have he := hu b hbx hl
  subst a
  have hw : Witness (good q F) F x b := by
    refine ⟨typical_good h ht,?_,hbx,?_⟩
    · intro hbg
      have := (mem_filter.mp hbg).2.1
      omega
    · intro j hj hjb
      have hnl : j ∉ low q F := fun hl => hjb (hu j hj hl)
      have := h.cap j
      have hf : (F j).card = q+1 := by simp [low] at hnl; omega
      refine mem_filter.mpr ⟨mem_univ _,hf,?_⟩
      by_contra no
      exact hn (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hf,le_of_not_gt no⟩,
        (h.sym j x).mp hj⟩)
  refine ⟨x,hw,forced (good_patch h) hw h.order (by rw [card_insert_of_notMem (h.diag b),hs])
    (mem_insert_of_mem ((h.sym b x).mp hbx)) ?_⟩
  intro j hj
  obtain ⟨hjx,hjg⟩ := mem_inter.mp hj
  have hjb : j ≠ b := fun e => hw.fresh (e ▸ hjg)
  have hn : b ∉ F j := fun hh => disjoint_left.mp hd hjx ((h.sym b j).mp hh)
  have he : insert b (F b) ∩ F j = F b ∩ F j := by
    ext i
    by_cases e : i=b <;> simp [e,hn]
  rw [he]
  have hp : 0 < (F b ∩ F j).card := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨(h.sym b x).mp hbx,(h.sym j x).mp hjx⟩⟩
  have := h.thin b j (Ne.symm hjb)
  omega
theorem near_plane (h : Setup q F) :
    ∃ (D : Finset V) (L : V → Finset V), Patch q D L ∧ (∀ b, 2*(Dᶜ).card + 12 < (F b).card) ∧
      ∀ i ∈ D, ∀ j, j ≠ i → (j ∈ L i ↔ j ∈ F i) := by
  let L := fun i => if i ∈ good q F then F i else insert i (F i)
  refine ⟨_,L,?_,few_missing h,?_⟩
  · refine enlarge (good_patch h) h.order _ L (fun i hi => if_pos hi) ?_
    intro b hb hbg
    obtain ⟨x,w,he⟩ := witnessed h ((mem_union.mp hb).resolve_left hbg)
    exact ⟨x,w,(if_neg hbg).trans he⟩
  · intro i _ j hji
    unfold L
    split <;> simp [hji]
end NearPlane
open Finset PencilCompletion NearPlane
namespace Trim
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : V → Finset V} {q : ℕ}
theorem cap_edges (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (cap : ∀ i, (F i).card ≤ q+2)
    (few : (univ.filter fun i => q+1 < (F i).card).card ≤ 2) :
    ∃ (G : V → Finset V) (T : Finset V),
      (∀ i, G i ⊆ F i) ∧ (∀ i j, i ∈ G j ↔ j ∈ G i) ∧ (∀ i, (G i).card ≤ q+1) ∧
      (∑ i, (F i).card) ≤ (∑ i, (G i).card)+4 ∧
      T.card ≤ 4 ∧ ∀ i, i ∉ T → G i = F i := by
  let H := univ.filter fun i => q+1 < (F i).card
  have hH : H.card ≤ 2 := few
  have pos (i : V) (hi : i ∈ H) : (F i).Nonempty :=
    card_pos.mp (lt_trans (Nat.zero_lt_succ _) (mem_filter.mp hi).2)
  let p := fun i => if hi : i ∈ H then (pos i hi).choose else i
  have hp (i : V) (hi : i ∈ H) : p i ∈ F i := by
    rw [show p i = (pos i hi).choose from dif_pos hi]
    exact (pos i hi).choose_spec
  let G := fun i => (F i).filter (fun j => (i ∈ H → p i ≠ j) ∧ (j ∈ H → p j ≠ i))
  have sub (i : V) : G i ⊆ F i := filter_subset ..
  refine ⟨G,H ∪ H.image p,sub,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [G,mem_filter,sym i j,and_comm]
  · intro i
    by_cases hi : i ∈ H
    · have hs : G i ⊆ (F i).erase (p i) := by
        intro j hj
        exact mem_erase.mpr ⟨Ne.symm ((mem_filter.mp hj).2.1 hi),(mem_filter.mp hj).1⟩
      have := cap i
      apply (card_le_card hs).trans
      rw [card_erase_of_mem (hp i hi)]
      omega
    apply (card_le_card (sub i)).trans
    exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  · have count (i : V) (_ : i ∈ (univ : Finset V)) :
        (F i).card ≤ (G i).card + (if i ∈ H then 1 else 0) + (H.filter fun j => p j=i).card := by
      let A : Finset V := if i ∈ H then {p i} else ∅
      have hs : F i ⊆ (G i ∪ A) ∪ H.filter (fun j => p j=i) := by
        intro j hj
        by_cases ha : i ∈ H ∧ p i = j
        · exact mem_union_left _ (mem_union_right _ (by simp [A,ha.1,ha.2]))
        by_cases hb : j ∈ H ∧ p j = i
        · exact mem_union_right _ (mem_filter.mpr hb)
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,fun h e => ha ⟨h,e⟩,
          fun h e => hb ⟨h,e⟩⟩))
      have h1 := (card_le_card hs).trans (card_union_le _ _)
      have h2 := card_union_le (G i) A
      have h3 : A.card = if i ∈ H then 1 else 0 := by unfold A; split <;> simp
      omega
    have hsum := sum_le_sum count
    have hrev : (∑ i, (H.filter fun j => p j=i).card) = H.card := by
      simp only [card_filter]; rw [sum_comm]; simp
    rw [sum_add_distrib,sum_add_distrib,hrev,← card_filter,show univ.filter (fun i => i ∈ H) = H by
      ext; simp] at hsum
    omega
  · have h1 := card_union_le H (H.image p)
    have h2 : (H.image p).card ≤ H.card := card_image_le
    omega
  · intro i hi
    apply Subset.antisymm (sub i)
    intro j hj
    exact mem_filter.mpr ⟨hj,fun h => False.elim (hi (mem_union_left _ h)),
      fun h e => hi (mem_union_right _ (mem_image.mpr ⟨j,h,e⟩))⟩
theorem restore (hn : Fintype.card V = q^2+q+1) (hq : 100000 ≤ q) (he : Even q)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (diag : ∀ i, i ∉ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (cap : ∀ i, (F i).card ≤ q+2)
    (few : (univ.filter fun i => q+1 < (F i).card).card ≤ 2)
    (loss : 4 * ((q^2+q+1)*(q+1)+20) ≤ 4*(∑ i, (F i).card)+5*q) :
    ∃ M, Patch q univ M ∧ ∀ i, F i ⊆ M i := by
  obtain ⟨G,T,sub,gs,gc,hs,ht,off⟩ := cap_edges sym cap few
  have h : Setup q G := by
    refine ⟨hn,hq,he,gs,fun i hi => diag i (sub i hi),?_,gc,?_⟩
    · intro i j hij
      exact (card_le_card (inter_subset_inter (sub i) (sub j))).trans (thin i j hij)
    · have eq (i : V) (_ : i ∈ (univ : Finset V)) : df q G i + (G i).card = q+1 :=
        Nat.sub_add_cancel (gc i)
      have h1 := sum_congr rfl eq
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,hn] at h1
      omega
  obtain ⟨D,L,p,hd,old⟩ := near_plane h
  have r : Patch q (D \ T) L :=
    ⟨fun i hi => p.size i (mem_sdiff.mp hi).1,
     fun i hi j hj => p.meet i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1,
     fun i hi j hj => p.symm i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1⟩
  refine graph_completion r hn F sym diag thin ?_ ?_
  · intro i hi j hji
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    rw [old i ha j hji,off i hb]
  · intro b _
    have hsub : (D \ T)ᶜ ⊆ Dᶜ ∪ T := by
      intro x hx
      by_cases he : x ∈ D
      · by_contra no
        exact mem_compl.mp hx (mem_sdiff.mpr ⟨he,fun h => no (mem_union_right _ h)⟩)
      exact mem_union_left _ (mem_compl.mpr he)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have := hd b
    have := card_le_card (sub b)
    omega
end Trim
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/6e7a43bcc4b7fdfe32e5 (via LTS Wiki)
-- Source: submitted/5e9f815cadb30a68b4af.lean (via LTS Wiki)
namespace TwoLow
open Finset
variable {V : Type} [DecidableEq V]
private lemma labels {I : Type} [DecidableEq I] (S : Finset V) (E : Finset I) (f g : I → V) :
    ∃ l : V → V, S.card ≤ (S.image l).card + E.card ∧
      ∀ i ∈ E, l (f i) = l (g i) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert i E hi ih =>
    obtain ⟨l,size,kill⟩ := ih
    let h : V → V := fun z => if z = l (f i) then l (g i) else z
    refine ⟨h ∘ l, ?_, ?_⟩
    · have sub : S.image l ⊆ insert (l (f i)) (S.image (h ∘ l)) := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        by_cases k : l x = l (f i)
        · exact mem_insert.mpr (Or.inl k)
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨x,hx,by simp [h,k]⟩))
      have := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_insert_of_notMem hi]
      omega
    · intro j hj
      rcases mem_insert.mp hj with e|e
      · subst j
        change h (l (f i)) = h (l (g i))
        simp [h]
      · exact congrArg h (kill j e)
variable [Fintype V]
private lemma collapse (S : Finset V) (D : V → Finset V) (r : V → V) (d : ℕ)
    (ds : ∀ x y, x ∈ D y ↔ y ∈ D x) (del : ∑ z, (D z).card = 2*d) :
    ∃ l : V → V, S.card ≤ (S.image l).card + d ∧
      ∀ x y, x ∈ D y → l (r x) = l (r y) := by
  let rank := Fintype.equivFin V
  let E := univ.biUnion fun z => ({z} : Finset V) ×ˢ D z
  let O := E.filter fun e => rank e.1 < rank e.2
  have mem (x y : V) : (x,y) ∈ E ↔ y ∈ D x := by simp [E]
  have mo (x y : V) : (x,y) ∈ O ↔ y ∈ D x ∧ rank x < rank y := by
    simp only [O,mem_filter,mem]
  have hE : E.card ≤ 2*d := by
    exact card_biUnion_le.trans (by simpa using del.le)
  have size : O.card ≤ d := by
    have sub : O ∪ O.image Prod.swap ⊆ E := by
      rintro ⟨x,y⟩ h
      rcases mem_union.mp h with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨⟨a,b⟩,ho,eq⟩ := mem_image.mp h
        cases eq
        exact (mem _ _).mpr ((ds _ _).mp ((mo a b).mp ho).1)
    have dis : Disjoint O (O.image Prod.swap) := by
      rw [disjoint_left]
      rintro _ hin hh
      obtain ⟨⟨a,b⟩,ho,rfl⟩ := mem_image.mp hh
      exact (lt_asymm ((mo a b).mp ho).2 ((mo b a).mp hin).2)
    have h := (card_le_card sub).trans hE
    rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective] at h
    omega
  obtain ⟨l,h,k⟩ := labels S O (fun e => r e.1) (fun e => r e.2)
  refine ⟨l,by omega,?_⟩
  intro x y hd
  rcases lt_trichotomy (rank x) (rank y) with xy|xy|xy
  · exact k (x,y) ((mo _ _).mpr ⟨(ds x y).mp hd,xy⟩)
  · rw [rank.injective xy]
  · exact (k (y,x) ((mo _ _).mpr ⟨hd,xy⟩)).symm
private lemma twoColors (S : Finset V) (F : V → Finset V) (l : V → V)
    (sym : ∀ x y, x ∈ F y ↔ y ∈ F x) (pack : ∀ z, (S ∩ F z).card ≤ 1)
    (link : ∀ x ∈ S, ∀ y ∈ S, l x ≠ l y →
      (∃ z ∈ S ∩ F x, l z = l y) ∨ (∃ z ∈ S ∩ F y, l z = l x)) :
    (S.image l).card ≤ 2 := by
  let toClass := fun a b => ∀ x ∈ S, l x = a → ∃ z ∈ S ∩ F x, l z = b
  have either (a b : V) (ne : a ≠ b) : toClass a b ∨ toClass b a := by
    by_cases h : toClass a b
    · exact Or.inl h
    right
    unfold toClass at h
    push Not at h
    obtain ⟨x,hx,ax,h⟩ := h
    intro y hy by'
    rcases link x hx y hy (by rw [ax,by']; exact ne) with ⟨z,hz,k⟩|⟨z,hz,k⟩
    · exact (h z hz (k.trans by')).elim
    · exact ⟨z,hz,k.trans ax⟩
  have fork {a b c : V} (ha : a ∈ S.image l) (ne : b ≠ c)
      (ab : toClass a b) (ac : toClass a c) : False := by
    obtain ⟨x,hx,h⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := ab x hx h
    obtain ⟨z,hz,ez⟩ := ac x hx h
    exact ne (ey.symm.trans ((congrArg l (card_le_one_iff.mp (pack x) hy hz)).trans ez))
  have chain {a b c : V} (ha : a ∈ S.image l) (ne : a ≠ c)
      (ab : toClass a b) (bc : toClass b c) : False := by
    obtain ⟨x,hx,h⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := ab x hx h
    obtain ⟨ys,yx⟩ := mem_inter.mp hy
    obtain ⟨z,hz,ez⟩ := bc y ys ey
    have xy : x ∈ S ∩ F y := mem_inter.mpr ⟨hx,(sym y x).mp yx⟩
    exact ne (h.symm.trans ((congrArg l (card_le_one_iff.mp (pack y) xy hz)).trans ez))
  by_contra! ge
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp ge
  rcases either a b ab with h|h
  · rcases either a c ac with k|k
    · exact fork ha bc h k
    · exact chain hc bc.symm k h
  · rcases either b c bc with k|k
    · exact fork hb ac h k
    · exact chain hc ac.symm k h
-- Source: submitted/5e9f815cadb30a68b4af.lean (via LTS Wiki)
theorem attach (S : Finset V) (P F : V → Finset V) (d : ℕ)
    (sym : ∀ x y, x ∈ P y ↔ y ∈ P x) (fsym : ∀ x y, x ∈ F y ↔ y ∈ F x)
    (diam : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ P x ∨ ∃ z, x ∈ P z ∧ y ∈ P z)
    (pack : ∀ z, (S ∩ F z).card ≤ 1) (del : ∑ z, (P z \ F z).card = 2*d) :
    S.card ≤ d+2 := by
  classical
  have reps (z : V) : ∃ b : V, (z ∈ S → b = z) ∧ (z ∉ S → ∀ y ∈ S ∩ F z, b = y) := by
    by_cases zs : z ∈ S
    · exact ⟨z,fun _ => rfl,fun h => (h zs).elim⟩
    by_cases non : (S ∩ F z).Nonempty
    · obtain ⟨b,hb⟩ := non
      exact ⟨b,fun h => (zs h).elim,fun _ _ hy => card_le_one_iff.mp (pack z) hb hy⟩
    · exact ⟨z,fun _ => rfl,fun _ y hy => (non ⟨y,hy⟩).elim⟩
  choose r fix rep using reps
  have ds (x y : V) : x ∈ P y \ F y ↔ y ∈ P x \ F x := by
    simp only [mem_sdiff,sym x y,fsym x y]
  obtain ⟨l,size,ident⟩ := collapse S (fun z => P z \ F z) r d ds del
  have same {x z : V} (xs : x ∈ S) (xz : x ∈ P z) (nf : x ∉ F z) : l x = l (r z) := by
    simpa only [fix x xs] using ident x z (mem_sdiff.mpr ⟨xz,nf⟩)
  have colors : (S.image l).card ≤ 2 := by
    refine twoColors S F l fsym pack ?_
    intro x xs y ys ne
    rcases diam x xs y ys (fun e => ne (congrArg l e)) with adj|⟨z,xz,yz⟩
    · by_cases h : y ∈ F x
      · exact Or.inl ⟨y,mem_inter.mpr ⟨ys,h⟩,rfl⟩
      · exact (ne (by simpa only [fix x xs] using (same ys adj h).symm)).elim
    by_cases zs : z ∈ S
    · by_cases xf : x ∈ F z
      · by_cases yf : y ∈ F z
        · exact (ne (congrArg l (card_le_one_iff.mp (pack z)
            (mem_inter.mpr ⟨xs,xf⟩) (mem_inter.mpr ⟨ys,yf⟩)))).elim
        · exact Or.inl ⟨z,mem_inter.mpr ⟨zs,(fsym x z).mp xf⟩,
            by simpa only [fix z zs] using (same ys yz yf).symm⟩
      · by_cases yf : y ∈ F z
        · exact Or.inr ⟨z,mem_inter.mpr ⟨zs,(fsym y z).mp yf⟩,
            by simpa only [fix z zs] using (same xs xz xf).symm⟩
        · exact (ne ((same xs xz xf).trans (same ys yz yf).symm)).elim
    · have out {u : V} (us : u ∈ S) (uz : u ∈ P z) : l u = l (r z) := by
        by_cases uf : u ∈ F z
        · rw [rep z zs u (mem_inter.mpr ⟨us,uf⟩)]
        · exact same us uz uf
      exact (ne ((out xs xz).trans (out ys yz).symm)).elim
  omega
end TwoLow
open Finset PencilCompletion NearPlane
namespace Attachment
variable {V : Type} [Fintype V] [DecidableEq V]
variable {M : V → Finset V} {q : ℕ}
theorem absolute_points (p : Patch q univ M) (hn : Fintype.card V = q^2+q+1)
    (he : Even q) : q+1 ≤ (univ.filter fun i => i ∈ M i).card := by
  let S := univ.filter fun i => i ∈ M i
  have sym (x y : V) := p.symm x (mem_univ _) y (mem_univ _)
  have size (x : V) := p.size x (mem_univ _)
  have hsub : univ ⊆ S.biUnion M := by
    intro x _
    by_cases hx : x ∈ M x
    · exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,hx⟩
    by_contra no
    have diag (i : V) (hi : i ∈ M x) : i ∉ M i := fun h =>
      no (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,(sym i x).mp hi⟩)
    have ne (i : V) (hi : i ∈ M x) : x ≠ i := fun e => hx (e.symm ▸ hi)
    obtain ⟨i,hi,hd⟩ := odd_has_gap (M x) sym diag he (size x)
      (fun i hi => (p.meet x (mem_univ _) i (mem_univ _) (ne i hi)).le)
    have h := p.meet x (mem_univ _) i (mem_univ _) (ne i hi)
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at h
    omega
  have hle : Fintype.card V ≤ S.card*(q+1) := by
    rw [← card_univ]
    calc
      _ ≤ ∑ i ∈ S, (M i).card := (card_le_card hsub).trans card_biUnion_le
      _ = _ := by simp [size]
  change q+1 ≤ S.card
  by_contra no
  have hh := Nat.mul_le_mul_right (q+1) (show S.card ≤ q by omega)
  rw [hn] at hle
  nlinarith
theorem plane_bound (p : Patch q univ M) (hn : Fintype.card V = q^2+q+1)
    (he : Even q) : (∑ i, ((M i).erase i).card) ≤ q*(q+1)^2 := by
  have ht (i : V) (_ : i ∈ (univ : Finset V)) :
      ((M i).erase i).card + (if i ∈ M i then 1 else 0) = q+1 := by
    have := p.size i (mem_univ _)
    by_cases h : i ∈ M i
    · rw [card_erase_of_mem h,if_pos h]
      omega
    rw [erase_eq_of_notMem h,if_neg h,add_zero,this]
  have eq := sum_congr rfl ht
  rw [sum_add_distrib,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,hn] at eq
  have := absolute_points p hn he
  nlinarith
theorem attached (p : Patch q univ M) (hn : Fintype.card V = q^2+q+1)
    (he : Even q) (F : V → Finset V) (S : Finset V)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (diag : ∀ i, i ∉ F i)
    (sub : ∀ i, F i ⊆ M i) (pack : ∀ i, (S ∩ F i).card ≤ 1) :
    (∑ i, (F i).card) + 2*S.card ≤ q*(q+1)^2+4 := by
  let P := fun i => (M i).erase i
  have ms (i j : V) := p.symm i (mem_univ _) j (mem_univ _)
  have ps (i j : V) : i ∈ P j ↔ j ∈ P i := by
    simp only [P,mem_erase,ms i j,ne_comm]
  have fs (i : V) : F i ⊆ P i := fun j hj =>
    mem_erase.mpr ⟨fun e => diag i (e ▸ hj),sub i hj⟩
  have diam (x : V) (_ : x ∈ S) (y : V) (_ : y ∈ S) (hxy : x ≠ y) :
      y ∈ P x ∨ ∃ z, x ∈ P z ∧ y ∈ P z := by
    have h := p.meet x (mem_univ _) y (mem_univ _) hxy
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (M x ∩ M y).card)
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    by_cases he : z=x
    · left; subst z; exact mem_erase.mpr ⟨Ne.symm hxy,(ms x y).mp hy⟩
    by_cases he' : z=y
    · left; subst z; exact mem_erase.mpr ⟨Ne.symm hxy,hx⟩
    exact .inr ⟨z,(ps x z).mpr (mem_erase.mpr ⟨he,hx⟩),
      (ps y z).mpr (mem_erase.mpr ⟨he',hy⟩)⟩
  have ds (i j : V) : i ∈ P j \ F j ↔ j ∈ P i \ F i := by
    simp only [mem_sdiff,ps i j,sym i j]
  obtain ⟨d,hd⟩ := even_inside (F := fun i => P i \ F i) univ ds
    (fun i _ hi => (mem_erase.mp (mem_sdiff.mp hi).1).1 rfl)
  simp only [univ_inter,← two_mul] at hd
  have att := TwoLow.attach S P F d ps sym diam pack hd
  have eq (i : V) (_ : i ∈ (univ : Finset V)) :
      (P i \ F i).card + (F i).card = (P i).card := by
    rw [card_sdiff_of_subset (fs i),Nat.sub_add_cancel (card_le_card (fs i))]
  have ht := sum_congr rfl eq
  rw [sum_add_distrib,hd] at ht
  have hp : (∑ i, (P i).card) ≤ q*(q+1)^2 := plane_bound p hn he
  omega
end Attachment
open Finset PencilCompletion NearPlane
namespace Trim
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : V → Finset V} {q : ℕ}
theorem obstruction (hn : Fintype.card V = q^2+q+1) (hq : 100000 ≤ q) (he : Even q)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (diag : ∀ i, i ∉ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (cap : ∀ i, (F i).card ≤ q+2)
    (few : (univ.filter fun i => q+1 < (F i).card).card ≤ 2)
    (S : Finset V) (small : 8*S.card+60 ≤ q)
    (pack : ∀ i, (S ∩ F i).card ≤ 1)
    (edges : q*(q+1)^2+6 ≤ (∑ i, (F i).card)+2*S.card) : False := by
  have hl : 4 * ((q^2+q+1)*(q+1)+20) ≤ 4*(∑ i, (F i).card)+5*q := by
    linarith
  obtain ⟨M,p,sub⟩ := restore hn hq he sym diag thin cap few hl
  have := Attachment.attached p hn he F S sym diag sub pack
  omega
end Trim
open Finset SimpleGraph
namespace CriticalDegrees
variable {V : Type} [Fintype V] [DecidableEq V]
theorem sum_other (u : V) (f : V → ℕ) :
    (∑ i : {x // x ≠ u}, f i) + f u = ∑ i, f i := by
  have eq (i : V) : i ∈ univ.erase u ↔ i ≠ u := by simp
  rw [← sum_subtype _ eq f,sum_erase_add _ _ (mem_univ _)]
set_option maxHeartbeats 1000000 in
theorem minimum_wide (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 100000 ≤ q)
    (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hfree : (cycleGraph 4).Free G)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) :
    ∀ u, q < 8*G.degree u+60 := by
  intro u
  by_contra! hu
  obtain ⟨cap,_,_,second⟩ := graph_bounds G q hq hn hfree hedge
  obtain ⟨few,_⟩ := second he u (by omega)
  let W := {i : V // i ≠ u}
  let N := fun x : V => univ.filter fun i : W => G.Adj x i.val
  let F := fun i : W => N i.val
  let S := N u
  have card (x : V) : (N x).card + (if G.Adj u x then 1 else 0) = G.degree x := by
    have hh := sum_other u (fun i => if G.Adj x i then 1 else 0)
    unfold N
    rw [Finset.card_filter,← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,
      Finset.card_filter]
    simpa only [G.adj_comm u x] using hh
  have sc : S.card = G.degree u := by simpa [S] using card u
  have order : Fintype.card W = q^2+q+1 := by
    have hh := sum_other u (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,mul_one] at hh
    unfold W; omega
  have sym (i j : W) : i ∈ F j ↔ j ∈ F i := by simp [F,N,G.adj_comm]
  have diag (i : W) : i ∉ F i := by simp [F,N]
  have thin (x y : V) (h : x ≠ y) : (N x ∩ N y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi1,hi2⟩ := mem_inter.mp hi
    obtain ⟨hj1,hj2⟩ := mem_inter.mp hj
    exact Subtype.ext (unique_common_neighbor_of_c4_free hfree h
      (mem_filter.mp hi1).2 (mem_filter.mp hi2).2 (mem_filter.mp hj1).2 (mem_filter.mp hj2).2)
  have fc (i : W) : (F i).card + (if G.Adj u i.val then 1 else 0) = G.degree i.val := card i.val
  have hf : (univ.filter fun i : W => q+1 < (F i).card).card ≤ 2 := by
    let H := univ.filter fun i : W => q+1 < (F i).card
    have hs : H.image Subtype.val ⊆ univ.filter (fun y => q+1 < G.degree y ∧ ¬G.Adj u y) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hh := (mem_filter.mp hi).2
      have := cap i.val
      have eq := fc i
      by_cases ha : G.Adj u i.val
      · rw [if_pos ha] at eq; omega
      exact mem_filter.mpr ⟨mem_univ _,by omega,ha⟩
    have := (card_le_card hs).trans few
    rw [card_image_of_injective _ Subtype.val_injective] at this
    exact this
  refine Trim.obstruction order hq he sym diag
    (fun i j hij => thin i.val j.val (fun e => hij (Subtype.ext e)))
    (fun i => ?_) hf S (by omega)
    (fun i => thin u i.val (Ne.symm i.property)) ?_
  · have := cap i.val
    have := fc i
    omega
  · have hsum : (∑ i, (F i).card) + S.card = ∑ i : W, G.degree i.val := by
      have eq := sum_congr (s₁ := (univ : Finset W)) rfl (fun i _ => fc i)
      rw [sum_add_distrib,← Finset.card_filter] at eq
      exact eq
    have ht := sum_other u (fun i => G.degree i)
    rw [G.sum_degrees_eq_twice_card_edges] at ht
    rw [two_mul,← add_assoc,hsum,sc,ht]
    exact hedge
end CriticalDegrees
open Finset Matrix SimpleGraph
namespace CriticalDegrees
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem eleven (A B : Matrix V V ℤ) (f : V → ℤ) (q : ℤ)
    (hn : (Fintype.card V : ℤ) = q^2+q+2) (asym : ∀ i j, A i j = A j i)
    (ab : ∀ i j, A i j = 0 ∨ A i j = 1) (bb : ∀ i j, 0 ≤ B i j)
    (deg : ∀ i, ∑ j, A i j = q+1-f i)
    (gram : ∀ i j, (A*A) i j + B i j = 1 + if i = j then q-f i else 0)
    (hq : 100000 ≤ q) (edges : q*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j)
    (diag : ∀ i, A i i = 0) (he : Even q)
    (minimum : ∀ x, q < 8*(q+1-f x)+60) :
    (univ.filter fun i => f i < 0).card ≤ 11 := by
  let H := univ.filter fun i => f i < 0
  let w := fun x => max (f x) 0
  let P := ∑ x, w x
  let r := fun x => ∑ j ∈ H, A x j
  have ann (i j : V) : 0 ≤ A i j := by rcases ab i j with h|h <;> omega
  have wp (x : V) : 0 ≤ w x := le_max_right ..
  have rows := row A B f q hn deg gram
  have hp : 10*P ≤ 21*q-40 := (mass A B f q hn asym ab bb deg gram hq edges).2.2
  have need (j : V) (hj : j ∈ H) : q-1 ≤ ∑ y, A j y*w y := by
    have hg : 0 ≤ ∑ y, B j y := sum_nonneg fun _ _ => bb _ _
    rw [rows] at hg
    have hn : f j < 0 := (mem_filter.mp hj).2
    have := mul_le_mul_of_nonneg_left (show f j ≤ -1 by omega) (show 0 ≤ q by omega)
    refine le_trans (b := ∑ y, A j y*f y) (by linarith) ?_
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left ..) (ann j y)
  have loc (x : V) : (r x - 1)*(q-1-w x) ≤ P-(q-1) := by
    let S := H.filter fun i => A x i = 1
    have hr : r x = S.card := by
      unfold r S
      rw [← show (∑ _i ∈ H.filter (fun j => A x j = 1), (1:ℤ)) =
        ((H.filter fun j => A x j = 1).card:ℤ) by simp, sum_filter (fun j => A x j = 1)]
      apply sum_congr rfl
      intro j _
      rcases ab x j with h|h <;> simp [h]
    have hsum : (S.card:ℤ)*(q-1) ≤ P+(S.card-1:ℤ)*w x := by
      refine le_trans ?_ (spread A B f q ab bb gram x S (fun i hi => (mem_filter.mp hi).2) w wp)
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun j hj => need j (mem_filter.mp hj).1
    rw [hr]
    linarith
  have bound (x : V) : r x ≤ 9 := by
    have hx := minimum x
    have he : q-76 < 8*(q-1-w x) := by unfold w; omega
    by_contra! hg
    have h1 := mul_le_mul_of_nonneg_right (show 9 ≤ r x-1 by omega)
      (show 0 ≤ q-1-w x by omega)
    linarith only [h1,loc x,he,hp,hq]
  by_cases hl : ∃ x, 3*(q+1-f x) ≤ q
  · obtain ⟨x,hx⟩ := hl
    have hs := (second A B f q hn asym ab bb deg gram hq edges diag he x hx).1
    let J := univ.filter fun y => f y < 0 ∧ A x y = 0
    have eq : J = H.filter fun y => A x y = 0 := by ext; simp [J,H]
    have ht : (H.card:ℤ) = r x + (J.card:ℤ) := by
      unfold r
      rw [eq,← show (∑ _y ∈ H.filter (fun y => A x y = 0), (1:ℤ)) =
        ((H.filter fun y => A x y = 0).card:ℤ) by simp, sum_filter (fun j => A x j = 0),← sum_add_distrib,
        ← show (∑ _y ∈ H, (1:ℤ)) = (H.card:ℤ) by simp]
      refine sum_congr rfl fun j _ => ?_
      rcases ab x j with h|h <;> simp [h]
    change (J.card:ℤ) ≤ 2 at hs
    change H.card ≤ 11
    have := bound x
    omega
  push Not at hl
  have small (x : V) : r x ≤ 4 := by
    have hx := hl x
    have he : q-6 < 3*(q-1-w x) := by unfold w; omega
    by_contra! hg
    have h1 := mul_le_mul_of_nonneg_right (show 4 ≤ r x-1 by omega)
      (show 0 ≤ q-1-w x by omega)
    linarith only [h1,loc x,he,hp,hq]
  have ext : (H.card:ℤ)*(q-1) ≤ 4*P := by
    calc
      _ = ∑ _i ∈ H, (q-1) := by simp [mul_sub]
      _ ≤ ∑ i ∈ H, ∑ y, A i y*w y := sum_le_sum need
      _ = ∑ y, r y*w y := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        unfold r
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [asym i y]
      _ ≤ 4*P := by
        unfold P; rw [mul_sum]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (small y) (wp y)
  change H.card ≤ 11
  by_contra! hg
  have h1 := mul_le_mul_of_nonneg_right (show (12:ℤ) ≤ H.card by omega) (show 0 ≤ q-1 by omega)
  linarith only [h1,ext,hq,hp]
set_option maxHeartbeats 1300000 in
theorem uniform (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 100000 ≤ q)
    (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hfree : (cycleGraph 4).Free G)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) :
    (∀ i, q < 8*G.degree i+60) ∧ (∀ i, G.degree i ≤ q+2) ∧
    (univ.filter fun i => q+1 < G.degree i).card ≤ 11 ∧
    (∑ i, (q+1-G.degree i)) ≤ 2*q+7 := by
  let A : Matrix V V ℤ := Matrix.of fun i j => if G.Adj i j then 1 else 0
  let f := fun i => (q:ℤ)+1-G.degree i
  let B : Matrix V V ℤ := Matrix.of fun i j =>
    1 + (if i=j then (q:ℤ)-f i else 0) - (A*A) i j
  have asym (i j : V) : A i j = A j i := by simp only [A,of_apply,G.adj_comm]
  have ab (i j : V) : A i j = 0 ∨ A i j = 1 := by
    simp only [A,of_apply]
    split <;> simp
  have diag (i : V) : A i i = 0 := by simp [A]
  have deg' (i : V) : (∑ j, A i j) = (G.degree i : ℤ) := by
    simp only [A,of_apply,← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  have bb (i j : V) : 0 ≤ B i j := by
    simp only [B,of_apply,sub_nonneg]
    by_cases he : i=j
    · subst j
      rw [if_pos rfl,mul_apply]
      have eq : ∑ k, A i k*A k i = ∑ k, A i k := by
        refine sum_congr rfl fun k _ => ?_
        rw [asym k i]
        rcases ab i k with h|h <;> rw [h] <;> simp
      rw [eq,deg']
      unfold f
      omega
    · rw [if_neg he,add_zero,mul_apply]
      let S := univ.filter fun k => G.Adj i k ∧ G.Adj j k
      have hs : S.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨_,hx1,hx2⟩ := mem_filter.mp hx
        obtain ⟨_,hy1,hy2⟩ := mem_filter.mp hy
        exact unique_common_neighbor_of_c4_free hfree he hx1 hx2 hy1 hy2
      have eq : ∑ k, A i k * A k j = (S.card:ℤ) := by
        calc
          _ = ∑ k, (if G.Adj i k ∧ G.Adj j k then (1:ℤ) else 0) := by
            refine sum_congr rfl fun k _ => ?_
            rw [asym k j]
            by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj j k <;> simp [A,h1,h2]
          _ = _ := by rw [← sum_filter]; simp [S]
      rw [eq]
      exact_mod_cast hs
  have hd (i : V) : ∑ j, A i j = (q:ℤ)+1-f i := by rw [deg']; unfold f; omega
  have hg (i j : V) : (A*A) i j + B i j = 1 + if i=j then (q:ℤ)-f i else 0 := by
    simp only [B,of_apply]
    ring
  have hs : (q:ℤ)*(q+1)^2+6 ≤ ∑ i, ∑ j, A i j := by
    simp_rw [deg']
    rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges]
    exact_mod_cast hedge
  have hn' : (Fintype.card V:ℤ) = (q:ℤ)^2+q+2 := by exact_mod_cast hn
  have hq' : (100000:ℤ) ≤ q := by exact_mod_cast hq
  have hu := minimum_wide G q hq he hn hfree hedge
  have he' : Even (q:ℤ) := by
    obtain ⟨l,hl⟩ := he
    exact ⟨l, by exact_mod_cast hl⟩
  have hc := (graph_bounds G q hq hn hfree hedge).1
  have hm (x : V) : (q:ℤ) < 8*(q+1-f x)+60 := by
    have := hu x
    unfold f
    omega
  have ht := eleven A B f q hn' asym ab bb hd hg hq' hs diag he' hm
  have eq : (univ.filter (fun i => f i < 0)) = univ.filter (fun i => q+1 < G.degree i) := by
    ext i; simp only [mem_filter,mem_univ,true_and,f]; omega
  refine ⟨hu,hc,eq ▸ ht,?_⟩
  have hf := (budget A B f q hn' asym bb hd hg (by omega) hs).1
  have hp := signed f
  have hneg : (∑ i ∈ univ.filter (fun i => f i < 0), -f i) =
      ((univ.filter fun i => f i < 0).card:ℤ) := by
    rw [← show (∑ _i ∈ univ.filter (fun i => f i < 0), (1:ℤ)) =
        ((univ.filter fun i => f i < 0).card:ℤ) by simp]
    refine sum_congr rfl fun i hi => ?_
    have := hc i
    have h := (mem_filter.mp hi).2
    unfold f at *
    omega
  have hs' (i : V) : max (f i) 0 = ((q+1-G.degree i : ℕ):ℤ) := by unfold f; omega
  dsimp only at hp
  simp_rw [hs'] at hp
  rw [← Nat.cast_sum,hneg] at hp
  omega
end CriticalDegrees
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/ff40de29a531e4da259a (via LTS Wiki)
namespace CenterMerge
open SimpleGraph Finset
variable {V : Type*} {G M P : SimpleGraph V} {z v : V}
lemma unique_center (h : (cycleGraph 4).Free G) {x y r s : V}
    (hne : x ≠ y) (hxr : G.Adj x r) (hyr : G.Adj y r)
    (hxs : G.Adj x s) (hys : G.Adj y s) : r = s := by
  by_contra hrs
  let f : Fin 4 → V := ![x,r,y,s]
  have distinct : Function.Injective f := by
    have xr := hxr.ne
    have yr := hyr.ne
    have xs := hxs.ne
    have ys := hys.ne
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  apply h
  refine ⟨⟨⟨f, ?_⟩, distinct⟩⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | exact absurd e (by decide)
    | exact hxr
    | exact hyr
    | exact hxs
    | exact hys
    | exact hxr.symm
    | exact hyr.symm
    | exact hxs.symm
    | exact hys.symm
lemma merge_free (hg : (cycleGraph 4).Free G)
    (isolated : ∀ x, ¬ M.Adj v x)
    (outer : ∀ x y, x ≠ z → y ≠ z → M.Adj x y → G.Adj x y)
    (side : ∀ x, M.Adj z x → G.Adj z x ∨ G.Adj v x)
    (cross : ∀ x y p, x ≠ y → M.Adj z x → M.Adj z y →
      G.Adj z x → G.Adj v y → G.Adj x p → ¬ G.Adj y p) :
    (cycleGraph 4).Free M := by
  have through : ∀ x y p, x ≠ y → p ≠ z → M.Adj z x → M.Adj z y →
      M.Adj x p → M.Adj y p → False := by
    intro x y p xy pz zx zy xp yp
    have a := outer x p zx.ne.symm pz xp
    have b := outer y p zy.ne.symm pz yp
    rcases side x zx with cx | cx <;> rcases side y zy with cy | cy
    · exact pz (unique_center hg xy a b cx.symm cy.symm)
    · exact cross x y p xy zx zy cx cy a b
    · exact cross y x p xy.symm zy zx cy cx b a
    · have eq := unique_center hg xy a b cx.symm cy.symm
      exact isolated x (eq ▸ xp.symm)
  rintro ⟨c⟩
  have ab := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have bc := c.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
  have cd := c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  have da := c.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
  have ac : c 0 ≠ c 2 := c.injective.ne (by decide)
  have bd : c 1 ≠ c 3 := c.injective.ne (by decide)
  by_cases a : c 0 = z
  · subst z
    exact through _ _ _ bd ac.symm ab da.symm bc cd.symm
  by_cases b : c 1 = z
  · subst z
    exact through _ _ _ ac bd.symm ab.symm bc da.symm cd
  by_cases e : c 2 = z
  · subst z
    exact through _ _ _ bd ac bc.symm cd ab.symm da
  by_cases d : c 3 = z
  · subst z
    exact through _ _ _ ac bd da cd.symm ab bc.symm
  exact bd (unique_center hg ac (outer _ _ a b ab) (outer _ _ e b bc.symm)
    (outer _ _ a d da.symm) (outer _ _ e d cd))
section Bound
variable [Fintype V] [DecidableEq V] [DecidableRel P.Adj] [DecidableRel M.Adj]
lemma line_rigidity (hg : (cycleGraph 4).Free G) (hp : (cycleGraph 4).Free P)
    (b w : V) (hb : b = z ∨ b = v) (hwz : w ≠ z) (hwv : w ≠ v) (hw : G.Adj b w)
    (isolated : ∀ x, ¬ P.Adj v x)
    (diam : ∀ x y, x ≠ v → y ≠ v → x ≠ y → ¬ P.Adj x y →
      ∃ p, P.Adj x p ∧ P.Adj y p)
    (outer : ∀ x y, x ≠ z → y ≠ z → M.Adj x y → G.Adj x y)
    (S : Finset V) (hs : ∀ x ∈ S, P.Adj z x ∧ G.Adj b x)
    (large : (P.edgeFinset \ M.edgeFinset).card + 1 < S.card) :
    P.Adj z w := by
  classical
  by_contra bad
  have close : (S ∩ P.neighborFinset w).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨sx, wx⟩ := mem_inter.mp hx
    obtain ⟨sy, wy⟩ := mem_inter.mp hy
    exact unique_center hp hwz.symm (hs x sx).1 (P.mem_neighborFinset w x |>.mp wx)
      (hs y sy).1 (P.mem_neighborFinset w y |>.mp wy)
  let T := S \ P.neighborFinset w
  have ticket : ∀ x ∈ T, ∃ p r, P.Adj w p ∧ P.Adj x p ∧ ¬ P.Adj w r ∧
      s(r,p) ∈ P.edgeFinset \ M.edgeFinset := by
    intro x hx
    obtain ⟨sx, wx⟩ := mem_sdiff.mp hx
    obtain ⟨zx, bx⟩ := hs x sx
    have xw : x ≠ w := fun e => bad (e ▸ zx)
    have wx' : ¬ P.Adj w x := fun e => wx ((P.mem_neighborFinset w x).mpr e)
    have xv : x ≠ v := fun e => isolated z (e ▸ zx.symm)
    obtain ⟨p, wp, xp⟩ := diam w x hwv xv xw.symm wx'
    have pz : p ≠ z := fun e => bad (e ▸ wp.symm)
    have pv : p ≠ v := fun e => isolated w (e ▸ wp.symm)
    by_cases h : M.Adj x p
    · have miss : ¬ M.Adj w p := by
        intro wp'
        have eq := unique_center hg xw (outer _ _ zx.ne.symm pz h)
          (outer _ _ hwz pz wp') bx.symm hw.symm
        exact hb.elim (fun e => pz (eq.trans e)) (fun e => pv (eq.trans e))
      exact ⟨p, w, wp, xp, P.loopless.irrefl w, by simp [wp, miss]⟩
    · exact ⟨p, x, wp, xp, wx', by simp [xp, h]⟩
  have bound : T.card ≤ (P.edgeFinset \ M.edgeFinset).card := by
    let _ : Nonempty V := ⟨w⟩
    choose! p r hwp hxp hwr he using ticket
    apply card_le_card_of_injOn (fun x => s(r x,p x)) (fun x hx => he x hx)
    intro x hx y hy eq
    have pp : p x = p y := by
      rcases Sym2.eq_iff.mp eq with h | h
      · exact h.2
      · exact (hwr x hx (h.1.symm ▸ hwp y hy)).elim
    have pz : z ≠ p x := fun e => bad (e.symm ▸ (hwp x hx).symm)
    exact unique_center hp pz (hs x (mem_sdiff.mp hx).1).1 (hxp x hx).symm
      (hs y (mem_sdiff.mp hy).1).1 (pp.symm ▸ (hxp y hy).symm)
  have partition := card_sdiff_add_card_inter S (P.neighborFinset w)
  unfold T at bound
  omega
variable [DecidableRel G.Adj]
lemma edge_gain (hg : (cycleGraph 4).Free G) (zv : z ≠ v)
    (old : ∀ x y, x ≠ z → y ≠ z → x ≠ v → y ≠ v → G.Adj x y → P.Adj x y)
    (cover : ∀ x, x ≠ z → x ≠ v → G.Adj z x ∨ G.Adj v x → P.Adj z x) :
    G.edgeFinset.card ≤ P.edgeFinset.card + 2 := by
  have stay : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → P.Adj x y := by
    intro x y xv yv xy
    by_cases xz : x = z
    · subst x
      exact cover _ xy.ne.symm yv (Or.inl xy)
    by_cases yz : y = z
    · subst y
      exact (cover _ xz xv (Or.inl xy.symm)).symm
    exact old x y xz yz xv yv xy
  let N := G.neighborFinset v
  have removed : (G.edgeFinset \ P.edgeFinset).card ≤ N.card := by
    apply le_trans _ (card_image_le (f := fun x => s(v,x)) (s := N))
    apply card_le_card
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_sdiff, mem_edgeFinset, mem_edgeSet] at he
      by_cases xv : x = v
      · subst x
        exact mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr he.1, rfl⟩
      by_cases yv : y = v
      · subst y
        exact mem_image.mpr ⟨x, (G.mem_neighborFinset _ _).mpr he.1.symm, Sym2.eq_swap⟩
      exact False.elim (he.2 (stay _ _ xv yv he.1))
  let C := G.neighborFinset z
  have common : (N ∩ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [N, C, mem_inter, mem_neighborFinset] at hx hy
    exact unique_center hg zv hx.2 hx.1 hy.2 hy.1
  have wasted : (N ∩ insert z C).card ≤ 2 := by
    have inc : N ∩ insert z C ⊆ insert z (N ∩ C) := by
      intro x hx
      simp only [mem_inter, mem_insert] at hx ⊢
      exact hx.2.imp_right fun h => ⟨hx.1, h⟩
    have a := card_le_card inc
    have b := card_insert_le z (N ∩ C)
    omega
  have replaced : (N \ insert z C).card ≤ (P.edgeFinset \ G.edgeFinset).card := by
    apply card_le_card_of_injOn (fun x => s(z,x))
    · intro x hx
      change x ∈ N \ insert z C at hx
      simp only [N, C, mem_sdiff, mem_insert, mem_neighborFinset, not_or] at hx
      have new := cover x hx.2.1 hx.1.ne.symm (Or.inr hx.1)
      exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr new, fun h => hx.2.2 (mem_edgeFinset.mp h)⟩
    · intro x _ y _ e
      exact Sym2.congr_right.mp e
  have a := card_sdiff_add_card_inter N (insert z C)
  have b := card_sdiff_add_card_inter G.edgeFinset P.edgeFinset
  have c := card_sdiff_add_card_inter P.edgeFinset G.edgeFinset
  rw [inter_comm P.edgeFinset] at c
  omega
theorem merge_bound (hg : (cycleGraph 4).Free G) (hp : (cycleGraph 4).Free P)
    (zv : z ≠ v) (sub : M ≤ P)
    (iso : ∀ x, ¬ P.Adj v x)
    (diam : ∀ x y, x ≠ v → y ≠ v → x ≠ y → ¬ P.Adj x y →
      ∃ p, P.Adj x p ∧ P.Adj y p)
    (outer : ∀ x y, x ≠ z → y ≠ z → x ≠ v → y ≠ v → (M.Adj x y ↔ G.Adj x y))
    (sides : ∀ b, b = z ∨ b = v → ∃ S : Finset V,
      (P.edgeFinset \ M.edgeFinset).card + 1 < S.card ∧
      ∀ x ∈ S, M.Adj z x ∧ G.Adj b x) :
    G.edgeFinset.card ≤ P.edgeFinset.card + 2 := by
  refine edge_gain hg zv (fun x y xz yz xv yv e =>
    sub ((outer x y xz yz xv yv).mpr e)) ?_
  have same : ∀ x y, x ≠ z → y ≠ z → M.Adj x y → G.Adj x y := by
    intro x y xz yz e
    have xv : x ≠ v := fun h => iso y (h ▸ sub e)
    have yv : y ≠ v := fun h => iso x (h ▸ (sub e).symm)
    exact (outer x y xz yz xv yv).mp e
  intro w wz wv adj
  have step (b : V) (hb : b = z ∨ b = v) (e : G.Adj b w) : P.Adj z w := by
    obtain ⟨S, large, kept⟩ := sides b hb
    exact line_rigidity hg hp b w hb wz wv e iso diam same S
      (fun x hx => ⟨sub (kept x hx).1, (kept x hx).2⟩) large
  exact adj.elim (step z (Or.inl rfl)) (step v (Or.inr rfl))
end Bound
def merged (G : SimpleGraph V) (z v : V) (T : Finset V) : SimpleGraph V where
  Adj x y := x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ((x = z ∧ y ∈ T) ∨ (y = z ∧ x ∈ T) ∨
    (x ≠ z ∧ y ≠ z ∧ G.Adj x y))
  symm := by
    constructor
    rintro x y ⟨xv, yv, xy, h⟩
    refine ⟨yv, xv, xy.symm, ?_⟩
    rcases h with h | h | ⟨xz, yz, e⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨yz, xz, e.symm⟩)
  loopless := ⟨fun _ e => e.2.2.1 rfl⟩
lemma merged_outside (G : SimpleGraph V) (z v : V) (T : Finset V)
    (x y : V) (xz : x ≠ z) (yz : y ≠ z) (xv : x ≠ v) (yv : y ≠ v) :
    (merged G z v T).Adj x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨_, _, _, h | h | h⟩
    · exact False.elim (xz h.1)
    · exact False.elim (yz h.1)
    · exact h.2.2
  · exact fun e => ⟨xv, yv, e.ne, Or.inr (Or.inr ⟨xz, yz, e⟩)⟩
structure Sides (G : SimpleGraph V) (z v : V) (A B : Finset V) : Prop where
  different : z ≠ v
  left : ∀ x ∈ A, G.Adj z x ∧ x ≠ v ∧ ¬ G.Adj v x
  right : ∀ y ∈ B, G.Adj v y ∧ y ≠ z ∧ ¬ G.Adj z y
  separate : ∀ x ∈ A, ∀ y ∈ B, ∀ p, G.Adj x p → ¬ G.Adj y p
variable {A B : Finset V} [DecidableEq V]
lemma Sides.keep (h : Sides G z v A B) {x : V} (hx : x ∈ A ∪ B) :
    (merged G z v (A ∪ B)).Adj z x := by
  have off : x ≠ v ∧ z ≠ x := by
    rcases mem_union.mp hx with a | b
    · exact ⟨(h.left _ a).2.1, (h.left _ a).1.ne⟩
    · exact ⟨(h.right _ b).1.ne.symm, (h.right _ b).2.1.symm⟩
  exact ⟨h.different, off.1, off.2, Or.inl ⟨rfl, hx⟩⟩
lemma Sides.free (h : Sides G z v A B) (hg : (cycleGraph 4).Free G) :
    (cycleGraph 4).Free (merged G z v (A ∪ B)) := by
  have neighbor : ∀ x, (merged G z v (A ∪ B)).Adj z x → x ∈ A ∨ x ∈ B := by
    rintro x ⟨_, _, ne, e | e | e⟩
    · exact mem_union.mp e.2
    · exact False.elim (ne e.1.symm)
    · exact False.elim (e.1 rfl)
  apply merge_free (v := v) (z := z) hg
  · exact fun _ e => e.1 rfl
  · intro x y xz yz e
    exact (merged_outside _ _ _ _ x y xz yz e.1 e.2.1).mp e
  · intro x e
    exact (neighbor x e).imp (fun a => (h.left _ a).1) (fun b => (h.right _ b).1)
  · intro x y p _ zx zy a b xp yp
    have xa := (neighbor x zx).resolve_right (fun m => (h.right _ m).2.2 a)
    have yb := (neighbor y zy).resolve_left (fun m => (h.left _ m).2.2 b)
    exact h.separate x xa y yb p xp yp
variable [Fintype V] [DecidableRel G.Adj]
lemma Sides.loss (h : Sides G z v A B) :
    G.edgeSet.ncard + A.card + B.card ≤
      (merged G z v (A ∪ B)).edgeSet.ncard + G.degree z + G.degree v := by
  classical
  let H := merged G z v (A ∪ B)
  let Z := G.neighborFinset z \ A
  let U := G.neighborFinset v
  let R := Z.image (fun x => s(z,x))
  let T := U.image (fun x => s(v,x))
  have diff : G.edgeFinset \ H.edgeFinset ⊆ R ∪ T := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_sdiff, mem_edgeFinset, mem_edgeSet] at he
      by_cases xv : x = v
      · subst x
        exact mem_union_right _ (mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr he.1, rfl⟩)
      by_cases yv : y = v
      · subst y
        exact mem_union_right _ (mem_image.mpr
          ⟨x, (G.mem_neighborFinset _ _).mpr he.1.symm, Sym2.eq_swap⟩)
      by_cases xz : x = z
      · subst x
        have ya : y ∉ A := fun a => he.2 (h.keep (mem_union_left _ a))
        exact mem_union_left _ (mem_image.mpr
          ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr he.1, ya⟩, rfl⟩)
      by_cases yz : y = z
      · subst y
        have xa : x ∉ A := fun a => he.2 (h.keep (mem_union_left _ a)).symm
        exact mem_union_left _ (mem_image.mpr
          ⟨x, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr he.1.symm, xa⟩, Sym2.eq_swap⟩)
      exact False.elim (he.2 ((merged_outside _ _ _ _ x y xz yz xv yv).mpr he.1))
  have gain : B.card ≤ (H.edgeFinset \ G.edgeFinset).card := by
    apply card_le_card_of_injOn (fun y => s(z,y))
    · intro y hy
      have new := h.keep (mem_union_right A hy)
      exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr new, fun e =>
        (h.right _ hy).2.2 (mem_edgeFinset.mp e)⟩
    · intro x _ y _ e
      exact Sym2.congr_right.mp e
  have drop := (card_le_card diff).trans (card_union_le R T)
  have sub : A ⊆ G.neighborFinset z :=
    fun x hx => (G.mem_neighborFinset _ _).mpr (h.left x hx).1
  have nz : Z.card + A.card = G.degree z := by
    rw [← card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_eq_card sub
  have nv : U.card = G.degree v := G.card_neighborFinset_eq_degree _
  have rz : R.card ≤ Z.card := card_image_le
  have tu : T.card ≤ U.card := card_image_le
  have x := card_sdiff_add_card_inter G.edgeFinset H.edgeFinset
  have y := card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  rw [inter_comm H.edgeFinset] at y
  have eg : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have eh : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  change G.edgeSet.ncard + A.card + B.card ≤ H.edgeSet.ncard + G.degree z + G.degree v
  omega
def StableAway (v : V) (E D : ℕ) : Prop :=
  ∀ H : SimpleGraph V, (cycleGraph 4).Free H → (∀ x, ¬ H.Adj v x) →
    E ≤ H.edgeSet.ncard + D →
    ∃ P : SimpleGraph V, H ≤ P ∧ (cycleGraph 4).Free P ∧ P.edgeSet.ncard ≤ E ∧
      (∀ x, ¬ P.Adj v x) ∧
      ∀ x y, x ≠ v → y ≠ v → x ≠ y → ¬ P.Adj x y → ∃ p, P.Adj x p ∧ P.Adj y p
theorem Sides.upper (h : Sides G z v A B) (hg : (cycleGraph 4).Free G)
    {E D : ℕ} (stable : StableAway v E D)
    (left : D + 2 ≤ A.card) (right : D + 2 ≤ B.card)
    (cost : G.degree z + G.degree v ≤ A.card + B.card + D + 3) :
    G.edgeSet.ncard ≤ E + 2 := by
  classical
  by_contra! extra
  let H := merged G z v (A ∪ B)
  have size : E ≤ H.edgeSet.ncard + D := by
    have loss := h.loss
    unfold H
    omega
  obtain ⟨P, sub, hp, bound, iso, diam⟩ := stable H (h.free hg) (fun _ e => e.1 rfl) size
  have ep : P.edgeSet.ncard = P.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have eh : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have eg : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have missing : (P.edgeFinset \ H.edgeFinset).card ≤ D := by
    have add := card_sdiff_add_card_eq_card (edgeFinset_mono sub)
    omega
  have gain : G.edgeFinset.card ≤ P.edgeFinset.card + 2 := by
    refine merge_bound hg hp h.different sub iso diam (merged_outside G z v (A ∪ B)) ?_
    rintro b (rfl | rfl)
    · exact ⟨A, by omega, fun x hx => ⟨h.keep (mem_union_left _ hx), (h.left x hx).1⟩⟩
    · exact ⟨B, by omega, fun x hx => ⟨h.keep (mem_union_right _ hx), (h.right x hx).1⟩⟩
  omega
end CenterMerge
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/37d1c3f588b5f3209cca (via LTS Wiki)
namespace RowColumn
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def zeroPair (x y : V) : Prop := ∀ p, G.Adj x p → ¬ G.Adj y p
open scoped Classical in
noncomputable def B (x y : V) : ℤ := if x ≠ y ∧ zeroPair G x y then 1 else 0
def C := G.adjMatrix ℤ * G.adjMatrix ℤ
noncomputable def holes (x : V) := ∑ p, B G x p
omit [Fintype V] [DecidableRel G.Adj] in
lemma B_range (x y : V) : 0 ≤ B G x y ∧ B G x y ≤ 1 := by
  unfold B
  split <;> norm_num
omit [Fintype V] [DecidableRel G.Adj] in
lemma B_comm (x y : V) : B G x y = B G y x := by
  have flip : (x ≠ y ∧ zeroPair G x y) ↔ (y ≠ x ∧ zeroPair G y x) := by
    unfold zeroPair
    constructor
    · exact fun h => ⟨h.1.symm, fun p b a => h.2 p a b⟩
    · exact fun h => ⟨h.1.symm, fun p a b => h.2 p b a⟩
  by_cases e : x ≠ y ∧ zeroPair G x y
  · simp only [B, if_pos e, if_pos (flip.mp e)]
  · simp only [B, if_neg e, if_neg (mt flip.mpr e)]
lemma C_eq (x y : V) :
    C G x y = ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) := by
  have eq : G.neighborFinset x ∩ G.neighborFinset y =
      (G.neighborFinset x).filter (fun p => G.Adj p y) := by
    ext p
    simp [adj_comm]
  rw [eq, C, adjMatrix_mul_apply]
  simp
lemma C_one (hg : (cycleGraph 4).Free G) {x y : V} (xy : x ≠ y)
    (hit : ¬ zeroPair G x y) : C G x y = 1 := by
  rw [C_eq]
  have lo : (G.neighborFinset x ∩ G.neighborFinset y).Nonempty := by
    unfold zeroPair at hit
    push Not at hit
    obtain ⟨p,a,b⟩ := hit
    exact ⟨p, by simp [a,b]⟩
  have hi : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp r hr
    simp only [mem_inter, mem_neighborFinset] at hp hr
    exact CenterMerge.unique_center hg xy hp.1 hp.2 hr.1 hr.2
  have one := card_pos.mpr lo
  omega
lemma decompose (hg : (cycleGraph 4).Free G) (x y : V) :
    C G x y + B G x y = 1 + if x = y then (G.degree x : ℤ) - 1 else 0 := by
  by_cases xy : x = y
  · subst y
    rw [C, adjMatrix_mul_self_apply_self]
    simp [B]
  rw [if_neg xy]
  by_cases gap : zeroPair G x y
  · have empty : G.neighborFinset x ∩ G.neighborFinset y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      simp only [mem_inter, mem_neighborFinset] at hp
      exact gap p hp.1 hp.2
    simp [C_eq, B, empty, xy, gap]
  · simp [C_one G hg xy gap, B, gap]
lemma commute (hg : (cycleGraph 4).Free G) {x v : V} (miss : ¬ G.Adj x v) :
    (∑ p ∈ G.neighborFinset x, B G p v) + G.degree v =
      (∑ p ∈ G.neighborFinset v, B G x p) + G.degree x := by
  have one : (∑ p ∈ G.neighborFinset x, (C G p v + B G p v)) = G.degree x := by
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun p hp => by
      have pv : p ≠ v := fun e => miss (e ▸ (G.mem_neighborFinset x p).mp hp)
      rw [decompose G hg, if_neg pv, add_zero])]
    simp
  have two : (∑ p ∈ G.neighborFinset v, (C G x p + B G x p)) = G.degree v := by
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun p hp => by
      have xp : x ≠ p := fun e => miss (e.symm ▸ ((G.mem_neighborFinset v p).mp hp).symm)
      rw [decompose G hg, if_neg xp, add_zero])]
    simp
  have same : (∑ p ∈ G.neighborFinset x, C G p v) = (∑ p ∈ G.neighborFinset v, C G x p) := by
    rw [← adjMatrix_mul_apply, ← mul_adjMatrix_apply, C, Matrix.mul_assoc]
  rw [sum_add_distrib] at one two
  omega
lemma moment_floor (hg : (cycleGraph 4).Free G) {x y : V} (xy : x ≠ y)
    (hit : ¬ zeroPair G x y) :
    (Fintype.card V : ℤ) + (G.degree x - 1 : ℤ) + (G.degree y - 1 : ℤ) ≤
      (C G * C G) x y + holes G x + holes G y := by
  have step (p : V) :
      (1 : ℤ) + (if p = x then (G.degree x : ℤ) - 1 else 0) +
        (if p = y then (G.degree y : ℤ) - 1 else 0) ≤
      C G x p * C G p y + B G x p + B G y p := by
    by_cases px : p = x
    · subst p
      rw [if_pos rfl, if_neg xy, C_one G hg xy hit, mul_one]
      have h := decompose G hg x x
      rw [if_pos rfl] at h
      linarith [(B_range G y x).1]
    by_cases py : p = y
    · subst p
      rw [if_neg px, if_pos rfl, C_one G hg xy hit, one_mul]
      have h := decompose G hg y y
      rw [if_pos rfl] at h
      linarith [(B_range G x y).1]
    have a := decompose G hg x p
    have b := decompose G hg p y
    rw [if_neg (Ne.symm px)] at a
    rw [if_neg py, B_comm G p y] at b
    rw [if_neg px, if_neg py, show C G x p = 1 - B G x p by omega,
      show C G p y = 1 - B G y p by omega]
    nlinarith [mul_nonneg (B_range G x p).1 (B_range G y p).1]
  have sum := sum_le_sum (s := Finset.univ) (fun p _ => step p)
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, if_true, Matrix.mul_apply, holes] using sum
lemma moment_ceil (hg : (cycleGraph 4).Free G) {x y : V} (xy : x ≠ y)
    (hit : ¬ zeroPair G x y) {D : ℤ} (maxdeg : ∀ v, (G.degree v : ℤ) ≤ D) :
    (C G * C G) x y +
      (∑ a ∈ G.neighborFinset x, ∑ b ∈ G.neighborFinset y, B G a b) ≤
      (G.degree x : ℤ) * G.degree y + (D - 1) := by
  have step (a : V) :
      (∑ b ∈ G.neighborFinset y, (C G a b + B G a b)) ≤
        (G.degree y : ℤ) + (D - 1) * G.adjMatrix ℤ a y := by
    simp_rw [decompose G hg]
    rw [sum_add_distrib, sum_const, sum_ite_eq, card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one]
    simp only [mem_neighborFinset, adjMatrix_apply, adj_comm]
    split
    · simpa using maxdeg a
    · simp
  have h := sum_le_sum (s := G.neighborFinset x) (fun a _ => step a)
  simp only [sum_add_distrib] at h
  have eq : (C G * C G) x y =
      ∑ a ∈ G.neighborFinset x, ∑ b ∈ G.neighborFinset y, C G a b := by
    rw [← show (∑ a ∈ G.neighborFinset x, (C G * G.adjMatrix ℤ) a y) =
        ∑ a ∈ G.neighborFinset x, ∑ b ∈ G.neighborFinset y, C G a b by
        simp only [mul_adjMatrix_apply], ← adjMatrix_mul_apply]
    simp only [C, Matrix.mul_assoc]
  rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_sum,
    ← adjMatrix_mul_apply, ← C, C_one G hg xy hit, mul_one] at h
  rwa [eq]
lemma both (x y z v : V) (zx : G.Adj z x) (vy : G.Adj v y) :
    (∑ p ∈ G.neighborFinset x, B G p v) + (∑ p ∈ G.neighborFinset y, B G z p) ≤
      (∑ p ∈ G.neighborFinset x, ∑ r ∈ G.neighborFinset y, B G p r) + 1 := by
  have a : z ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr zx.symm
  have b : v ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr vy.symm
  have part (p : V) : B G p v ≤ ∑ r ∈ G.neighborFinset y, B G p r :=
    single_le_sum (f := B G p) (fun r _ => (B_range G p r).1) b
  have h := sum_le_sum (s := (G.neighborFinset x).erase z) (fun p _ => part p)
  have left := add_sum_erase (G.neighborFinset x) (fun p => B G p v) a
  have right := add_sum_erase (G.neighborFinset x)
    (fun p => ∑ r ∈ G.neighborFinset y, B G p r) a
  linarith [(B_range G z v).2]
open scoped Classical in
lemma restricted (x v : V) (S : Finset V) (sub : S ⊆ G.neighborFinset v) (absent : x ∉ S) :
    ((S.filter (zeroPair G x)).card : ℤ) ≤ ∑ p ∈ G.neighborFinset v, B G x p := by
  calc
    _ = ∑ p ∈ S, B G x p := by
      rw [card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro p hp
      have ne : x ≠ p := fun e => absent (e.symm ▸ hp)
      simp [B, ne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => (B_range G x p).1)
open scoped Classical in
theorem row_column (hg : (cycleGraph 4).Free G) {D : ℤ} (maxdeg : ∀ v, (G.degree v : ℤ) ≤ D)
    {z v x y : V} (zx : G.Adj z x) (vy : G.Adj v y) (vx : ¬ G.Adj v x)
    (zy : ¬ G.Adj z y) (hit : ¬ zeroPair G x y) {S T : Finset V}
    (left : S ⊆ G.neighborFinset z) (right : T ⊆ G.neighborFinset v) :
    ((T.filter (zeroPair G x)).card : ℤ) + (S.filter (fun t => zeroPair G t y)).card ≤
      (G.degree x - 2 : ℤ) * (G.degree y - 2 : ℤ) + D - Fintype.card V +
        holes G x + holes G y + G.degree z + G.degree v - 2 := by
  have xy : x ≠ y := fun e => zy (e ▸ zx)
  have xt : x ∉ T := fun e => vx ((G.mem_neighborFinset _ _).mp (right e))
  have ys : y ∉ S := fun e => zy ((G.mem_neighborFinset _ _).mp (left e))
  have sym : S.filter (fun t => zeroPair G t y) = S.filter (zeroPair G y) := by
    apply filter_congr
    intro t _
    unfold zeroPair
    exact ⟨fun h p a b => h p b a, fun h p a b => h p b a⟩
  rw [sym]
  have cx := commute G hg (show ¬ G.Adj x v from fun e => vx e.symm)
  have cy := commute G hg (show ¬ G.Adj y z from fun e => zy e.symm)
  have hz : (∑ p ∈ G.neighborFinset y, B G p z) =
      ∑ p ∈ G.neighborFinset y, B G z p := sum_congr rfl (fun p _ => B_comm G p z)
  rw [hz] at cy
  linarith [restricted G x v T right xt, restricted G y z S left ys,
    both G x y z v zx vy, moment_ceil G hg xy hit maxdeg, moment_floor G hg xy hit]
def Typical (z : V) (q K M : ℕ) (x : V) : Prop :=
  q + 2 ≤ G.degree x + K ∧
    holes G x + G.degree z ≤ (q : ℤ) * (q + 1 - G.degree x : ℤ) + q + 2 + M
open scoped Classical in
theorem local_bound (hg : (cycleGraph 4).Free G) {q K M L N : ℕ}
    (order : Fintype.card V = q^2 + q + 2) (degrees : ∀ t, G.degree t ≤ q+2)
    {z v x y : V} (zx : G.Adj z x) (vy : G.Adj v y) (vx : ¬ G.Adj v x)
    (zy : ¬ G.Adj z y) (hit : ¬ zeroPair G x y) {S T : Finset V}
    (left : S ⊆ G.neighborFinset z) (right : T ⊆ G.neighborFinset v)
    (tx : Typical G z q K M x) (ty : Typical G v q L N y) :
    (T.filter (zeroPair G x)).card + (S.filter (fun t => zeroPair G t y)).card ≤
      K*L + M + N + 2 := by
  have cap : ∀ t, (G.degree t : ℤ) ≤ (q : ℤ) + 2 := by
    intro t
    exact_mod_cast degrees t
  have bound := row_column G hg cap zx vy vx zy hit left right
  rw [order] at bound
  push_cast at bound
  obtain ⟨dx,hx⟩ := tx
  obtain ⟨dy,hy⟩ := ty
  have prod : ((q : ℤ) + 2 - G.degree x) * (q + 2 - G.degree y : ℤ) ≤
      (K : ℤ) * L := mul_le_mul (by omega) (by omega) (sub_nonneg.mpr (cap y)) (by omega)
  zify
  linarith
def deficit (q : ℕ) (x : V) := q + 1 - G.degree x
def budget (q : ℕ) := ∑ x, deficit G q x
def score (q : ℕ) (z x : V) :=
  deficit G q x + ∑ p ∈ (G.neighborFinset x).erase z, deficit G q p
lemma holes_identity (hg : (cycleGraph 4).Free G) {q : ℕ}
    (order : Fintype.card V = q^2 + q + 2) (x : V) :
    holes G x = 1 + (q : ℤ) * (q + 1 - G.degree x : ℤ) +
      ∑ p ∈ G.neighborFinset x, ((q:ℤ) + 1 - G.degree p) := by
  have row (a : V) : (∑ p, G.adjMatrix ℤ a p) = (G.degree a : ℤ) := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp
  have csum : (∑ p, C G x p) = ∑ a ∈ G.neighborFinset x, (G.degree a : ℤ) := by
    simp only [C, adjMatrix_mul_apply]
    rw [sum_comm]
    simp_rw [row]
  have comb := sum_congr (rfl : (univ : Finset V) = univ) (fun p _ => decompose G hg x p)
  rw [sum_add_distrib, csum, sum_add_distrib, sum_const, card_univ, order, nsmul_eq_mul,
    mul_one, sum_ite_eq, if_pos (mem_univ x)] at comb
  push_cast at comb
  rw [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, holes]
  linarith
lemma typical_of_small (hg : (cycleGraph 4).Free G) {q L : ℕ}
    (order : Fintype.card V = q^2 + q + 2) {z x : V} (zx : G.Adj z x)
    (h : score G q z x < L) : Typical G z q L L x := by
  unfold score at h
  have low : q+2 ≤ G.degree x + L := by
    unfold deficit at h
    omega
  refine ⟨low, ?_⟩
  rw [holes_identity G hg order, ← add_sum_erase _ _ ((G.mem_neighborFinset x z).mpr zx.symm)]
  have cheap : (∑ p ∈ (G.neighborFinset x).erase z, ((q:ℤ) + 1 - G.degree p)) ≤
      ∑ p ∈ (G.neighborFinset x).erase z, (deficit G q p : ℤ) := by
    apply sum_le_sum
    intro p _
    unfold deficit
    omega
  rw [← Nat.cast_sum] at cheap
  omega
lemma score_sum (hg : (cycleGraph 4).Free G) (q : ℕ) (z : V) :
    (∑ x ∈ G.neighborFinset z, score G q z x) ≤ 2 * budget G q := by
  have dis : (G.neighborFinset z : Set V).PairwiseDisjoint
      (fun x => (G.neighborFinset x).erase z) := by
    intro x hx y hy xy
    apply Finset.disjoint_left.mpr
    intro p px py
    have a := mem_erase.mp px
    have b := mem_erase.mp py
    exact a.1 (CenterMerge.unique_center hg xy
      ((G.mem_neighborFinset x p).mp a.2) ((G.mem_neighborFinset y p).mp b.2)
      ((G.mem_neighborFinset z x).mp hx).symm ((G.mem_neighborFinset z y).mp hy).symm)
  unfold budget score
  rw [sum_add_distrib, ← sum_biUnion dis, two_mul]
  exact Nat.add_le_add (sum_le_sum_of_subset (subset_univ _)) (sum_le_sum_of_subset (subset_univ _))
def keep (q L : ℕ) (z v : V) :=
  (G.neighborFinset z).filter (fun x => x ≠ v ∧ ¬ G.Adj v x ∧ score G q z x < L)
lemma trim (hg : (cycleGraph 4).Free G) (q L : ℕ) {z v : V} (zv : z ≠ v) :
    L * G.degree z ≤ L * (keep G q L z v).card + 2 * budget G q + 2*L := by
  let bad := (G.neighborFinset z).filter (fun x => L ≤ score G q z x)
  have cost : bad.card * L ≤ 2 * budget G q := by
    calc
      _ = ∑ _ ∈ bad, L := by simp
      _ ≤ ∑ x ∈ bad, score G q z x := sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ G.neighborFinset z, score G q z x := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := score_sum G hg q z
  let C := G.neighborFinset z ∩ G.neighborFinset v
  have bound : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [C, mem_inter, mem_neighborFinset] at hx hy
    exact CenterMerge.unique_center hg zv hx.1 hx.2 hy.1 hy.2
  let A := keep G q L z v
  have cover : G.neighborFinset z ⊆ A ∪ bad ∪ insert v C := by
    intro x hx
    simp only [A, keep, bad, C, mem_union, mem_insert, mem_filter, mem_inter,
      mem_neighborFinset] at hx ⊢
    grind
  have cards : G.degree z ≤ A.card + bad.card + 2 := by
    have c := (card_le_card cover).trans (card_union_le _ _)
    have a := card_union_le A bad
    have b := card_insert_le v C
    rw [card_neighborFinset_eq_degree] at c
    omega
  have prod := Nat.mul_le_mul_left L cards
  rw [mul_add, mul_add, mul_comm L bad.card, mul_comm L 2] at prod
  unfold A at prod
  omega
open scoped Classical in
noncomputable def pairCount (S T : Finset V) :=
  ∑ y ∈ T, (S.filter (fun x => zeroPair G x y)).card
def signedWeight (q : ℕ) (x : V) := (q : ℤ) + 1 - G.degree x
def high (q : ℕ) := Finset.univ.filter (fun x => G.degree x ≥ q+2)
def incidences (S : Finset V) (y : V) := ∑ x ∈ S, G.adjMatrix ℤ x y
omit [DecidableEq V] in
lemma incidence_sum (S : Finset V) (f : V → ℤ) :
    ∑ y, incidences G S y * f y =
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y := by
  unfold incidences
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [adjMatrix_apply, neighborFinset_eq_filter, sum_filter]
omit [DecidableEq V] in
lemma incidence_first (S : Finset V) :
    ∑ y, incidences G S y = ∑ x ∈ S, (G.degree x : ℤ) := by
  simpa using incidence_sum G S (fun _ => 1)
lemma incidence_second (hg : (cycleGraph 4).Free G) (S : Finset V) :
    ∑ y, incidences G S y ^ 2 ≤ (S.card : ℤ)^2 + ∑ x ∈ S, (G.degree x : ℤ) := by
  have eq : ∑ y, incidences G S y ^ 2 = ∑ x ∈ S, ∑ w ∈ S, C G x w := by
    simp_rw [sq, incidence_sum]
    apply sum_congr rfl
    intro x _
    unfold incidences
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [C, adjMatrix_mul_apply]
    simp [adj_comm]
  have bound (x : V) (hx : x ∈ S) :
      ∑ w ∈ S, C G x w ≤ (S.card : ℤ) + G.degree x := by
    have h : ∀ w ∈ S, C G x w ≤ 1 + if x = w then (G.degree x : ℤ) else 0 := by
      intro w _
      have e := decompose G hg x w
      have a := (B_range G x w).1
      split_ifs at * <;> omega
    have s := sum_le_sum h
    simpa [sum_add_distrib, hx] using s
  rw [eq]
  have total := sum_le_sum bound
  simpa [sum_add_distrib, sq] using total
lemma weight_second (hg : (cycleGraph 4).Free G) {q : ℕ}
    (order : Fintype.card V = q^2 + q + 2) :
    ∑ y, signedWeight G q y ^ 2 ≤ (Fintype.card V : ℤ) +
      (2*(q:ℤ)+1) * ∑ y, signedWeight G q y := by
  let r := signedWeight G q
  have col (y : V) : incidences G univ y = G.degree y := by
    unfold incidences
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp [adj_comm]
  have sum := incidence_sum G univ r
  have one (x : V) : 0 ≤ 1 + (q:ℤ) * r x + ∑ y ∈ G.neighborFinset x, r y := by
    change 0 ≤ 1 + (q:ℤ) * (q + 1 - G.degree x : ℤ) +
      ∑ y ∈ G.neighborFinset x, ((q:ℤ) + 1 - G.degree y)
    rw [← holes_identity G hg order]
    exact sum_nonneg (fun y _ => (B_range G x y).1)
  have tot := sum_nonneg (s := univ) (fun x _ => one x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← mul_sum, ← sum] at tot
  have more (y : V) : incidences G univ y * r y = ((q:ℤ) + 1)*r y - r y ^ 2 := by
    rw [col]
    unfold r signedWeight
    ring
  simp_rw [more] at tot
  rw [sum_sub_distrib, ← mul_sum] at tot
  change ∑ y, (r y)^2 ≤ (Fintype.card V : ℤ) + (2*(q:ℤ)+1) * ∑ y, r y
  linarith
lemma balance {q n F H S u v w t : ℤ} (large : 64 ≤ q) (order : n = q^2 + q + 2)
    (total : F ≤ 2*q) (hpos : 0 ≤ H) (high_le : H ≤ S)
    (weight : u ≤ n + (2*q+1)*F) (count : v = (q+1)*H + S)
    (incident : q*S - H ≤ w) (pairs : t ≤ H^2 + v)
    (hsquare : 0 ≤ q^2*u - 2*q*(q*w-H*F) + q^2*t - 2*q*H*v + n*H^2) :
    S ≤ 6*q := by
  have v_bound : u ≤ 5*q^2 + 3*q + 2 := by nlinarith
  have incident_bound : q*(q-3)*S ≤ q*w-H*F := by
    nlinarith [mul_le_mul_of_nonneg_left incident (show 0 ≤ q by omega),
      mul_le_mul_of_nonneg_left total hpos]
  have incidence_bound : q^2*t - 2*q*H*v + n*H^2 ≤ q^2*(q+2)*S := by
    rw [count] at pairs ⊢
    rw [order]
    nlinarith [mul_le_mul_of_nonneg_left pairs (sq_nonneg q),
      mul_le_mul_of_nonneg_left high_le (show 0 ≤ q^2*(q+1) from mul_nonneg (sq_nonneg q) (by omega)),
      mul_nonneg (show 0 ≤ q-2 by omega) (sq_nonneg H),
      mul_nonneg (show 0 ≤ q by omega) (mul_nonneg hpos (show 0 ≤ S by omega))]
  have p : 0 < q := by omega
  have endgame : 0 ≤ q^2*(5*q^2+3*q+2-(q-8)*S) := by
    nlinarith [mul_le_mul_of_nonneg_left v_bound (sq_nonneg q),
      mul_le_mul_of_nonneg_left incident_bound p.le]
  have e := nonneg_of_mul_nonneg_right endgame (show 0 < q^2 by positivity)
  nlinarith [mul_nonneg (show 0 ≤ q-64 by omega) p.le]
lemma small_budget (hg : (cycleGraph 4).Free G) {q : ℕ} (large : 64 ≤ q)
    (order : Fintype.card V = q^2 + q + 2)
    (edges : q * (q + 1)^2 + 2 ≤ 2 * G.edgeSet.ncard) :
    budget G q ≤ 8*q := by
  let r := signedWeight G q
  let A := high G q
  let h : ℤ := A.card
  let t := incidences G A
  let S := ∑ x ∈ A, -r x
  have total : (∑ x, r x) ≤ 2*(q:ℤ) := by
    unfold r signedWeight
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, order, ← Nat.cast_sum,
      sum_degrees_eq_twice_card_edges]
    have eq : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    rw [eq] at edges
    zify at edges
    push_cast
    linarith
  have many : h ≤ S := by
    have hi : ∀ x ∈ A, (1:ℤ) ≤ -r x := by
      intro x hx
      have e : q + 2 ≤ G.degree x := (mem_filter.mp hx).2
      unfold r signedWeight
      omega
    have e := sum_le_sum hi
    simpa [h, S] using e
  have count : (∑ y, t y) = ((q:ℤ)+1)*h + S := by
    have point (x : V) : (G.degree x : ℤ) = ((q:ℤ)+1) + (-r x) := by
      unfold r signedWeight
      ring
    unfold t
    rw [incidence_first]
    simp_rw [point]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]
  have incident : (q:ℤ)*S - h ≤ ∑ y, t y * r y := by
    have pt (x : V) : (q:ℤ) * (-r x) - 1 ≤ ∑ y ∈ G.neighborFinset x, r y := by
      have zero : 0 ≤ holes G x := sum_nonneg (fun p _ => (B_range G x p).1)
      rw [holes_identity G hg order] at zero
      unfold r signedWeight
      linarith
    have eq := sum_le_sum (s := A) (fun x _ => pt x)
    unfold t
    rw [incidence_sum]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at eq
    exact eq
  have sq : 0 ≤ (q:ℤ)^2 * (∑ y, (r y)^2) -
      2*q*((q:ℤ)*(∑ y, t y * r y) - h*(∑ y, r y)) +
      (q:ℤ)^2*(∑ y, (t y)^2) - 2*q*h*(∑ y, t y) + Fintype.card V*h^2 := by
    have nn := sum_nonneg (s := (univ : Finset V))
      (fun y _ => sq_nonneg ((q:ℤ)*r y - ((q:ℤ)*t y - h)))
    have ex (y : V) : ((q:ℤ)*r y - ((q:ℤ)*t y - h)) ^ 2 =
        (q:ℤ)^2 * (r y)^2 - 2*q*((q:ℤ)*(t y*r y)-h*r y)
          + (q:ℤ)^2*(t y)^2 - 2*q*h*t y + h^2 := by ring
    simp_rw [ex] at nn
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at nn
    exact nn
  have pairs : (∑ y, (t y)^2) ≤ h^2 + ∑ y, t y := by
    conv_rhs => rhs; unfold t; rw [incidence_first]
    exact incidence_second G hg A
  have surplus : S ≤ 6*(q:ℤ) := balance (by omega) (by exact_mod_cast order)
    total (show 0 ≤ h by unfold h; positivity) many (weight_second G hg order)
    count incident pairs sq
  have part (x : V) : (deficit G q x : ℤ) = r x + if x ∈ A then -r x else 0 := by
    simp only [A, high, mem_filter, mem_univ, true_and, deficit, r, signedWeight]
    split <;> omega
  have combine : (budget G q : ℤ) = (∑ x, r x) + S := by
    unfold budget
    rw [Nat.cast_sum]
    simp_rw [part]
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  omega
def surplus (q : ℕ) (x : V) := G.degree x - (q+1)
def load (q : ℕ) (x : V) := ∑ y ∈ G.neighborFinset x, deficit G q y
lemma pays (hg : (cycleGraph 4).Free G) {q : ℕ}
    (order : Fintype.card V = q^2 + q + 2) (x : V) :
    q * surplus G q x ≤ load G q x + 1 := by
  by_cases low : G.degree x ≤ q+1
  · simp [surplus, Nat.sub_eq_zero_of_le low]
  have nn : 0 ≤ holes G x := sum_nonneg (fun y _ => (B_range G x y).1)
  rw [holes_identity G hg order] at nn
  have cost : (∑ p ∈ G.neighborFinset x, ((q:ℤ) + 1 - G.degree p)) ≤ (load G q x : ℤ) := by
    rw [load, Nat.cast_sum]
    apply sum_le_sum
    intro y _
    unfold deficit
    omega
  have eq : (surplus G q x : ℤ) = G.degree x - ((q:ℤ) + 1) := by unfold surplus; omega
  zify
  rw [eq]
  linarith
lemma nearby_high (hg : (cycleGraph 4).Free G) {q : ℕ} (large : 64 ≤ q)
    (order : Fintype.card V = q^2 + q + 2) (upper : budget G q ≤ 8*q)
    (y : V) (minimum : q/3 + 3 < G.degree y) :
    (G.neighborFinset y ∩ high G q).card ≤ 48 := by
  let A := G.neighborFinset y ∩ high G q
  have each : ∀ x ∈ A, q ≤ 3 * score G q y x := by
    intro x hx
    obtain ⟨xy,hi⟩ := mem_inter.mp hx
    have a := ((G.mem_neighborFinset y x).mp xy).symm
    have b : q + 2 ≤ G.degree x := (mem_filter.mp hi).2
    have c : 1 ≤ surplus G q x := by unfold surplus; omega
    have p := le_trans (Nat.mul_le_mul_left q c) (pays G hg order x)
    unfold load at p
    rw [← add_sum_erase _ _ ((G.mem_neighborFinset x y).mpr a)] at p
    unfold score deficit at *
    omega
  have left := sum_le_sum each
  rw [sum_const, smul_eq_mul, ← mul_sum] at left
  have right : (∑ x ∈ A, score G q y x) ≤ 2 * budget G q :=
    (sum_le_sum_of_subset inter_subset_left).trans (score_sum G hg q y)
  change A.card ≤ 48
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  omega
lemma load_total {q : ℕ} (K : ℕ) (near : ∀ y, (G.neighborFinset y ∩ high G q).card ≤ K) :
    (∑ x ∈ high G q, load G q x) ≤ K * budget G q := by
  have one (x : V) : load G q x =
      ∑ y, if G.Adj y x then deficit G q y else 0 := by
    rw [load, neighborFinset_eq_filter, sum_filter]
    simp [adj_comm]
  simp_rw [one]
  rw [sum_comm, budget, mul_sum]
  apply sum_le_sum
  intro y _
  rw [← sum_filter, sum_const, smul_eq_mul]
  have eq : (high G q).filter (G.Adj y) = G.neighborFinset y ∩ high G q := by
    ext x
    simp [and_comm]
  rw [eq]
  exact Nat.mul_le_mul_right _ (near y)
lemma bound_extra (hg : (cycleGraph 4).Free G) {q : ℕ} (large : 2048 ≤ q)
    (order : Fintype.card V = q^2 + q + 2) (upper : budget G q ≤ 8*q)
    (minimum : ∀ y, q/3 + 3 < G.degree y) :
    (∑ x ∈ high G q, surplus G q x) ≤ 385 := by
  have bound := load_total G 48 (fun y => nearby_high G hg (by omega) order upper y (minimum y))
  have each : ∀ x ∈ high G q, q * surplus G q x ≤ load G q x + surplus G q x := by
    intro x hx
    have e : q + 2 ≤ G.degree x := (mem_filter.mp hx).2
    have h := pays G hg order x
    unfold surplus at *
    omega
  have sum := sum_le_sum each
  rw [← mul_sum, sum_add_distrib] at sum
  by_contra! bad
  have low := Nat.mul_le_mul_left (q-1) (show 386 ≤ ∑ x ∈ high G q, surplus G q x by omega)
  simp only [Nat.sub_mul, one_mul] at low
  omega
omit [DecidableEq V] in
lemma deficit_total {q : ℕ} (order : Fintype.card V = q^2 + q + 2)
    (edges : q * (q + 1)^2 + 6 ≤ 2 * G.edgeSet.ncard) :
    budget G q + 4 ≤ 2*q + ∑ x ∈ high G q, surplus G q x := by
  have one (x : V) : deficit G q x + G.degree x =
      q + 1 + if G.degree x ≥ q+2 then surplus G q x else 0 := by
    unfold deficit surplus
    split <;> omega
  have total := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => one x)
  rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_add_distrib,
    sum_const, smul_eq_mul, card_univ, order, ← sum_filter] at total
  have eq : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [eq] at edges
  unfold high budget
  linarith
lemma load_pair (hg : (cycleGraph 4).Free G) {q : ℕ}
    (minimum : ∀ y, q/3 + 3 < G.degree y) {x y : V} (ne : x ≠ y) :
    load G q x + load G q y ≤ budget G q + (q - q/3) := by
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have small : (A ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    simp only [A,B,mem_inter,mem_neighborFinset] at hz hw
    exact CenterMerge.unique_center hg ne hz.1 hz.2 hw.1 hw.2
  have cap : (∑ z ∈ A ∩ B, deficit G q z) ≤ q - q/3 := by
    apply le_trans (sum_le_sum (g := fun _ => q - q/3) (fun z _ => by
      unfold deficit
      have := minimum z
      omega))
    rw [sum_const, smul_eq_mul]
    simpa using Nat.mul_le_mul_right (q-q/3) small
  unfold load
  rw [← sum_union_inter]
  exact Nat.add_le_add (sum_le_sum_of_subset (subset_univ _)) cap
theorem sharp_degree (hg : (cycleGraph 4).Free G) {q : ℕ} (large : 2048 ≤ q)
    (order : Fintype.card V = q^2 + q + 2)
    (edges : q * (q + 1)^2 + 6 ≤ 2 * G.edgeSet.ncard)
    (minimum : ∀ y, q/3 + 3 < G.degree y) :
    budget G q ≤ 2*q + 381 ∧ ∀ x, G.degree x ≤ q+2 := by
  have upper := small_budget G hg (by omega) order (by omega)
  have extra := bound_extra G hg large order upper minimum
  have total := deficit_total G order edges
  refine ⟨by omega,?_⟩
  intro x
  by_contra! bad
  have hx : q+2 ≤ G.degree x := by omega
  have sx : 2 ≤ surplus G q x := by unfold surplus; omega
  have px := le_trans (Nat.mul_le_mul_left q sx) (pays G hg order x)
  have only : high G q = {x} := by
    ext y
    simp only [high,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hx⟩
    intro hy
    by_contra ne
    have sy : 1 ≤ surplus G q y := by unfold surplus; omega
    have py := le_trans (Nat.mul_le_mul_left q sy) (pays G hg order y)
    have cost := load_pair G hg minimum ne
    omega
  rw [only, sum_singleton] at total
  have part : load G q x ≤ budget G q := sum_le_sum_of_subset (subset_univ _)
  have estimate := Nat.mul_le_mul_left (q-1) sx
  simp only [Nat.sub_mul,one_mul] at estimate
  have p := pays G hg order x
  omega
open scoped Classical in
theorem raw_sparse (hg : (cycleGraph 4).Free G) {q : ℕ} (large : 2048 ≤ q)
    (order : Fintype.card V = q^2 + q + 2)
    (upper : budget G q ≤ 2*q + 381) (degrees : ∀ t, G.degree t ≤ q+2)
    {z v : V} (zv : z ≠ v)
    {x y : V} (hx : x ∈ keep G q 64 z v) (hy : y ∈ keep G q 64 v z)
    (hit : ¬ zeroPair G x y) :
    pairCount G (G.neighborFinset z) (G.neighborFinset v) ≤ 4650*q := by
  classical
  obtain ⟨xz,_,vx,sx⟩ := mem_filter.mp hx
  obtain ⟨yv,_,zy,sy⟩ := mem_filter.mp hy
  have zx := (G.mem_neighborFinset z x).mp xz
  have vy := (G.mem_neighborFinset v y).mp yv
  have tx := typical_of_small G hg order zx sx
  have ty := typical_of_small G hg order vy sy
  let S := G.neighborFinset z
  let T := G.neighborFinset v
  let bad := T.filter (zeroPair G x) ∪ (S ∩ T)
  have row : (T.filter (zeroPair G x)).card ≤ 4226 := by
    have small := local_bound G hg order degrees zx vy vx zy hit
      (Subset.rfl : S ⊆ G.neighborFinset z) (Subset.rfl : T ⊆ G.neighborFinset v) tx ty
    omega
  have cost : bad.card ≤ 4227 := by
    have small : (S ∩ T).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [S,T,mem_inter,mem_neighborFinset] at ha hb
      exact CenterMerge.unique_center hg zv ha.1 ha.2 hb.1 hb.2
    exact (card_union_le _ _).trans (Nat.add_le_add row small)
  have one : ∀ w ∈ T, (S.filter (fun t => zeroPair G t w)).card ≤
      (if w ∈ bad then q+2 else 0) + 65 * score G q v w + 131 := by
    intro w hw
    by_cases e : w ∈ bad
    · have c : S.card ≤ q+2 := by
        rw [show S = G.neighborFinset z from rfl, card_neighborFinset_eq_degree]
        exact degrees z
      have b := (card_filter_le S (fun t => zeroPair G t w)).trans c
      rw [if_pos e]
      omega
    have zw : ¬ G.Adj z w := fun a =>
      e (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr a, hw⟩))
    have h : ¬ zeroPair G x w := fun a => e (mem_union_left _ (mem_filter.mpr ⟨hw,a⟩))
    have vw := (G.mem_neighborFinset v w).mp hw
    have tw := typical_of_small G hg order vw (Nat.lt_succ_self (score G q v w))
    have b := local_bound G hg order degrees zx vw vx zw h
      (Subset.rfl : S ⊆ G.neighborFinset z) (Subset.rfl : T ⊆ G.neighborFinset v) tx tw
    omega
  have total := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
    ← mul_sum, sum_const, smul_eq_mul] at total
  have inc : T.filter (· ∈ bad) ⊆ bad := fun _ h => (mem_filter.mp h).2
  have few := (card_le_card inc).trans cost
  have size : T.card ≤ q+2 := by
    rw [show T = G.neighborFinset v from rfl, card_neighborFinset_eq_degree]
    exact degrees v
  have pay : (∑ w ∈ T, score G q v w) ≤ 2 * budget G q := score_sum G hg q v
  unfold pairCount
  change (∑ w ∈ T, (S.filter (fun t => zeroPair G t w)).card) ≤ _
  linarith [Nat.mul_le_mul_right (q+2) few]
end RowColumn
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/1492c79b538678c1f185 (via LTS Wiki)
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : V → Finset V} {q : ℕ}
lemma pay (hn : Fintype.card V = q^2+q+1)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1) (z : V) :
    q*((F z).card - (q+1)) ≤ ∑ y ∈ F z, df q F y := by
  let T (x : V) := (F x).erase z
  have hd : (F z : Set V).PairwiseDisjoint T := by
    intro x hx y hy hne
    refine Finset.disjoint_left.mpr ?_
    intro u hu hu'
    have hz : z ∈ F x ∩ F y := mem_inter.mpr ⟨(sym _ _).mp hx,(sym _ _).mp hy⟩
    exact (mem_erase.mp hu).1 (card_le_one.mp (thin x y hne) _
      (mem_inter.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu').2⟩) _ hz)
  have hc : (F z).biUnion T ⊆ univ.erase z := by
    intro y hy
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have h := card_le_card hc
  rw [card_biUnion hd, card_erase_of_mem (mem_univ z),card_univ,hn] at h
  have ht : (∑ _y ∈ F z, q) ≤ ∑ y ∈ F z, ((T y).card + df q F y) := by
    apply sum_le_sum
    intro y hy
    unfold T df
    rw [card_erase_of_mem ((sym _ _).mp hy)]
    omega
  rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at ht
  rw [Nat.mul_sub, mul_add, mul_one, ← sq]
  omega
lemma total (hn : Fintype.card V = q^2+q+1) (hq : 100000 ≤ q)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (loss : 15*(q*(q+1)^2) ≤ 15*(∑ i, (F i).card) + q)
    (z : V) (extra : (∑ i ∈ univ.erase z, ((F i).card - (q+1))) ≤ 11) :
    15 * (∑ i, df q F i) ≤ 16*q + 195 := by
  have hpair (x : V) (_ : x ∈ (univ : Finset V)) :
      df q F x + (F x).card = q+1 + ((F x).card - (q+1)) := by unfold df; omega
  have ht := sum_congr (s₁ := (univ : Finset V)) rfl hpair
  rw [sum_add_distrib,sum_add_distrib, sum_const,smul_eq_mul,card_univ,hn,
    ← add_sum_erase univ (fun i => (F i).card - (q+1)) (mem_univ z)] at ht
  let k := (F z).card - (q+1)
  have hb : 15 * (∑ i, df q F i) ≤ 16*q + 180 + 15*k := by
    unfold k
    linarith
  have hp : q*k ≤ ∑ i, df q F i :=
    (pay hn sym thin z).trans (sum_le_sum_of_subset (subset_univ _))
  have hk : k ≤ 1 := by
    by_contra! h
    have hx : 100000*k + 2*q ≤ q*k + 200000 := by nlinarith
    linarith
  omega
lemma high_pair (hn : Fintype.card V = q^2+q+1) (hq : 100000 ≤ q)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (thin : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1)
    (lo : ∀ i, q ≤ 9*(F i).card)
    (hcost : 15*(∑ i, df q F i) ≤ 16*q+195) :
    (∀ i, (F i).card ≤ q+2) ∧ (univ.filter fun i => q+1 < (F i).card).card ≤ 1 := by
  have hi (x : V) (k : ℕ) (hk : k+q+1 ≤ (F x).card) :
      q*k ≤ ∑ y ∈ F x, df q F y :=
    (Nat.mul_le_mul_left q (show k ≤ (F x).card - (q+1) by omega)).trans (pay hn sym thin x)
  constructor
  · intro x
    by_contra! h
    have hb : q*2 ≤ ∑ i, df q F i :=
      (hi x 2 (by omega)).trans (sum_le_sum_of_subset (subset_univ _))
    omega
  · refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra hne
    have hxy : 9*(∑ z ∈ F x ∩ F y, df q F z) ≤ 8*q+9 := by
      rw [mul_sum]
      have h := sum_le_sum (s := F x ∩ F y) (f := fun z => 9 * df q F z)
        (g := fun _ => 8*q+9) (fun z _ => by unfold df; have := lo z; omega)
      rw [sum_const,smul_eq_mul] at h
      simpa only [one_mul] using h.trans (Nat.mul_le_mul_right _ (thin x y hne))
    have hu : (∑ z ∈ F x ∪ F y, df q F z) ≤ ∑ i, df q F i :=
      sum_le_sum_of_subset (subset_univ _)
    have h1 := hi x 1 (by have := (mem_filter.mp hx).2; omega)
    have h2 := hi y 1 (by have := (mem_filter.mp hy).2; omega)
    have hh : (∑ z ∈ F x ∪ F y, df q F z) + (∑ z ∈ F x ∩ F y, df q F z) =
        (∑ z ∈ F x, df q F z) + (∑ z ∈ F y, df q F z) := sum_union_inter
    omega
end Merger
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
theorem lift_completion {H : SimpleGraph V} (v : V) {q : ℕ} (he : Even q)
    (iso : ∀ x, ¬ H.Adj v x)
    (hn : Fintype.card {i // i ≠ v} = q^2+q+1)
    (M : {i // i ≠ v} → Finset {i // i ≠ v}) (hM : Patch q univ M)
    (hm : ∀ i j : {i // i ≠ v}, H.Adj i.val j.val → j ∈ M i) :
    ∃ P : SimpleGraph V, H ≤ P ∧ (cycleGraph 4).Free P ∧
      2 * P.edgeSet.ncard ≤ q * (q+1)^2 ∧ (∀ x, ¬ P.Adj v x) ∧
      ∀ x y, x ≠ v → y ≠ v → x ≠ y → ¬ P.Adj x y → ∃ p, P.Adj x p ∧ P.Adj y p := by
  let W := {i // i ≠ v}
  have sym (x y : W) := hM.symm x (mem_univ _) y (mem_univ _)
  let P : SimpleGraph V := {
    Adj := fun x y => ∃ (hx : x ≠ v) (hy : y ≠ v), x ≠ y ∧
      (⟨y,hy⟩ : W) ∈ M ⟨x,hx⟩
    symm := by
      constructor
      rintro x y ⟨hx,hy,hxy,hm⟩
      exact ⟨hy,hx,hxy.symm,(sym _ _).mp hm⟩
    loopless := ⟨by rintro x ⟨_,_,h,_⟩; exact h rfl⟩ }
  have empty (x : V) : ¬ P.Adj v x := by rintro ⟨h,_⟩; exact h rfl
  have adj (x y : W) : P.Adj x.val y.val ↔ y ∈ (M x).erase x := by
    refine ⟨?_,?_⟩
    · rintro ⟨_,_,ne,m⟩
      exact mem_erase.mpr ⟨fun e => ne (congrArg Subtype.val e.symm),m⟩
    · intro h
      obtain ⟨ne,m⟩ := mem_erase.mp h
      exact ⟨x.property,y.property,fun e => ne (Subtype.ext e.symm),m⟩
  refine ⟨P,?_,?_,?_,empty,?_⟩
  · intro x y h
    have hx : x ≠ v := fun e => iso _ (e ▸ h)
    have hy : y ≠ v := fun e => iso _ (e ▸ h.symm)
    exact ⟨hx,hy,h.ne,hm ⟨x,hx⟩ ⟨y,hy⟩ h⟩
  · rintro ⟨c⟩
    have ab := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    have bc := c.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
    have cd := c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
    have da := c.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
    let a : W := ⟨c 0, fun e => empty _ (e ▸ ab)⟩
    let b : W := ⟨c 1, fun e => empty _ (e ▸ bc)⟩
    let d : W := ⟨c 2, fun e => empty _ (e ▸ cd)⟩
    let e : W := ⟨c 3, fun h => empty _ (h ▸ da)⟩
    have ne : a ≠ d := fun h => c.injective.ne (by decide : (0 : Fin 4) ≠ 2)
      (congrArg Subtype.val h)
    have hbe : b = e := card_le_one.mp (hM.meet a (mem_univ _) d (mem_univ _) ne).le _
      (mem_inter.mpr ⟨(mem_erase.mp ((adj a b).mp ab)).2,
        (mem_erase.mp ((adj d b).mp bc.symm)).2⟩) _
      (mem_inter.mpr ⟨(mem_erase.mp ((adj a e).mp da.symm)).2,
        (mem_erase.mp ((adj d e).mp cd)).2⟩)
    exact c.injective.ne (by decide : (1 : Fin 4) ≠ 3) (congrArg Subtype.val hbe)
  · have card (i : W) : P.degree i.val = ((M i).erase i).card := by
      have hh := CriticalDegrees.sum_other v (fun j => if P.Adj i.val j then 1 else 0)
      have hn : ¬ P.Adj i.val v := fun h => empty _ h.symm
      rw [if_neg hn,add_zero,← card_filter,← card_filter,
        ← P.neighborFinset_eq_filter, P.card_neighborFinset_eq_degree] at hh
      rw [← hh]
      congr 1
      ext1 j
      exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (adj i j)
    have hsum := CriticalDegrees.sum_other v (fun x => P.degree x)
    have hz : P.degree v = 0 := by
      rw [← P.card_neighborFinset_eq_degree, P.neighborFinset_eq_filter,card_eq_zero]
      exact filter_eq_empty_iff.mpr (fun x _ => empty x)
    rw [hz,add_zero,P.sum_degrees_eq_twice_card_edges] at hsum
    rw [show P.edgeSet.ncard = P.edgeFinset.card from Set.ncard_eq_toFinset_card' _,
      ← hsum, sum_congr rfl (fun x _ => card x)]
    exact Attachment.plane_bound hM hn he
  · intro x y hx hy xy nad
    let i : W := ⟨x,hx⟩
    let j : W := ⟨y,hy⟩
    have neq : i ≠ j := fun h => xy (congrArg Subtype.val h)
    obtain ⟨w,hw⟩ := card_pos.mp
      (show 0 < (M i ∩ M j).card by rw [hM.meet i (mem_univ _) j (mem_univ _) neq]; exact zero_lt_one)
    obtain ⟨hwi,hwj⟩ := mem_inter.mp hw
    have ni : w ≠ i := fun h => nad ⟨hx,hy,xy,(sym i j).mp (h ▸ hwj)⟩
    have nj : w ≠ j := fun h => nad ⟨hx,hy,xy,(show j ∈ M i from h ▸ hwi)⟩
    exact ⟨w.val, (adj i w).mpr (mem_erase.mpr ⟨ni,hwi⟩), (adj j w).mpr (mem_erase.mpr ⟨nj,hwj⟩)⟩
end Merger
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
theorem stabilize (H : SimpleGraph V) [DecidableRel H.Adj] {z v : V}
    (hne : z ≠ v) {q : ℕ} (hq : 100000 ≤ q) (he : Even q)
    (hn : Fintype.card V = q^2+q+2) (hf : (cycleGraph 4).Free H)
    (iso : ∀ x, ¬ H.Adj v x)
    (loss : 15*(q*(q+1)^2) ≤ 15*(2*H.edgeFinset.card)+q)
    (lo : ∀ i, i ≠ v → q ≤ 9 * H.degree i)
    (extras : (∑ i ∈ univ.erase z, (H.degree i - (q+1))) ≤ 11) :
    ∃ P : SimpleGraph V, H ≤ P ∧ (cycleGraph 4).Free P ∧
      2 * P.edgeSet.ncard ≤ q * (q+1)^2 ∧ (∀ x, ¬ P.Adj v x) ∧
      ∀ x y, x ≠ v → y ≠ v → x ≠ y → ¬ P.Adj x y → ∃ p, P.Adj x p ∧ P.Adj y p := by
  let W := {i : V // i ≠ v}
  let F (i : W) := univ.filter fun j : W => H.Adj i.val j.val
  let i₀ : W := ⟨z,hne⟩
  have empty : H.degree v = 0 := by
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter,card_eq_zero]
    exact filter_eq_empty_iff.mpr (fun x _ => iso x)
  have card (i : W) : (F i).card = H.degree i.val := by
    have hh := CriticalDegrees.sum_other v (fun j => if H.Adj i.val j then 1 else 0)
    have hv : ¬ H.Adj i.val v := fun h => iso _ h.symm
    rw [if_neg hv,add_zero,← card_filter,← card_filter,
      ← H.neighborFinset_eq_filter,H.card_neighborFinset_eq_degree] at hh
    exact hh
  have order : Fintype.card W = q^2+q+1 := by
    have hh := CriticalDegrees.sum_other v (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,mul_one] at hh
    unfold W; omega
  have sym (i j : W) : i ∈ F j ↔ j ∈ F i := by simp [F, H.adj_comm]
  have irr (i : W) : i ∉ F i := by simp [F]
  have thin (i j : W) (h : i ≠ j) : (F i ∩ F j).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
    exact Subtype.ext (CenterMerge.unique_center hf (fun e => h (Subtype.ext e))
      (mem_filter.mp hx1).2 (mem_filter.mp hx2).2 (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
  have hsum : (∑ i : W, (F i).card) = 2*H.edgeFinset.card := by
    have hh := CriticalDegrees.sum_other v (fun i => H.degree i)
    rw [empty,add_zero,H.sum_degrees_eq_twice_card_edges] at hh
    exact (sum_congr rfl fun i _ => card i).trans hh
  have hl : 15*(q*(q+1)^2) ≤ 15*(∑ i : W, (F i).card)+q := hsum.symm ▸ loss
  have hex : (∑ i ∈ univ.erase i₀, ((F i).card - (q+1))) ≤ 11 := by
    have hh := CriticalDegrees.sum_other v (fun i => H.degree i - (q+1))
    rw [empty, Nat.zero_sub, add_zero, ← add_sum_erase _ _ (mem_univ i₀),
      ← add_sum_erase (univ : Finset V) _ (mem_univ z)] at hh
    simp only [card]
    change H.degree z - (q+1) + _ = _ at hh
    omega
  have hlow (i : W) : q ≤ 9*(F i).card := (card i).symm ▸ lo _ i.property
  obtain ⟨hcap,hfew⟩ := high_pair order hq sym thin hlow (total order hq sym thin hl i₀ hex)
  have hrestore : 4*((q^2+q+1)*(q+1)+20) ≤ 4*(∑ i : W, (F i).card)+5*q := by
    linarith
  obtain ⟨M, hp, sub⟩ := Trim.restore order hq he sym irr thin hcap (hfew.trans (by decide)) hrestore
  exact lift_completion v he iso order M hp (fun i j h => sub i (mem_filter.mpr ⟨mem_univ j,h⟩))
end Merger
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
open CenterMerge
variable {G : SimpleGraph V} [DecidableRel G.Adj] {z v : V} {A B : Finset V}
lemma outer_degrees (h : Sides G z v A B) (x : V) (hx : x ≠ z) (hx' : x ≠ v) :
    let H := merged G z v (A ∪ B)
    G.degree x ≤ H.degree x + 2 ∧ H.degree x ≤ G.degree x := by
  intro H
  have he (y : V) (yz : y ≠ z) (yv : y ≠ v) :
      y ∈ H.neighborFinset x ↔ y ∈ G.neighborFinset x := by
    rw [H.mem_neighborFinset,G.mem_neighborFinset]
    exact merged_outside G z v (A ∪ B) x y hx yz hx' yv
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  constructor
  · have hs : G.neighborFinset x ⊆ insert v (insert z (H.neighborFinset x)) := by
      intro y hy
      by_cases yv : y = v
      · exact mem_insert.mpr (Or.inl yv)
      by_cases yz : y = z
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl yz)))
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr ((he y yz yv).mpr hy))))
    have := (card_le_card hs).trans (card_insert_le _ _)
    have := card_insert_le z (H.neighborFinset x)
    omega
  · have hv : v ∉ H.neighborFinset x := by
      intro hv
      exact ((H.mem_neighborFinset x v).mp hv).2.1 rfl
    have old : (H.neighborFinset x).erase z ⊆ (G.neighborFinset x).erase v := by
      intro y hy
      obtain ⟨hyz,m⟩ := mem_erase.mp hy
      have hyv : y ≠ v := fun e => hv (e ▸ m)
      exact mem_erase.mpr ⟨hyv,(he y hyz hyv).mp m⟩
    by_cases hz : z ∈ H.neighborFinset x
    · have hzx : H.Adj z x := ((H.mem_neighborFinset x z).mp hz).symm
      have hxAB : x ∈ A ∪ B := by
        rcases hzx.2.2.2 with he | he | he
        · exact he.2
        · exact (hx he.1).elim
        · exact (he.1 rfl).elim
      rcases mem_union.mp hxAB with ha | hb
      · apply card_le_card
        intro y hy
        by_cases ey : y = z
        · subst y
          exact (G.mem_neighborFinset x z).mpr (h.left x ha).1.symm
        exact (he _ ey (fun e => hv (e ▸ hy))).mp hy
      · have hv' : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr (h.right x hb).1.symm
        have hle := card_le_card old
        rw [card_erase_of_mem hz,card_erase_of_mem hv'] at hle
        have := card_pos.mpr (show (G.neighborFinset x).Nonempty from ⟨v,hv'⟩)
        omega
    · exact card_le_card (fun y hy => (he _ (fun e => hz (e ▸ hy))
        (fun e => hv (e ▸ hy))).mp hy)
lemma bounds (h : Sides G z v A B) {q : ℕ} (hq : 100000 ≤ q)
    (lo : ∀ i, q < 8 * G.degree i + 60)
    (sur : (∑ i, (G.degree i - (q+1))) ≤ 11)
    (ha : q ≤ 10*A.card) (hb : q ≤ 10*B.card) :
    let H := merged G z v (A ∪ B)
    (∀ i, i ≠ v → q ≤ 9 * H.degree i) ∧
    (∑ i ∈ univ.erase z, (H.degree i - (q+1))) ≤ 11 := by
  intro H
  constructor
  · intro i hi
    by_cases hz : i = z
    · subst i
      have hu : A ∪ B ⊆ H.neighborFinset z := fun x hx =>
        (H.mem_neighborFinset z x).mpr (h.keep hx)
      have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx hx' =>
        (h.left x hx).2.2 (h.right x hx').1
      have hc := card_le_card hu
      rw [card_union_of_disjoint hd,H.card_neighborFinset_eq_degree] at hc
      omega
    have hh : G.degree i ≤ H.degree i + 2 := (outer_degrees h i hz hi).1
    have := lo i
    omega
  · refine le_trans ?_ ((sum_le_sum_of_subset (f := fun i => G.degree i - (q+1))
      (subset_univ (univ.erase z))).trans sur)
    refine sum_le_sum fun i hi => Nat.sub_le_sub_right ?_ _
    by_cases hiv : i = v
    · subst i
      rw [← H.card_neighborFinset_eq_degree]
      have he : H.neighborFinset v = ∅ := by
        ext1 x
        simp only [H.mem_neighborFinset, notMem_empty, iff_false]
        intro e
        exact e.1 rfl
      simp [he]
    exact (outer_degrees h i (mem_erase.mp hi).1 hiv).2
end Merger
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
open CenterMerge
variable {G : SimpleGraph V} [DecidableRel G.Adj] {z v : V} {A B : Finset V}
theorem no_merger (h : Sides G z v A B) {q : ℕ} (hq : 100000 ≤ q)
    (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hg : (cycleGraph 4).Free G) (edges : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (ha : q ≤ 10*A.card) (hb : q ≤ 10*B.card)
    (cost : 30*(G.degree z + G.degree v) ≤ 30*(A.card+B.card) + q) : False := by
  obtain ⟨hl,hu,hhigh,_⟩ := CriticalDegrees.uniform G q hq he hn hg edges
  have hs : (∑ i, (G.degree i - (q+1))) ≤ 11 := by
    refine le_trans ?_ hhigh
    rw [card_filter]
    refine sum_le_sum fun i _ => ?_
    have := hu i
    split <;> omega
  let H := merged G z v (A ∪ B)
  have eg : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have eh : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have loss : G.edgeSet.ncard + A.card+B.card ≤ H.edgeSet.ncard+G.degree z+G.degree v := h.loss
  have dense : 15*(q*(q+1)^2) ≤ 15*(2*H.edgeFinset.card)+q := by omega
  obtain ⟨hlo,hex⟩ := bounds h hq hl hs ha hb
  obtain ⟨P,sub,hp,pcap,iso,diam⟩ := stabilize H h.different hq he hn (h.free hg)
    (fun _ e => e.1 rfl) dense hlo hex
  have ep : P.edgeSet.ncard = P.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have missing : 30 * (P.edgeFinset \ H.edgeFinset).card ≤ q := by
    have := card_sdiff_add_card_eq_card (edgeFinset_mono sub)
    omega
  have inc : G.edgeFinset.card ≤ P.edgeFinset.card + 2 := by
    refine merge_bound hg hp h.different sub iso diam (merged_outside G z v (A ∪ B)) ?_
    rintro b (rfl | rfl)
    · exact ⟨A, by omega, fun x hx => ⟨h.keep (mem_union_left _ hx), (h.left x hx).1⟩⟩
    · exact ⟨B, by omega, fun x hx => ⟨h.keep (mem_union_right _ hx), (h.right x hx).1⟩⟩
  omega
end Merger
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
open CenterMerge RowColumn
variable {G : SimpleGraph V} [DecidableRel G.Adj] {z v : V} {q : ℕ}
lemma hit (hg : (cycleGraph 4).Free G) (hq : 100000 ≤ q) (he : Even q)
    (hn : Fintype.card V = q^2+q+2) (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (hne : z ≠ v) :
    ∃ x ∈ keep G q 256 z v, ∃ y ∈ keep G q 256 v z, ¬ zeroPair G x y := by
  obtain ⟨hl,_,_,hm⟩ := CriticalDegrees.uniform G q hq he hn hg hedge
  change budget G q ≤ 2*q+7 at hm
  have ha := trim G hg q 256 hne
  have hb := trim G hg q 256 hne.symm
  have hz := hl z
  have hv := hl v
  by_contra! h
  have sides : Sides G z v (keep G q 256 z v) (keep G q 256 v z) := by
    refine ⟨hne,?_,?_,h⟩
    · intro x hx
      obtain ⟨hz,hv,hx,_⟩ := mem_filter.mp hx
      exact ⟨(G.mem_neighborFinset _ _).mp hz,hv,hx⟩
    · intro y hy
      obtain ⟨hv,hz,hy,_⟩ := mem_filter.mp hy
      exact ⟨(G.mem_neighborFinset _ _).mp hv,hz,hy⟩
  exact no_merger sides hq he hn hg hedge (by omega) (by omega) (by omega)
lemma move_hit (hg : (cycleGraph 4).Free G) (hq : 2000000 ≤ q)
    (hn : Fintype.card V = q^2+q+2) (hl : ∀ i, q < 8 * G.degree i+60)
    (hu : ∀ i, G.degree i ≤ q+2) (hm : budget G q ≤ 2*q+7)
    (hne : z ≠ v)
    {x y : V} (hx : x ∈ keep G q 256 z v) (hy : y ∈ keep G q 256 v z)
    (hxy : ¬ zeroPair G x y) :
    ∃ t ∈ keep G q 64 v z, ¬ zeroPair G x t := by
  obtain ⟨hxz,_,hvx,hsx⟩ := mem_filter.mp hx
  obtain ⟨hyv,_,hzy,hsy⟩ := mem_filter.mp hy
  have zx := (G.mem_neighborFinset z x).mp hxz
  have vy := (G.mem_neighborFinset v y).mp hyv
  have h := local_bound G hg hn hu zx vy hvx hzy hxy
    (Finset.Subset.refl (G.neighborFinset z)) (Finset.Subset.refl (G.neighborFinset v))
    (typical_of_small G hg hn zx hsx) (typical_of_small G hg hn vy hsy)
  have ht := trim G hg q 64 hne.symm
  have hf := hl v
  by_contra! hh
  have sub : keep G q 64 v z ⊆ (G.neighborFinset v).filter (zeroPair G x) :=
    fun t m => mem_filter.mpr ⟨(mem_filter.mp m).1,hh t m⟩
  have := card_le_card sub
  omega
theorem linear (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : 2000000 ≤ q)
    (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hg : (cycleGraph 4).Free G) (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (z v : V) (hne : z ≠ v) :
    pairCount G (G.neighborFinset z) (G.neighborFinset v) ≤ 4650*q := by
  obtain ⟨hl,hu,_,hm⟩ := CriticalDegrees.uniform G q (by omega) he hn hg hedge
  change budget G q ≤ 2*q+7 at hm
  obtain ⟨x,hx,y,hy,hxy⟩ := hit hg (by omega) he hn hedge hne
  obtain ⟨t,ht,hxt⟩ := move_hit hg hq hn hl hu hm hne hx hy hxy
  have ht' : t ∈ keep G q 256 v z := by
    obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h1,h2,h3,by omega⟩
  have htx : ¬ zeroPair G t x := fun h => hxt (fun i a b => h i b a)
  obtain ⟨s,hs,hts⟩ := move_hit hg hq hn hl hu hm hne.symm ht' hx htx
  exact raw_sparse G hg (by omega) hn (by omega) hu hne hs ht
    (fun h => hts (fun i a b => h i b a))
end Merger
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/b6a69f9e8b097871d06f (via LTS Wiki)
namespace OpenPaths
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {u v : V}
abbrev C := cycleGraph 4
def turn (i j x : Fin 4) : Fin 4 := i + (i - j) * x
def undo (i j x : Fin 4) : Fin 4 := (i - j) * (x - i)
lemma turn_spec : ∀ i j : Fin 4, C.Adj i j →
    turn i j 0 = i ∧ turn i j 3 = j ∧
    (∀ x, undo i j (turn i j x) = x) ∧ (∀ x, turn i j (undo i j x) = x) ∧
    (∀ x y, C.Adj (turn i j x) (turn i j y) ↔ C.Adj x y) := by
  decide
lemma orient (hg : C.Free G) (c : C.Copy (G ⊔ edge u v)) :
    ∃ d : C.Copy (G ⊔ edge u v), d.toSubgraph = c.toSubgraph ∧
      d 0 = u ∧ d 3 = v ∧ G.Adj u (d 1) ∧ G.Adj (d 1) (d 2) ∧ G.Adj (d 2) v := by
  have hit : ∃ i j, C.Adj i j ∧ c i = u ∧ c j = v := by
    by_contra no
    apply hg
    refine ⟨⟨⟨c, ?_⟩, c.injective⟩⟩
    intro i j ij
    rcases (show G.Adj (c i) (c j) ∨ (edge u v).Adj (c i) (c j) from
      c.toHom.map_adj ij) with old | new
    · exact old
    rcases ((edge_adj _ _ _ _).mp new).1 with h | h
    · exact False.elim (no ⟨i,j,ij,h⟩)
    · exact False.elim (no ⟨j,i,ij.symm,h.2,h.1⟩)
  obtain ⟨i,j,ij,iu,jv⟩ := hit
  obtain ⟨zero,three,li,ri,adj⟩ := turn_spec i j ij
  let e : C ≃g C := ⟨⟨turn i j, undo i j, li, ri⟩, fun {x y} => adj x y⟩
  let d := c.comp e.toCopy
  have du : d 0 = u := by
    change c (turn i j 0) = u
    rwa [zero]
  have dv : d 3 = v := by
    change c (turn i j 3) = v
    rwa [three]
  have old : ∀ x y, C.Adj x y → x ≠ 3 → y ≠ 3 → G.Adj (d x) (d y) := by
    intro x y xy x3 y3
    rcases (show G.Adj (d x) (d y) ∨ (edge u v).Adj (d x) (d y) from
      d.toHom.map_adj xy) with a | b
    · exact a
    rcases ((edge_adj _ _ _ _).mp b).1 with h | h
    · exact False.elim (y3 (d.injective (h.2.trans dv.symm)))
    · exact False.elim (x3 (d.injective (h.1.trans dv.symm)))
  refine ⟨d, ?_, du, dv, by simpa only [du] using old 0 1 (by decide) (by decide) (by decide),
    old 1 2 (by decide) (by decide) (by decide), ?_⟩
  · change Subgraph.map (c.toHom.comp e.toHom) ⊤ = Subgraph.map c.toHom ⊤
    rw [Subgraph.map_comp, Subgraph.map_iso_top]
  · rcases (show G.Adj (d 2) (d 3) ∨ (edge u v).Adj (d 2) (d 3) from
      d.toHom.map_adj (show C.Adj 2 3 by decide)) with h | h
    · simpa only [dv] using h
    rcases ((edge_adj _ _ _ _).mp h).1 with a | b
    · exact absurd (d.injective (a.1.trans du.symm)) (by decide)
    · exact absurd (d.injective (b.1.trans dv.symm)) (by decide)
def TwoRoutes (G : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v →
    ∃ a b x y, a ≠ x ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧
      G.Adj u x ∧ G.Adj x y ∧ G.Adj y v
def TwoCopies (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    extremalNumber n C < G.edgeFinset.card →
      2 ≤ {H : G.Subgraph | Nonempty (H.coe ≃g C)}.ncard
theorem routes {n : ℕ} (all : TwoCopies n) {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hf : C.Free F) (tight : F.edgeFinset.card = extremalNumber n C) : TwoRoutes F := by
  classical
  intro u v uv miss
  let H := F ⊔ edge u v
  have many : 2 ≤ {K : H.Subgraph | Nonempty (K.coe ≃g C)}.ncard := by
    apply all H
    rw [← tight]
    apply Nat.lt_of_succ_le
    apply le_of_eq
    symm
    exact @card_edgeFinset_sup_edge _ F u v _ _ H.fintypeEdgeSet miss uv
  obtain ⟨L, ⟨e⟩, R, ⟨f⟩, lr⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp many
  obtain ⟨c, hc⟩ : ∃ c : C.Copy H, c.toSubgraph = L := by
    change L ∈ Set.range (Copy.toSubgraph (A := C) (B := H))
    rw [Copy.range_toSubgraph]
    exact ⟨e.symm⟩
  obtain ⟨d, hd⟩ : ∃ d : C.Copy H, d.toSubgraph = R := by
    change R ∈ Set.range (Copy.toSubgraph (A := C) (B := H))
    rw [Copy.range_toSubgraph]
    exact ⟨f.symm⟩
  obtain ⟨a, ac, au, av, ua, aa, va⟩ := orient hf c
  obtain ⟨b, bd, bu, bv, ub, bb, vb⟩ := orient hf d
  refine ⟨a 1,a 2,b 1,b 2,?_,ua,aa,va,ub,bb,vb⟩
  intro eq
  have nv : a 1 ≠ v := fun h => absurd (a.injective (h.trans av.symm)) (by decide)
  rw [← eq] at bb
  have eq2 := CenterMerge.unique_center hf nv aa va.symm bb vb.symm
  have same : a = b := by
    apply Copy.ext
    intro i
    fin_cases i
    · exact au.trans bu.symm
    · exact eq
    · exact eq2
    · exact av.trans bv.symm
  exact lr ((ac.trans hc).symm.trans ((congrArg Copy.toSubgraph same).trans (bd.trans hd)))
def IndependentAt (G : SimpleGraph V) (u : V) : Prop :=
  ∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y
lemma remove_new {x y t : V} (a : x ≠ t) (b : y ≠ t)
    (h : (G ⊔ edge t u).Adj x y) : G.Adj x y := by
  rcases (show G.Adj x y ∨ (edge t u).Adj x y from h) with e | e
  · exact e
  rcases ((edge_adj _ _ _ _).mp e).1 with h | h
  · exact False.elim (a h.1)
  · exact False.elim (b h.2)
lemma new_at {x t : V} (h : (G ⊔ edge t u).Adj t x) : G.Adj t x ∨ x = u := by
  rcases (show G.Adj t x ∨ (edge t u).Adj t x from h) with e | e
  · exact Or.inl e
  rcases (edge_adj _ _ _ _).mp e with ⟨h | h, ne⟩
  · exact Or.inr h.2
  · exact False.elim (ne h.2.symm)
lemma attach {t x y : V} (hg : C.Free G) (isolated : ∀ a, ¬ G.Adj t a)
    (ind : IndependentAt G u) (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y) :
    C.Free (G ⊔ edge t u ⊔ edge t x) ∧ ¬ TwoRoutes (G ⊔ edge t u ⊔ edge t x) := by
  have ut : u ≠ t := fun e => isolated x (e ▸ ux)
  have xt : x ≠ t := fun e => isolated u (e ▸ ux.symm)
  have yt : y ≠ t := fun e => isolated u (e ▸ uy.symm)
  have tip : ∀ a, (G ⊔ edge t u).Adj t a → a = u :=
    fun a e => (new_at e).resolve_left (isolated a)
  have free : C.Free (G ⊔ edge t u) := by
    rintro ⟨c⟩
    obtain ⟨d,_,_,_,first,_⟩ := orient hg c
    exact isolated _ first
  constructor
  · rintro ⟨c⟩
    obtain ⟨d,_,d0,_,a,b,e⟩ := orient free c
    have dt : d 2 ≠ t := fun eq => absurd (d.injective (eq.trans d0.symm)) (by decide)
    rw [tip _ a] at b
    exact ind _ _ (remove_new ut dt b) ux (remove_new dt xt e)
  · intro two
    have miss : ¬ (G ⊔ edge t u ⊔ edge t x).Adj t y := by
      intro e
      exact xy ((new_at e).resolve_left (fun a => uy.ne (tip y a).symm)).symm
    have must : ∀ a b, (G ⊔ edge t u ⊔ edge t x).Adj t a →
        (G ⊔ edge t u ⊔ edge t x).Adj a b → (G ⊔ edge t u ⊔ edge t x).Adj b y → a = x := by
      intro a b ta ab by'
      rcases new_at ta with old | hit
      · have bt : b ≠ t := fun eq => miss (eq ▸ by')
        rw [tip a old] at ab
        exact False.elim (ind _ _ (remove_new ut bt (remove_new ut bt ab)) uy
          (remove_new bt yt (remove_new bt yt by')))
      · exact hit
    obtain ⟨a,b,c,d,ac,ta,ab,by',tc,cd,dy⟩ := two t y yt.symm miss
    exact ac ((must a b ta ab by').trans (must c d tc cd dy).symm)
variable {W : Type*}
lemma padding (hg : C.Free G) (f : V ↪ W) : C.Free (G.map f) := by
  rintro ⟨c⟩
  have pre : ∀ i, ∃ x, f x = c i := by
    intro i
    obtain ⟨j, ij⟩ := (show ∀ i, ∃ j, C.Adj i j by decide) i
    obtain ⟨x, _, _, e, _⟩ := (map_adj f G _ _).mp (c.toHom.map_adj ij)
    exact ⟨x, e⟩
  choose p hp using pre
  apply hg
  refine ⟨⟨⟨p, ?_⟩, ?_⟩⟩
  · intro i j ij
    apply (map_adj_apply (f := f)).mp
    rw [hp, hp]
    exact c.toHom.map_adj ij
  · intro i j h
    exact c.injective ((hp i).symm.trans ((congrArg f h).trans (hp j)))
lemma pad_independent (ind : IndependentAt G u) (f : V ↪ W) :
    IndependentAt (G.map f) (f u) := by
  intro x y a b e
  obtain ⟨i,x',hi,fu,rfl⟩ := (map_adj f G _ _).mp a
  obtain ⟨j,y',hj,gu,rfl⟩ := (map_adj f G _ _).mp b
  rw [f.injective fu] at hi
  rw [f.injective gu] at hj
  exact ind _ _ hi hj (map_adj_apply.mp e)
lemma add_one [Finite V] (miss : ¬ G.Adj u v) (uv : u ≠ v) :
    (G ⊔ edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne uv, Set.union_comm, Set.singleton_union]
  exact Set.ncard_insert_of_notMem (show s(u,v) ∉ G.edgeSet from miss)
lemma strict {n : ℕ} (all : TwoCopies n) {F : SimpleGraph (Fin n)}
    (free : C.Free F) (one : ¬ TwoRoutes F) :
    F.edgeSet.ncard < extremalNumber n C := by
  classical
  have upper := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_fin] at upper
  have eq : F.edgeSet.ncard = F.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [eq]
  exact lt_of_le_of_ne upper (fun h => one (routes all free h))
theorem split_bound [Fintype V] {n : ℕ} (all : TwoCopies n)
    (hn : Fintype.card V + 1 = n) (hg : C.Free G) {x y : V}
    (ind : IndependentAt G u) (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y) :
    G.edgeSet.ncard + 3 ≤ extremalNumber n C := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Option V) = n by
    rw [Fintype.card_option, hn])
  let f : V ↪ Fin n := ⟨fun a => e (some a), fun _ _ h => Option.some.inj (e.injective h)⟩
  let t := e none
  have outside (a : V) : t ≠ f a := fun h => by cases (show (none : Option V) = some a from e.injective h)
  have isolated : ∀ a, ¬ (G.map f).Adj t a := by
    intro a ta
    obtain ⟨z,_,_,zt,_⟩ := (map_adj f G _ _).mp ta
    exact outside _ zt.symm
  have miss : ¬ (G.map f ⊔ edge t (f u)).Adj t (f x) := by
    intro a
    exact ux.ne (f.injective ((new_at a).resolve_left (isolated _)).symm)
  obtain ⟨free, one⟩ := attach (padding hg f) isolated (pad_independent ind f)
    (map_adj_apply.mpr ux) (map_adj_apply.mpr uy) (f.injective.ne xy)
  have bound := strict all free one
  rw [add_one miss (outside x), add_one (isolated _) (outside u),
    edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective] at bound
  omega
end OpenPaths
namespace AffinePlane
open SimpleGraph Finset OpenPaths
variable {K : Type*} [Field K]
abbrev Pt (K : Type*) := (K × K) ⊕ Option K
def inc : Pt K → Pt K → Prop
  | .inl (a,b), .inl (c,d) => a * c = b + d
  | .inl (a,_), .inr (some c) => a = c
  | .inr (some c), .inl (a,_) => a = c
  | .inr none, .inr _ => True
  | .inr _, .inr none => True
  | _, _ => False
lemma flip {x y : Pt K} (h : inc x y) : inc y x := by
  rcases x with ⟨a,b⟩ | (_ | c) <;> rcases y with ⟨p,q⟩ | (_ | r) <;>
    simp [inc] at h ⊢ <;> first | exact h | simpa [mul_comm, add_comm] using h
lemma affine_unique {a b c d p q r s : K} (ap : a*p = b+q) (cp : c*p = d+q)
    (ar : a*r = b+s) (cr : c*r = d+s) : (a=c ∧ b=d) ∨ (p=r ∧ q=s) := by
  have h : (a-c)*(p-r) = 0 := by linear_combination ap - cp - ar + cr
  rcases mul_eq_zero.mp h with eq | eq
  · have ac := sub_eq_zero.mp eq
    rw [ac] at ap
    exact Or.inl ⟨ac, add_right_cancel (ap.symm.trans cp)⟩
  · have pr := sub_eq_zero.mp eq
    rw [pr] at ap
    exact Or.inr ⟨pr, add_left_cancel (ap.symm.trans ar)⟩
set_option maxHeartbeats 1000000 in
lemma unique {x y p q : Pt K} :
    inc x p → inc y p → inc x q → inc y q → x=y ∨ p=q := by
  rcases x with ⟨a,b⟩ | (_ | k) <;> rcases y with ⟨c,d⟩ | (_ | l) <;>
    rcases p with ⟨e,f⟩ | (_ | m) <;> rcases q with ⟨g,h⟩ | (_ | n) <;>
    simp [inc] <;> first | exact affine_unique | grind
def plane (K : Type*) [Field K] : SimpleGraph (Pt K) where
  Adj x y := inc x y ∧ x ≠ y
  symm := ⟨fun _ _ e => ⟨flip e.1, e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
lemma plane_free : C.Free (plane K) := by
  rintro ⟨d⟩
  have a := d.toHom.map_adj (show C.Adj 0 1 by decide)
  have b := d.toHom.map_adj (show C.Adj 2 1 by decide)
  have c := d.toHom.map_adj (show C.Adj 0 3 by decide)
  have e := d.toHom.map_adj (show C.Adj 2 3 by decide)
  rcases unique a.1 b.1 c.1 e.1 with eq | eq <;> exact absurd (d.injective eq) (by decide)
def pointOn : Pt K → Option K → Pt K
  | .inl (a,b), some c => .inl (c,a*c-b)
  | .inl (a,_), none => .inr (some a)
  | .inr (some a), some b => .inl (a,b)
  | .inr (some _), none => .inr none
  | .inr none, i => .inr i
lemma pointOn_inj (x : Pt K) : Function.Injective (pointOn x) := by
  rintro ( _ | r) ( _ | s) <;> rcases x with ⟨a,b⟩ | (_ | c) <;> simp [pointOn]
  exact fun h _ => h
lemma pointOn_inc (x : Pt K) (r : Option K) : inc x (pointOn x r) := by
  rcases x with ⟨a,b⟩ | (_ | c) <;> cases r <;> simp [inc, pointOn]
lemma independent : IndependentAt (plane K) (.inr none) := by
  rintro (⟨a,b⟩ | (_ | c)) (⟨p,q⟩ | (_ | r)) <;> simp [plane, inc]
variable [Fintype K]
omit [Field K] in
lemma pt_count : Fintype.card (Pt K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [Pt, pow_two, add_assoc]
lemma plane_size [CharP K 2] :
    Fintype.card K * (Fintype.card K + 1) ^ 2 ≤ 2 * (plane K).edgeSet.ncard := by
  classical
  let q := Fintype.card K
  let S := Finset.univ.filter fun x : Pt K => inc x x
  have small : S.card ≤ q + 1 := by
    let T := Finset.univ.image fun b : K => (Sum.inl (0,b) : Pt K)
    have sub : S ⊆ insert (.inr none) T := by
      rintro (⟨a,b⟩ | (_ | c)) hx
      · have h : a * a = b + b := (mem_filter.mp hx).2
        rw [CharTwo.add_self_eq_zero] at h
        have eq : a = 0 := mul_self_eq_zero.mp h
        subst a
        exact mem_insert_of_mem (mem_image.mpr ⟨b, mem_univ _, rfl⟩)
      · exact mem_insert_self _ _
      · exact False.elim ((mem_filter.mp hx).2)
    have ub : T.card ≤ q := card_image_le.trans (le_of_eq (card_univ : Finset.univ.card = Fintype.card K))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ub _))
  have row (x : Pt K) :
      q + 1 ≤ (plane K).degree x + if inc x x then 1 else 0 := by
    let L := Finset.univ.filter (inc x)
    have lower : q + 1 ≤ L.card := by
      have inj : (Finset.univ : Finset (Option K)).card ≤ L.card := by
        apply card_le_card_of_injOn (pointOn x)
        · exact fun i _ => mem_filter.mpr ⟨mem_univ _, pointOn_inc x i⟩
        · exact (pointOn_inj x).injOn
      rw [card_univ, Fintype.card_option] at inj
      exact inj
    have eq : L.erase x = (plane K).neighborFinset x := by
      ext y
      rw [mem_neighborFinset]
      simp [L, plane, and_comm, ne_comm]
    rw [← card_neighborFinset_eq_degree, ← eq]
    by_cases abs : inc x x
    · have h : x ∈ L := mem_filter.mpr ⟨mem_univ _,abs⟩
      rwa [if_pos abs, card_erase_add_one h]
    · have h : x ∉ L := fun m => abs (mem_filter.mp m).2
      rwa [if_neg abs, erase_eq_of_notMem h, add_zero]
  have count := Finset.sum_le_sum (s := univ) (fun x _ => row x)
  rw [sum_const, card_univ, pt_count, smul_eq_mul, sum_add_distrib,
    sum_degrees_eq_twice_card_edges, ← card_filter] at count
  have graph : (plane K).edgeSet.ncard = (plane K).edgeFinset.card :=
    Set.ncard_eq_toFinset_card' _
  have identity : (q ^ 2 + q + 1) * (q + 1) = q * (q + 1) ^ 2 + (q + 1) := by ring
  change (q ^ 2 + q + 1) * (q + 1) ≤ 2 * (plane K).edgeFinset.card + S.card at count
  change q * (q+1)^2 ≤ 2 * (plane K).edgeSet.ncard
  omega
end AffinePlane
namespace CriticalOrders
open SimpleGraph Filter OpenPaths AffinePlane CenterMerge Finset
def size (q : ℕ) := q ^ 2 + q + 2
def cap (q : ℕ) := q * (q + 1) ^ 2 / 2
theorem excess_field (K : Type*) [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (hq : Fintype.card K = q) (all : TwoCopies (size q)) :
    cap q + 3 ≤ extremalNumber (size q) C := by
  have hn : Fintype.card (Pt K) + 1 = size q := by
    rw [pt_count, hq]
    unfold size
    omega
  let x : Pt K := .inr (some 0)
  let y : Pt K := .inr (some 1)
  have ux : (plane K).Adj (.inr none) x := ⟨trivial, by simp [x]⟩
  have uy : (plane K).Adj (.inr none) y := ⟨trivial, by simp [y]⟩
  have xy : x ≠ y := by simp [x,y]
  have bound := split_bound all hn plane_free independent ux uy xy
  have lower := plane_size (K := K)
  rw [hq] at lower
  unfold cap
  omega
theorem excess {k : ℕ} (positive : 0 < k) (all : TwoCopies (size (4^k))) :
    cap (4^k) + 3 ≤ extremalNumber (size (4^k)) C := by
  classical
  let K := GaloisField 2 (2*k)
  let _ : Fintype K := Fintype.ofFinite K
  refine excess_field K ?_ all
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2*k) (by omega), pow_mul]
  rfl
end CriticalOrders
end

section
-- uses note #2458916
-- uses note #2458927
-- Source: https://wiki.lefttosolve.com/api/lemmas/cf62a0aba80fef5fccfa (via LTS Wiki)
open Matrix Finset
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
def J : Matrix V V ℚ := Matrix.of fun _ _ => 1
variable (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ)
def B := J + diagonal (fun x => q - r x) - A * A
def s (i : V) : ℚ := ∑ j, A i j * r j
variable (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, (∑ j, A i j) = q + 1 - r i)
include sym row
theorem commutator (i j : V) :
    (A * B A r q) i j - (B A r q * A) i j =
      (r j - r i) * (1 - A i j) := by
  have col : (∑ k, A k j) = q + 1 - r j := by
    simpa only [fun k => sym j k] using row j
  have aj : (A * (J (V := V))) i j = q + 1 - r i := by simp [mul_apply, J, row]
  have ja : ((J (V := V)) * A) i j = q + 1 - r j := by simp [mul_apply, J, col]
  simp only [B, mul_sub, sub_mul, mul_add, add_mul, Matrix.sub_apply,
    Matrix.add_apply, aj, ja, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
  ring
variable (l : ℚ) (size : (Fintype.card V : ℚ) = q^2 + q + 1 + l)
include size
theorem column (i j : V) :
    ((J (V := V)) * B A r q) i j = l + q * r j + s A r j := by
  have ja (k : V) : ((J (V := V)) * A) i k = q + 1 - r k := by
    simp only [mul_apply, J, of_apply, one_mul, fun x => sym x k]
    exact row k
  have jaa : ((J (V := V)) * A * A) i j = (q + 1) * (q + 1 - r j) - s A r j := by
    rw [Matrix.mul_apply]
    simp only [ja, fun k => sym k j, sub_mul, sum_sub_distrib, ← Finset.mul_sum,
      row, s, fun k => mul_comm (r k) (A j k)]
  have jj : ((J (V := V)) * (J (V := V))) i j = q^2 + q + 1 + l := by simp [J, Matrix.mul_apply, size]
  simp only [B, mul_sub, mul_add, ← mul_assoc, Matrix.sub_apply, Matrix.add_apply,
    jaa, jj, Matrix.mul_diagonal]
  simp only [J, of_apply]
  ring
theorem product (i j : V) (ne : i ≠ j) :
    (A * B A r q * A) i j + (B A r q * B A r q) i j +
      (A * diagonal r * A) i j =
    (q - r i - r j) * B A r q i j + l + s A r i + s A r j + r i * r j := by
  have aa : (A * A) i j = 1 - B A r q i j := by
    simp [B, J, ne]
  have ab : A * A + B A r q = J + diagonal (fun x => q - r x) := by
    unfold B
    abel
  have tot : (A * A * B A r q) i j + (B A r q * B A r q) i j =
      l + q * r j + s A r j + (q - r i) * B A r q i j := by
    rw [← Matrix.add_apply, ← add_mul, ab, add_mul, Matrix.add_apply,
      column A r q sym row l size, Matrix.diagonal_mul]
  have inter : (A * B A r q * A) i j =
      (A * A * B A r q) i j - ((q + 1 - r i) * r j - s A r i -
      ((A * A) i j * r j - (A * diagonal r * A) i j)) := by
    rw [mul_assoc, mul_assoc A A]
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => lhs; rw [Matrix.mul_apply]
    simp_rw [show ∀ k, (B A r q * A) k j =
        (A * B A r q) k j - (r j - r k) * (1 - A k j) from fun k =>
          by rw [← commutator A r q sym row k j]; abel]
    have dr : (A * diagonal r * A) i j = ∑ k, A i k * r k * A k j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    rw [dr]
    simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
      Matrix.mul_apply, s, ← mul_assoc, fun k => mul_right_comm (A i k) (r j) (A k j),
      ← Finset.sum_mul, row]
  rw [inter, aa]
  linear_combination tot
end Defect
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ)
theorem charge (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, (∑ j, A i j) = q + 1 - r i)
    (size : (Fintype.card V : ℚ) = q^2 + q + 1 + 1)
    (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (nonneg : ∀ i j, 0 ≤ B A r q i j) (low : ∀ i, -2 ≤ r i)
    (T : Finset V) (v y a : V) (mem : v ∈ T) (edge : A a v = 1)
    (avoid : ∀ k ∈ T, A y k = 0) (pos : 0 ≤ r y)
    (ne : y ≠ a) (hit : B A r q y a = 0) :
    (B A r q * A) y v ≤
      (∑ k ∈ univ.filter (fun k => k ∉ T ∧ A a k = 1), max (r k) 0)
      + T.card * r y + 3 + s A r y + r y * r a := by
  have ha (i j : V) : 0 ≤ A i j := by rcases bit i j with h|h <;> simp [h]
  have ba (k : V) : 0 ≤ (B A r q * A) y k :=
    sum_nonneg fun j _ => mul_nonneg (nonneg y j) (ha j k)
  have ab (k : V) : 0 ≤ (A * B A r q) y k :=
    sum_nonneg fun j _ => mul_nonneg (ha y j) (nonneg j k)
  have bb : 0 ≤ (B A r q * B A r q) y a :=
    sum_nonneg fun j _ => mul_nonneg (nonneg y j) (nonneg j a)
  have aa : (A * A) y a = 1 := by
    simp [B, J, ne] at hit
    linarith
  have diag : -2 ≤ (A * diagonal r * A) y a := by
    calc
      -2 = -2 * (A * A) y a := by rw [aa, mul_one]
      _ ≤ _ := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        apply sum_le_sum
        intro k _
        rw [Matrix.mul_diagonal]
        have le := mul_le_mul_of_nonneg_right (low k) (mul_nonneg (ha y k) (ha k a))
        linarith
  have key (k : V) :
      A a k * r k + (if k = v then (B A r q * A) y v else 0) ≤
      (A * B A r q) y k * A k a + (if k ∈ T then r y else 0) +
        (if k ∉ T ∧ A a k = 1 then max (r k) 0 else 0) := by
    rw [sym k a]
    by_cases hk : k ∈ T
    · have eq := commutator A r q sym row y k
      rw [avoid k hk, sub_zero, mul_one] at eq
      by_cases kv : k = v
      · subst k
        simp only [mem, edge, if_true, not_true_eq_false, false_and, if_false]
        linarith
      · rcases bit a k with zero | one
        · simp [zero, kv, hk, pos]
        · simp [one, kv, hk]
          linarith [ba k]
    · have kv : k ≠ v := fun h => hk (h.symm ▸ mem)
      rcases bit a k with zero | one
      · simp [zero, kv, hk]
      · simp [one, kv, hk]
        exact le_trans (le_max_left _ _) (le_add_of_nonneg_left (ab k))
  have ks := sum_le_sum (s := univ) (fun k _ => key k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (mem_univ _), ← Finset.sum_filter,
      ← Finset.sum_filter] at ks
  have ft : univ.filter (fun k => k ∈ T) = T := by ext; simp
  rw [ft, sum_const, nsmul_eq_mul] at ks
  have eq := product A r q sym row 1 size y a ne
  rw [hit, mul_zero] at eq
  change s A r a + _ ≤ (A * B A r q * A) y a + _ + _ at ks
  linarith
variable {q r A}
theorem pack (T P : Finset V) (Y : V → Finset V) (w : V → ℚ) (t : ℚ)
    (wt : ∀ x, 0 ≤ w x) (ht : 0 ≤ t)
    (floorY : ∀ i ∈ T, ∀ x ∈ Y i, t ≤ w x)
    (hits : ∀ i ∈ T, (Y i ∩ P).card ≤ 2)
    (pairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (Y i ∩ Y j).card ≤ 1) :
    (∑ x ∈ P, w x) + t * ((∑ i ∈ T, ((Y i).card : ℚ)) -
      T.card * ((T.card : ℚ) + 2)) ≤ ∑ x, w x := by
  let F (i : V) := P ∪ (T.erase i).biUnion Y
  let Z (i : V) := Y i \ F i
  have loss (i : V) (hi : i ∈ T) : (Y i ∩ F i).card ≤ T.card + 2 := by
    unfold F
    rw [Finset.inter_union_distrib_left, inter_biUnion]
    have b : ((T.erase i).biUnion fun j => Y i ∩ Y j).card ≤ (T.erase i).card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _j ∈ T.erase i, 1 := by
          apply sum_le_sum
          intro j hj
          obtain ⟨ne,mem⟩ := mem_erase.mp hj
          exact pairs i hi j mem ne.symm
        _ = _ := by simp
    exact (card_union_le _ _).trans ((add_le_add (hits i hi) (b.trans card_erase_le)).trans
      (le_of_eq (Nat.add_comm _ _)))
  have move (i : V) (hi : i ∈ T) :
      t * ((Y i).card - ((T.card : ℚ) + 2)) ≤ ∑ x ∈ Z i, w x := by
    have cnt : (Y i).card ≤ (Z i).card + (T.card + 2) := by
      have := card_sdiff_add_card_inter (Y i) (F i)
      have := loss i hi
      unfold Z
      omega
    have cr : ((Y i).card : ℚ) ≤ (Z i).card + ((T.card : ℚ) + 2) := by
      exact_mod_cast cnt
    calc
      _ ≤ t * (Z i).card := mul_le_mul_of_nonneg_left (by linarith) ht
      _ = ∑ _x ∈ Z i, t := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => floorY i hi x (mem_sdiff.mp hx).1
  have dis : (↑T : Set V).PairwiseDisjoint Z := by
    intro i _ j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,(mem_sdiff.mp hy).1⟩)))
  have apart : Disjoint P (T.biUnion Z) := by
    apply (disjoint_biUnion_right _ _ _).mpr
    intro i _
    exact Finset.disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hz).2 (mem_union.mpr (.inl hx))
  have key := sum_le_univ_sum_of_nonneg (s := P ∪ T.biUnion Z) wt
  rw [sum_union apart, sum_biUnion dis] at key
  have m := sum_le_sum move
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at m
  exact (add_le_add le_rfl m).trans key
theorem two_starts (T : Finset V) (r : V → ℚ) (v a b : V) (K : ℚ)
    (hk : 0 ≤ K) (mem : v ∈ T) (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (inside : ∀ k ∈ T, 0 ≤ r k) (outside : ∀ k ∉ T, k = a ∨ k = b → r k ≤ K) :
    r a + r b ≤ (∑ k ∈ T, r k) - r v + 2*K := by
  let f (k : V) := if k ∈ T then r k else 0
  have fn (k : V) : 0 ≤ f k := by
    unfold f
    split
    · exact inside _ ‹_›
    · exact le_rfl
  have ub (k : V) (side : k = a ∨ k = b) : r k ≤ f k + K := by
    by_cases h : k ∈ T
    · simp [f,h,hk]
    · simpa [f,h] using outside k h side
  have all : (∑ k, f k) = ∑ k ∈ T, r k := by
    unfold f
    rw [← Finset.sum_filter]
    simp
  have le := sum_le_univ_sum_of_nonneg (s := {v,a,b}) fn
  rw [all, sum_insert (by simp [va,vb]), sum_insert (by simp [ab]), sum_singleton] at le
  have eq : f v = r v := if_pos mem
  linarith [ub a (Or.inl rfl), ub b (Or.inr rfl)]
theorem sparse_bound (A : Matrix V V ℚ) (r : V → ℚ) (q K : ℚ)
    (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, (∑ j, A i j) = q + 1 - r i)
    (size : (Fintype.card V : ℚ) = q^2 + q + 1 + 1)
    (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (nonneg : ∀ i j, 0 ≤ B A r q i j) (low : ∀ i, -2 ≤ r i)
    (T : Finset V) (hk : 0 ≤ K) (inside : ∀ k ∈ T, 0 ≤ r k)
    (Y : V → Finset V) (v y a b : V)
    (outside : ∀ k ∉ T, k = a ∨ k = b → r k ≤ K) (mem : v ∈ T)
    (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (ea : A a v = 1) (eb : A b v = 1)
    (uniq : ∀ k, A a k = 1 → A b k = 1 → k = v)
    (avoid : ∀ k ∈ T, A y k = 0) (pos : 1 ≤ r y)
    (ya : y ≠ a) (yb : y ≠ b) (ha : B A r q y a = 0) (hb : B A r q y b = 0)
    (apart : ∀ i ∈ T, Disjoint (Y i) T)
    (floorY : ∀ i ∈ T, ∀ x ∈ Y i, r y ≤ r x)
    (pairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (Y i ∩ Y j).card ≤ 1)
    (separated : ∀ i ∈ T, ∀ x ∈ Y i, ∀ z ∈ Y i, ∀ p,
      A p x = 1 → A p z = 1 → x = z) :
    (∑ k ∈ T, r k) - r v ≤
      (∑ k, max (r k) 0) - 2*(r v + (B A r q * A) y v) +
      2*(3 + s A r y + T.card * r y) +
      r y * (2*K + (∑ k ∈ T, r k) - (∑ i ∈ T, ((Y i).card : ℚ)) +
        T.card * ((T.card : ℚ) + 2)) := by
  let D (x : V) := univ.filter (fun k => k ∉ T ∧ A x k = 1)
  let w (k : V) := max (r k) 0
  have tp : 0 ≤ r y := by linarith
  have cost (x) (e : A x v = 1) (ne : y ≠ x) (h : B A r q y x = 0) :
      (B A r q * A) y v ≤ (∑ k ∈ D x, w k) + T.card * r y + 3 + s A r y + r y * r x :=
    charge A r q sym row size bit nonneg low T v y x mem e avoid tp ne h
  have nt (x) : Disjoint T (D x) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.1 h
  have dd : Disjoint (D a) (D b) := by
    apply Finset.disjoint_left.mpr
    intro k hx hz
    have eq := uniq k (mem_filter.mp hx).2.2 (mem_filter.mp hz).2.2
    exact (mem_filter.mp hx).2.1 (eq.symm ▸ mem)
  have hits (i : V) (hi : i ∈ T) : (Y i ∩ (T ∪ (D a ∪ D b))).card ≤ 2 := by
    have one (p) : (Y i ∩ D p).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      obtain ⟨xx,xp⟩ := mem_inter.mp hx
      obtain ⟨zz,zp⟩ := mem_inter.mp hz
      exact separated i hi x xx z zz p (mem_filter.mp xp).2.2 (mem_filter.mp zp).2.2
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp (apart i hi),
      empty_union, Finset.inter_union_distrib_left]
    exact (card_union_le _ _).trans (add_le_add (one a) (one b))
  have cap := pack T _ Y w (r y) (fun k => le_max_right _ _) tp
    (fun i hi k h => (floorY i hi k h).trans (le_max_left _ _)) hits pairs
  have wT : (∑ k ∈ T, w k) = ∑ k ∈ T, r k :=
    sum_congr rfl fun k h => max_eq_left (inside k h)
  rw [sum_union (Finset.disjoint_union_right.mpr ⟨nt a,nt b⟩), sum_union dd, wT] at cap
  have starts := two_starts T r v a b K hk mem va vb ab inside outside
  have mul := mul_le_mul_of_nonneg_left starts tp
  have unit := mul_le_mul_of_nonneg_right pos (inside v mem)
  unfold w at *
  linarith only [cap, mul, unit, cost a ea ya ha, cost b eb yb hb]
section Moment
variable (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ)
theorem shared (sym : ∀ i j, A i j = A j i)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B A r q i j)
    (v i j : V) (hi : A v i = 1) (hj : A v j = 1) (ne : i ≠ j) :
    B A r q i j = 0 ∧ (A * diagonal r * A) i j = r v := by
  have one : A i v * A v j = 1 := by rw [sym i v, hi, hj, mul_one]
  have lim : ∑ k, A i k * A k j ≤ 1 := by
    have b := hb i j
    simp [B, J, ne, Matrix.mul_apply] at b
    linarith
  have vanish (k : V) (hne : k ≠ v) : A i k * A k j = 0 := by
    have bound : (∑ x ∈ ({v,k} : Finset V), A i x * A x j) ≤
        ∑ x, A i x * A x j :=
      sum_le_univ_sum_of_nonneg (fun x => mul_nonneg (ha i x) (ha x j))
    rw [sum_insert (by simp [Ne.symm hne]), sum_singleton, one] at bound
    linarith [mul_nonneg (ha i k) (ha k j)]
  constructor
  · simp only [B, J, Matrix.sub_apply, Matrix.add_apply, of_apply,
      Matrix.diagonal_apply_ne _ ne, Matrix.mul_apply]
    rw [sum_eq_single v]
    · simp [one]
    · exact fun k _ hne => vanish k hne
    · simp
  · rw [Matrix.mul_apply, sum_eq_single v]
    · rw [Matrix.mul_diagonal, sym i v, hi, hj, one_mul, mul_one]
    · intro k _ hne
      rw [Matrix.mul_diagonal, mul_right_comm, vanish k hne, zero_mul]
    · simp
omit [DecidableEq V] in
theorem square_sum (C : Matrix V V ℚ) (cs : ∀ i j, C i j = C j i) (U : Finset V) :
    ∑ i ∈ U, ∑ j ∈ U, (C * C) i j = ∑ y, (∑ i ∈ U, C y i)^2 := by
  simp only [Matrix.mul_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← Finset.mul_sum, ← Finset.sum_mul, fun i => cs i y, sq]
omit [Fintype V] in
theorem sum_rectangle (U : Finset V) (F : V → V → ℚ) (d s r : V → ℚ) (h : ℚ)
    (diag : ∀ i ∈ U, F i i = d i)
    (off : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → F i j = 1-h+s i+s j+r i*r j) :
    ∑ i ∈ U, ∑ j ∈ U, F i j =
      (∑ i ∈ U, d i) + U.card * ((U.card : ℚ)-1) * (1-h) +
      2*((U.card : ℚ)-1)*(∑ i ∈ U, s i) + (∑ i ∈ U, r i)^2 - ∑ i ∈ U, (r i)^2 := by
  have inner (i : V) (hi : i ∈ U) :
      ∑ j ∈ U, F i j = d i - (1-h+s i+s i+(r i)^2) +
        (U.card : ℚ)*(1-h+s i) + (∑ j ∈ U, s j) + r i*(∑ j ∈ U, r j) := by
    have eq (j : V) (hj : j ∈ U) :
        F i j = (if i = j then d i - (1-h+s i+s i+(r i)^2) else 0) +
          (1-h+s i) + s j + r i*r j := by
      by_cases e : i = j
      · subst j
        rw [diag i hi, if_pos rfl]
        ring
      · rw [off i hi j hj e, if_neg e, zero_add]
    rw [sum_congr rfl eq]
    simp only [Finset.sum_add_distrib, sum_ite_eq, hi, if_true, sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [sum_congr rfl inner]
  simp only [Finset.sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring
theorem second_moment (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, (∑ j, A i j) = q+1-r i)
    (size : (Fintype.card V : ℚ) = q^2+q+1+1)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B A r q i j)
    (bs : ∀ i j, B A r q i j = B A r q j i) (v : V) (U : Finset V)
    (nbr : ∀ i ∈ U, A v i = 1) :
    (∑ y, (∑ i ∈ U, B A r q y i)^2) + (∑ i ∈ U, ∑ j ∈ U, (A * B A r q * A) i j) =
      (∑ i ∈ U, ((B A r q * B A r q) i i + (A * B A r q * A) i i)) +
      U.card * ((U.card : ℚ)-1) * (1-r v) + 2*((U.card : ℚ)-1)*(∑ i ∈ U, s A r i) +
      (∑ i ∈ U, r i)^2 - ∑ i ∈ U, (r i)^2 := by
  have off (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ U) (ne : i ≠ j) :
      (B A r q * B A r q) i j + (A * B A r q * A) i j =
      1-r v+s A r i+s A r j+r i*r j := by
    obtain ⟨zero, d⟩ := shared A r q sym ha hb v i j (nbr i hi) (nbr j hj) ne
    have h := product A r q sym row 1 size i j ne
    rw [zero, mul_zero, d] at h
    linarith
  have eq := sum_rectangle U
    (fun i j => (B A r q * B A r q) i j + (A * B A r q * A) i j)
    (fun i => (B A r q * B A r q) i i + (A * B A r q * A) i i)
    (s A r) r (r v) (fun _ _ => rfl) off
  simp only [Finset.sum_add_distrib, square_sum (B A r q) bs U] at eq ⊢
  exact eq
theorem rectangle_bound (C : Matrix V V ℚ)
    (sym : ∀ i j, A i j = A j i) (ha : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i j, 0 ≤ C i j) (cs : ∀ i j, C i j = C j i)
    (v : V) (U : Finset V) (nbr : ∀ i, A v i = if i ∈ U then 1 else 0)
    (cap : ∀ k, k ≠ v → (A * A) v k ≤ 1)
    (dis : ∀ k, C v k ≠ 0 → (A * A) v k = 0) :
    (∑ i ∈ U, ∑ j ∈ U, (A * C * A) i j) ≤ ∑ k, ∑ l, C k l := by
  let w (k : V) := ∑ i ∈ U, A i k
  have wc (k : V) : (A * A) v k = w k := by
    simp [Matrix.mul_apply, nbr, w, ite_mul]
  have wp (k : V) : 0 ≤ w k := sum_nonneg fun i _ => ha i k
  have bound (k l : V) : w k * C k l * w l ≤ C k l := by
    by_cases e : C k l = 0
    · simp [e]
    by_cases hk : k = v
    · subst k
      rw [← wc l, dis l e, mul_zero]
      exact hc v l
    by_cases hl : l = v
    · subst l
      rw [← wc k, dis k (by rw [cs]; exact e), zero_mul, zero_mul]
      exact hc k v
    have h1 : w k ≤ 1 := (wc k) ▸ cap k hk
    have h2 : w l ≤ 1 := (wc l) ▸ cap l hl
    exact (mul_le_of_le_one_right (mul_nonneg (wp k) (hc k l)) h2).trans
      (mul_le_of_le_one_left (hc k l) h1)
  have col (i : V) :
      ∑ j ∈ U, (A * C * A) i j = ∑ l, (A * C) i l * w l := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    simp only [← Finset.mul_sum, w, fun j => sym l j]
  rw [show (∑ i ∈ U, ∑ j ∈ U, (A * C * A) i j) =
      ∑ i ∈ U, ∑ l, (A * C) i l * w l from sum_congr rfl (fun i _ => col i), sum_comm]
  apply sum_le_sum
  intro l _
  rw [← Finset.sum_mul]
  simp only [Matrix.mul_apply]
  rw [sum_comm, Finset.sum_mul]
  apply sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  exact (bound k l).trans_eq (cs k l)
end Moment
end Defect
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
def loadAt (A : Matrix V V ℚ) (r : V → ℚ) (y : V) :=
  ∑ k, A y k * max (r k) 0
theorem weighted (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ)
    (sym : ∀ i j, A i j = A j i) (bs : ∀ i j, B A r q i j = B A r q j i)
    (v : V) (linear : ∀ k, (A * B A r q * A) v k ≤ 4650*q) :
    (∑ y, (B A r q * A) y v * loadAt A r y) ≤ 4650*q * ∑ k, max (r k) 0 := by
  have eq (y : V) : (B A r q * A) y v = (A * B A r q) v y := by
    simp only [Matrix.mul_apply, fun i => sym i v, fun i => bs y i,
      fun i => mul_comm (B A r q i y) (A v i)]
  simp only [loadAt, Finset.mul_sum, ← mul_assoc, eq]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (linear k) (le_max_right _ _)
def keep (g P r : V → ℚ) (E L : ℚ) :=
  univ.filter fun y => 5*E < g y ∧ P y ≤ E ∧ r y ≤ L
theorem retained (g P r : V → ℚ) (h q D E L : ℚ)
    (qpos : 0 < q) (ep : 1 ≤ E) (scale : q ≤ E*L) (le : L ≤ E)
    (lo : q ≤ 9*D) (hi : D ≤ 2*q)
    (ng : ∀ y, 0 ≤ g y) (np : ∀ y, 0 ≤ P y) (bound : ∀ y, g y ≤ D)
    (mass : (∑ y, max (r y) 0) ≤ 3*q)
    (first : (∑ y, g y) ≤ 8*q^2)
    (mix : (∑ y, g y * P y) ≤ 14000*q^2)
    (moment : h*D^2 - 64*q^2 ≤ ∑ y, (g y)^2) :
    h - 3000000*E ≤ ((keep g P r E L).card : ℚ) := by
  have e : 0 ≤ E := by linarith
  have sc : q ≤ E*E := scale.trans (mul_le_mul_of_nonneg_left le e)
  have pt (y : V) :
      (g y)^2 ≤ (if y ∈ keep g P r E L then D^2 else 0) + 5*E*g y +
        2*E*(g y*P y) + 4*q*E*max (r y) 0 := by
    have z := ng y
    have a := np y
    have c := le_max_right (r y) (0 : ℚ)
    have d := bound y
    have s : 0 ≤ 5*E*g y := by positivity
    have m : 0 ≤ 2*E*(g y*P y) := by positivity
    have w : 0 ≤ 4*q*E*max (r y) 0 := by positivity
    by_cases ok : y ∈ keep g P r E L
    · rw [if_pos ok]
      nlinarith [mul_self_le_mul_self z d]
    rw [if_neg ok]
    by_cases small : g y ≤ 5*E
    · nlinarith
    by_cases big : E < P y
    · have key : g y ≤ 2*E*P y := by nlinarith
      linarith [show g y ^ 2 ≤ 2*E*P y*g y by simpa only [sq] using mul_le_mul_of_nonneg_right key z]
    have large : L ≤ max (r y) 0 := by
      by_contra! lt
      exact ok (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge small, le_of_not_gt big,
        (le_max_left _ _).trans lt.le⟩)
    have pay : q ≤ E*max (r y) 0 := scale.trans (mul_le_mul_of_nonneg_left large e)
    linarith [mul_self_le_mul_self z (d.trans hi), mul_le_mul_of_nonneg_left pay qpos.le]
  have tot := sum_le_sum (s := univ) fun y _ => pt y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  have count : (∑ y, if y ∈ keep g P r E L then D^2 else 0) =
      (keep g P r E L).card * D^2 := by
    rw [← Finset.sum_filter]
    simp
  rw [count] at tot
  have a := mul_le_mul_of_nonneg_left first (show 0 ≤ 5*E by positivity)
  have b := mul_le_mul_of_nonneg_left mix (show 0 ≤ 2*E by positivity)
  have c := mul_le_mul_of_nonneg_left mass (show 0 ≤ 4*q*E by positivity)
  have d : 0 < D := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < D^2 by positivity)
  linarith only [tot,moment,a,b,c,mul_le_mul_of_nonneg_left (mul_self_le_mul_self qpos.le lo) e,
    mul_le_mul_of_nonneg_right ep (sq_nonneg q), mul_nonneg e (sq_nonneg D)]
def gaps (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) (i y : V) :=
  (B A r q * A) y i
def Y (A : Matrix V V ℚ) (r : V → ℚ) (q E L : ℚ) (i : V) :=
  keep (gaps A r q i) (loadAt A r) r E L
def cost (A : Matrix V V ℚ) (r : V → ℚ) (i x : V) :=
  max (r x) 0 + ∑ k ∈ univ.filter (fun k => k ∉ ({i} : Finset V) ∧ A x k = 1), max (r k) 0
structure Frame (A : Matrix V V ℚ) (r : V → ℚ) (q E L : ℚ)
    (N M : V → Finset V) : Prop where
  large : 100000000*E ≤ q
  ep : 4 ≤ E
  lp : 2 ≤ L
  lsq : L^2 ≤ E
  scale : q ≤ E*L
  sym : ∀ i j, A i j = A j i
  bit : ∀ i j, A i j = 0 ∨ A i j = 1
  row : ∀ i, (∑ j, A i j) = q+1-r i
  size : (Fintype.card V : ℚ) = q^2+q+1+1
  low : ∀ i, -2 ≤ r i
  integral : ∀ i, r i ≤ 0 ∨ 1 ≤ r i
  bs : ∀ i j, B A r q i j = B A r q j i
  bb : ∀ i j, B A r q i j = 0 ∨ B A r q i j = 1
  neigh : ∀ i x, x ∈ N i ↔ A x i = 1
  miss : ∀ y x, x ∈ M y ↔ B A r q y x = 1
  deg : ∀ i, ((N i).card : ℚ) = q+1-r i
  minD : ∀ i, q ≤ 9*((N i).card : ℚ)
  codeg : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1
  budget : (∑ k, max (r k) 0) ≤ 2*q+381
  linear : ∀ i j, (A * B A r q * A) i j ≤ 4650*q
namespace Frame
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem nn (x y : V) : 0 ≤ B A r q x y := by
  rcases d.bb x y with e|e <;> simp [e]
theorem load_nonneg (y : V) : 0 ≤ loadAt A r y := by
  apply sum_nonneg
  intro k _
  exact mul_nonneg (by rcases d.bit y k with e|e <;> simp [e]) (le_max_right _ _)
theorem signed (y : V) : s A r y ≤ loadAt A r y := by
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by rcases d.bit y k with e|e <;> simp [e])
theorem count (i y : V) : gaps A r q i y = ((N i ∩ M y).card : ℚ) := by
  have eq (x : V) : B A r q y x * A x i = if x ∈ N i ∩ M y then (1 : ℚ) else 0 := by
    simp only [mem_inter,d.neigh,d.miss]
    rcases d.bb y x with h|h <;> rcases d.bit x i with e|e <;> simp [h,e]
  simp only [gaps, Matrix.mul_apply, eq, ← Finset.sum_filter]
  rw [show univ.filter (fun x => x ∈ N i ∩ M y) = N i ∩ M y by ext; simp]
  simp
theorem nnA (i j : V) : 0 ≤ A i j := by
  rcases d.bit i j with e|e <;> simp [e]
theorem degree_upper (i : V) : ((N i).card : ℚ) ≤ 11/10*q := by
  linarith [d.deg i,d.low i,d.ep,d.large]
theorem column_sum (i : V) : (∑ j, B A r q i j) = 1 + q*r i + s A r i := by
  have col := column A r q d.sym d.row 1 d.size i i
  simpa only [J,Matrix.mul_apply,of_apply,one_mul,fun k => d.bs k i] using col
theorem totals :
    (∑ i, ∑ j, B A r q i j) ≤ 8*q^2 ∧ (∑ i, |r i|) ≤ 7*q := by
  have qp : 0 < q := by linarith [d.large,d.ep]
  have p : (∑ i, max (r i) 0) ≤ 21/10*q := by linarith [d.budget,d.large,d.ep]
  have n : (Fintype.card V : ℚ) ≤ 2*q^2 := by nlinarith [d.size,d.large,d.ep]
  have load : (∑ i, loadAt A r i) ≤ (11/10*q)*∑ i, max (r i) 0 := by
    unfold loadAt
    rw [sum_comm, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    simp only [fun j => d.sym j i, ← Finset.sum_mul,d.row]
    exact mul_le_mul_of_nonneg_right ((d.deg i).symm.trans_le (d.degree_upper i)) (le_max_right _ _)
  let C (i : V) := 1 + q*max (r i) 0 + loadAt A r i
  have cap : (∑ i, C i) ≤ 7*q^2 := by
    simp only [C,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one]
    linarith only [n,load,mul_le_mul_of_nonneg_left p qp.le,sq_nonneg q]
  constructor
  · apply le_trans _ (show (∑ i, C i) ≤ 8*q^2 by linarith [sq_nonneg q])
    apply sum_le_sum
    intro i _
    rw [d.column_sum]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) qp.le)) (d.signed i)
  · apply le_of_mul_le_mul_left _ qp
    rw [Finset.mul_sum]
    apply le_trans _ (show (∑ i, C i) ≤ q*(7*q) by linarith)
    apply sum_le_sum
    intro i _
    unfold C
    by_cases pos : 0 ≤ r i
    · rw [abs_of_nonneg pos,max_eq_left pos]
      linarith [d.load_nonneg i]
    rw [abs_of_neg (lt_of_not_ge pos),max_eq_right (le_of_not_ge pos)]
    have h : 0 ≤ ∑ j, B A r q i j := sum_nonneg (fun j _ => d.nn _ _)
    rw [d.column_sum] at h
    linarith [d.signed i]
theorem first (i : V) : (∑ y, gaps A r q i y) ≤ 8*q^2 := by
  apply le_trans _ d.totals.1
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro k _
  rcases d.bit k i with e|e <;> simp [e,d.nn]
theorem score (i : V) : (∑ x ∈ N i, cost A r i x) ≤ 6*q := by
  let F (x : V) := univ.filter (fun k => k ∉ ({i} : Finset V) ∧ A x k = 1)
  have dis : (↑(N i) : Set V).PairwiseDisjoint F := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro k kx ky
    obtain ⟨off,ex⟩ := (mem_filter.mp kx).2
    have ey := (mem_filter.mp ky).2.2
    have eq : k = i := by
      apply card_le_one.mp (d.codeg x y ne)
      · exact mem_inter.mpr ⟨(d.neigh x k).mpr ((d.sym k x).trans ex),
          (d.neigh y k).mpr ((d.sym k y).trans ey)⟩
      · exact mem_inter.mpr ⟨(d.neigh x i).mpr ((d.sym i x).trans ((d.neigh i x).mp hx)),
          (d.neigh y i).mpr ((d.sym i y).trans ((d.neigh i y).mp hy))⟩
    exact off (mem_singleton.mpr eq)
  have mass (U : Finset V) : (∑ k ∈ U, max (r k) 0) ≤ 3*q := by
    apply (sum_le_univ_sum_of_nonneg (fun k => le_max_right (r k) 0)).trans
    linarith [d.budget,d.large,d.ep]
  have u := mass ((N i).biUnion F)
  rw [sum_biUnion dis] at u
  unfold cost
  rw [sum_add_distrib]
  unfold F at u
  linarith only [u,mass (N i)]
theorem moment (i : V) : r i*((N i).card : ℚ)^2 - 64*q^2 ≤ ∑ y, (gaps A r q i y)^2 := by
  let D : ℚ := (N i).card
  have qp : 0 < q := by linarith [d.large,d.ep]
  have d1 : 1 ≤ D := by unfold D; linarith [d.minD i,d.ep,d.large]
  have d2 : D ≤ 2*q := by unfold D; linarith [d.degree_upper i]
  have nbr (k) : A i k = if k ∈ N i then 1 else 0 := by
    rw [d.sym i k]
    simp only [d.neigh]
    rcases d.bit k i with e|e <;> simp [e]
  have edge (k) (hk : k ∈ N i) : A i k = 1 := by rw [nbr,if_pos hk]
  have aa (k) : (A * A) i k = ∑ j ∈ N i, A j k := by
    simp [Matrix.mul_apply, nbr,ite_mul]
  have self : (A * A) i i = D := by
    rw [aa, sum_congr rfl (show ∀ k ∈ N i, A k i = 1 from fun k hk => (d.neigh i k).mp hk)]
    simp [D]
  have off (k) (ne : k ≠ i) : (A * A) i k ≤ 1 := by
    have h := d.nn i k
    simp [B,J,Ne.symm ne] at h
    linarith
  have away (k) (h : B A r q i k ≠ 0) : (A * A) i k = 0 := by
    have val := (d.bb i k).resolve_left h
    by_cases ne : i = k
    · subst k
      simp [B,J,self,D,d.deg] at val
      linarith
    · simp [B,J,ne] at val
      linarith
  have rect := (rectangle_bound A (B A r q) d.sym d.nnA d.nn d.bs i (N i) nbr off away).trans d.totals.1
  have total : D*r i - 7*q ≤ ∑ j ∈ N i, s A r j := by
    have one (k) : (if k = i then D*r i else 0) - |r k| ≤ (A*A) i k * r k := by
      by_cases ne : k = i
      · subst k
        rw [if_pos rfl,self]
        exact sub_le_self _ (abs_nonneg _)
      rw [if_neg ne,zero_sub]
      have nn : 0 ≤ (A*A) i k := sum_nonneg fun x _ => mul_nonneg (d.nnA i x) (d.nnA x k)
      exact (neg_le_neg (mul_le_of_le_one_left (abs_nonneg (r k)) (off k ne))).trans
        (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) nn)
    have h := sum_le_sum (s := univ) fun k _ => one k
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)] at h
    apply (sub_le_sub_left d.totals.2 _).trans
    refine h.trans_eq ?_
    unfold s
    rw [sum_comm (s := N i)]
    simp only [aa,Finset.sum_mul]
  have squares : (∑ j ∈ N i, (r j)^2) ≤ 14*q^2 := by
    have unit (j : V) : (r j)^2 ≤ 2*q*|r j| := by
      have lim : |r j| ≤ 2*q := abs_le.mpr ⟨by linarith [d.low j,d.large,d.ep],
        by linarith [d.deg j,d.minD j,d.ep,d.large]⟩
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right lim (abs_nonneg (r j))
    apply (sum_le_univ_sum_of_nonneg (s := N i) (fun j => sq_nonneg (r j))).trans
    have all := sum_le_sum (s := univ) fun j _ => unit j
    rw [← Finset.mul_sum] at all
    linarith only [all,mul_le_mul_of_nonneg_left d.totals.2 qp.le]
  have diag : 0 ≤ ∑ j ∈ N i, ((B A r q * B A r q) j j + (A * B A r q * A) j j) := by
    apply sum_nonneg
    intro j _
    exact add_nonneg (sum_nonneg fun k _ => mul_nonneg (d.nn _ _) (d.nn _ _))
      (sum_nonneg fun k _ => mul_nonneg (sum_nonneg fun x _ =>
        mul_nonneg (d.nnA _ _) (d.nn _ _)) (d.nnA _ _))
  have identity := second_moment A r q d.sym d.row d.size d.nnA d.nn d.bs i (N i) edge
  have gc (y : V) : gaps A r q i y = ∑ j ∈ N i, B A r q y j := by
    have equal (j) : A j i = if j ∈ N i then 1 else 0 := (d.sym j i).trans (nbr j)
    simp [gaps,Matrix.mul_apply,equal,mul_ite]
  simp only [gc]
  have h := mul_le_mul_of_nonneg_left total (sub_nonneg.mpr d1)
  have dd := mul_nonneg (show 0 ≤ D by linarith) (sub_nonneg.mpr d1)
  have rd := mul_le_mul_of_nonneg_right (show r i ≤ 2*q by unfold D at d1; linarith [d.deg i]) (show 0 ≤ D by linarith)
  have dq := mul_le_mul_of_nonneg_left d2 qp.le
  unfold D at *
  linarith only [identity,h,diag,squares,rect,dd,rd,dq,qp,sq_nonneg q,sq_nonneg (∑ j ∈ N i, r j)]
theorem card_Y (i : V) :
    r i - 3000000*E ≤ ((Y A r q E L i).card : ℚ) := by
  have qp : 0 < q := by linarith [d.ep,d.large]
  have mass : (∑ k, max (r k) 0) ≤ 3*q := by linarith [d.budget,d.large,d.ep]
  apply retained _ _ _ (r i) q (N i).card _ _ qp (by linarith [d.ep])
    d.scale (by nlinarith [d.lsq,d.lp]) (d.minD i)
    (by linarith [d.deg i,d.low i,d.large,d.ep]) _ d.load_nonneg _ mass (d.first i) _ (d.moment i)
  · intro y
    rw [d.count]
    positivity
  · intro y
    rw [d.count]
    exact_mod_cast card_le_card (inter_subset_left (s₁ := N i) (s₂ := M y))
  · apply (weighted A r q d.sym d.bs i (d.linear i)).trans
    nlinarith [mul_le_mul_of_nonneg_left mass qp.le]
theorem avoid {i y j : V} (hy : y ∈ Y A r q E L i) (hj : 2*E ≤ r j) :
    A y j = 0 := by
  rcases d.bit y j with z|e
  · exact z
  have cap := (mem_filter.mp hy).2.2.1
  have pay : A y j * max (r j) 0 ≤ loadAt A r y :=
    single_le_sum (f := fun k => A y k * max (r k) 0)
      (fun k _ => mul_nonneg (by rcases d.bit y k with t|t <;> simp [t]) (le_max_right _ _))
      (mem_univ j)
  rw [e,one_mul] at pay
  linarith [le_max_left (r j) 0,d.ep]
theorem positive {i y : V} (hy : y ∈ Y A r q E L i) : 1 ≤ r y := by
  rcases d.integral y with h|h
  · have col := column A r q d.sym d.row 1 d.size y y
    simp only [J, Matrix.mul_apply, of_apply, one_mul, fun k => d.bs k y] at col
    have le : gaps A r q i y ≤ ∑ k, B A r q y k := by
      apply sum_le_sum
      intro k _
      rcases d.bit k i with e|e <;> simp [e,d.nn]
    have p : 0 ≤ q := by linarith [d.large,d.ep]
    obtain ⟨g,load,_⟩ := (mem_filter.mp hy).2
    linarith [d.ep,d.signed y,mul_nonpos_of_nonneg_of_nonpos p h]
  · exact h
theorem cover {i y : V} (hi : 2*E ≤ r i) (hy : y ∈ Y A r q E L i) :
    ((N i \ M y).card : ℚ) ≤ 6*E := by
  have pos := d.positive hy
  obtain ⟨large,load,small⟩ := (mem_filter.mp hy).2
  have avoid := d.avoid hy hi
  have expensive (x : V) (hx : x ∈ N i \ M y) : L ≤ cost A r i x := by
    obtain ⟨n,m⟩ := mem_sdiff.mp hx
    have edge := (d.neigh i x).mp n
    have ne : y ≠ x := by rintro rfl; linarith
    have zero : B A r q y x = 0 := (d.bb y x).resolve_right (fun e => m ((d.miss y x).mpr e))
    have pay := charge A r q d.sym d.row d.size d.bit d.nn d.low {i} i y x
      (mem_singleton_self _) edge (by simpa using avoid) (by linarith) ne zero
    rw [card_singleton, Nat.cast_one, one_mul] at pay
    change 5*E < (B A r q * A) y i at large
    by_contra! low
    unfold cost at low
    have z : 0 ≤ ∑ k ∈ univ.filter (fun k => k ∉ ({i} : Finset V) ∧ A x k = 1),
        max (r k) 0 := sum_nonneg (fun _ _ => le_max_right _ _)
    have bound : r x ≤ L := by linarith [le_max_left (r x) 0]
    have mult := mul_le_mul_of_nonneg_left bound (show 0 ≤ r y by linarith)
    have slack := mul_le_mul_of_nonneg_right small (show 0 ≤ L by linarith [d.lp])
    have le : 2*L ≤ E := by nlinarith [d.lp,d.lsq]
    linarith [d.ep, d.signed y, d.lsq, le_max_right (r x) (0 : ℚ)]
  have total := sum_le_sum expensive
  rw [sum_const,nsmul_eq_mul] at total
  have limit := sum_le_sum_of_subset_of_nonneg (show N i \ M y ⊆ N i from sdiff_subset)
    (f := cost A r i) (fun _ _ _ => add_nonneg (le_max_right _ _)
      (sum_nonneg (fun _ _ => le_max_right _ _)))
  apply le_of_mul_le_mul_right _ (show 0 < L by linarith [d.lp])
  linarith only [total,limit,d.score i,d.scale]
theorem common {i y z : V} (hi : 2*E ≤ r i) (hy : y ∈ Y A r q E L i)
    (hz : z ∈ Y A r q E L i) :
    ((N i).card : ℚ) - 12*E ≤ ((N i ∩ (M y ∩ M z)).card : ℚ) := by
  have sub : N i \ (M y ∩ M z) ⊆ (N i \ M y) ∪ (N i \ M z) := by
    intro x h
    obtain ⟨hx,off⟩ := mem_sdiff.mp h
    by_cases t : x ∈ M y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun u => off (mem_inter.mpr ⟨t,u⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,t⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have eq := card_sdiff_add_card_inter (N i) (M y ∩ M z)
  have cnt : (N i).card ≤ (N i \ M y).card + (N i \ M z).card + (N i ∩ (M y ∩ M z)).card := by omega
  have rat := Nat.cast_le (α := ℚ) |>.mpr cnt
  push_cast at rat
  linarith only [rat,d.cover hi hy,d.cover hi hz]
theorem overlap {i y z : V} (hy : y ∈ Y A r q E L i) (hz : z ∈ Y A r q E L i)
    (ne : y ≠ z) :
    ((M y ∩ M z).card : ℚ) ≤ q * B A r q y z + 3*E + 3 := by
  have eq (x : V) : B A r q y x * B A r q x z = if x ∈ M y ∩ M z then (1 : ℚ) else 0 := by
    rw [d.bs x z]
    simp only [mem_inter,d.miss]
    rcases d.bb y x with h|h <;> rcases d.bb z x with e|e <;> simp [h,e]
  have card : (B A r q * B A r q) y z = ((M y ∩ M z).card : ℚ) := by
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ M y ∩ M z) = M y ∩ M z by ext; simp]
    simp
  have nnA (x k : V) : 0 ≤ A x k := by rcases d.bit x k with h|h <;> simp [h]
  have aba : 0 ≤ (A * B A r q * A) y z := sum_nonneg (fun x _ =>
    mul_nonneg (sum_nonneg (fun k _ => mul_nonneg (nnA y k) (d.nn k x))) (nnA x z))
  have aa : (A * A) y z ≤ 1 := by
    have b := d.nn y z
    simp [B,J,ne] at b
    linarith
  have diag : -2 * (A * A) y z ≤ (A * diagonal r * A) y z := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith [mul_le_mul_of_nonneg_right (d.low k) (mul_nonneg (nnA y k) (nnA k z))]
  obtain ⟨_,sy,ry⟩ := (mem_filter.mp hy).2
  obtain ⟨_,sz,rz⟩ := (mem_filter.mp hz).2
  have mult := mul_le_mul ry rz (show 0 ≤ r z by linarith [d.positive hz]) (by linarith [d.lp])
  have cut := mul_nonneg (show 0 ≤ r y + r z by linarith [d.positive hy,d.positive hz]) (d.nn y z)
  linarith only [product A r q d.sym d.row 1 d.size y z ne, card,aba,aa,diag,
    sy,sz,d.signed y,d.signed z,mult,cut,d.lsq]
theorem clique {i y z : V} (hi : 2*E ≤ r i) (hy : y ∈ Y A r q E L i)
    (hz : z ∈ Y A r q E L i) (ne : y ≠ z) : B A r q y z = 1 := by
  rcases d.bb y z with e|e
  · have up := d.overlap hy hz ne
    rw [e,mul_zero] at up
    have sub : ((N i ∩ (M y ∩ M z)).card : ℚ) ≤ (M y ∩ M z).card :=
      Nat.cast_le.mpr (card_le_card inter_subset_right)
    linarith only [up,sub,d.common hi hy hz,d.minD i,d.ep,d.large]
  · exact e
theorem separate {i y z : V} (hi : 2*E ≤ r i) (hy : y ∈ Y A r q E L i)
    (hz : z ∈ Y A r q E L i) (p : V) (py : A p y = 1) (pz : A p z = 1) : y = z := by
  by_contra ne
  have nnA (x k : V) : 0 ≤ A x k := by rcases d.bit x k with h|h <;> simp [h]
  have zero := (shared A r q d.sym nnA d.nn p y z py pz ne).1
  exact zero_ne_one (zero.symm.trans (d.clique hi hy hz ne))
theorem thin {i j : V} (hi : 2*E ≤ r i) (hj : 2*E ≤ r j) (ne : i ≠ j) :
    (Y A r q E L i ∩ Y A r q E L j).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  by_contra yz
  obtain ⟨yi,yj⟩ := mem_inter.mp hy
  obtain ⟨zi,zj⟩ := mem_inter.mp hz
  let W := M y ∩ M z
  let X := N i ∩ W
  let Z := N j ∩ W
  let R := Y A r q E L i
  have small : (X ∩ Z).card ≤ 1 := by
    apply le_trans _ (d.codeg i j ne)
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp (mem_inter.mp hx).2).1⟩
  have apart : Disjoint (X ∪ Z) R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    rcases mem_union.mp hx with a|a
    · exact zero_ne_one ((d.avoid hr hi).symm.trans ((d.neigh i x).mp (mem_inter.mp a).1))
    · exact zero_ne_one ((d.avoid hr hj).symm.trans ((d.neigh j x).mp (mem_inter.mp a).1))
  have sub : (X ∪ Z) ∪ R ⊆ insert y (insert z W) := by
    intro x hx
    apply mem_insert.mpr
    by_cases a : y = x
    · exact Or.inl a.symm
    right
    apply mem_insert.mpr
    by_cases b : z = x
    · exact Or.inl b.symm
    right
    rcases mem_union.mp hx with xz|xr
    · rcases mem_union.mp xz with u|u <;> exact (mem_inter.mp u).2
    exact mem_inter.mpr ⟨(d.miss y x).mpr (d.clique hi yi xr a),
      (d.miss z x).mpr (d.clique hi zi xr b)⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint apart] at bound
  have cnt : X.card + Z.card + R.card ≤ W.card + 3 := by
    have h1 := card_insert_le y (insert z W)
    have h2 := card_insert_le z W
    have h3 := card_union_add_card_inter X Z
    omega
  have cast := (Nat.cast_le (α := ℚ)).mpr cnt
  push_cast at cast
  have up := d.overlap yi zi yz
  rw [d.clique hi yi zi yz,mul_one] at up
  unfold X Z R W at cast
  linarith only [cast,up,d.common hi yi zi,d.common hj yj zj,d.card_Y i,d.deg i,
    d.minD j,d.large,d.ep]
theorem full {i y : V} (hi : 2*E ≤ r i) (hy : y ∈ Y A r q E L i) :
    q+1-6*E ≤ r i + gaps A r q i y := by
  rw [d.count]
  have cnt := congrArg (Nat.cast : ℕ → ℚ) (card_sdiff_add_card_inter (N i) (M y))
  push_cast at cnt
  linarith only [cnt,d.cover hi hy,d.deg i]
def Routes (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) : Prop :=
  ∀ v y, v ≠ y → A y v = 0 → ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ A a v = 1 ∧ A b v = 1 ∧
    y ≠ a ∧ y ≠ b ∧ B A r q y a = 0 ∧ B A r q y b = 0
theorem four (paths : Routes A r q) {v y w : V}
    (hv : 2*E ≤ r v) (hy : y ∈ Y A r q E L v)
    (floorY : ∀ i, 2*E ≤ r i → ∀ x ∈ Y A r q E L i, r y ≤ r x)
    (hw : 2*E ≤ r w) (vw : v ≠ w) : r w ≤ 12000200 * E * r y := by
  have le : L < 2*E := by nlinarith [d.lsq,d.lp,d.ep]
  have vy : v ≠ y := by
    intro eq
    have := (mem_filter.mp hy).2.2.2
    linarith [congrArg r eq]
  obtain ⟨a,b,va,vb,ab,ea,eb,ya,yb,ha,hb⟩ := paths v y vy (d.avoid hy hv)
  let T := ({v,w,a,b} : Finset V).filter fun i => 2*E ≤ r i
  have good (i) (h : i ∈ T) : 2*E ≤ r i := (mem_filter.mp h).2
  have inside (i) (h : i ∈ T) : 0 ≤ r i := by linarith [good i h,d.ep]
  have mem : v ∈ T := mem_filter.mpr ⟨by simp,hv⟩
  have other : w ∈ T := mem_filter.mpr ⟨by simp,hw⟩
  have outside (k) (h : k ∉ T) (side : k = a ∨ k = b) : r k ≤ 2*E := by
    by_contra! lt
    exact h (mem_filter.mpr ⟨by rcases side with rfl|rfl <;> simp,lt.le⟩)
  have uniq (k : V) (ak : A a k = 1) (bk : A b k = 1) : k = v := by
    apply card_le_one.mp (d.codeg a b ab)
    · exact mem_inter.mpr ⟨(d.neigh a k).mpr ((d.sym k a).trans ak),
        (d.neigh b k).mpr ((d.sym k b).trans bk)⟩
    · exact mem_inter.mpr ⟨(d.neigh a v).mpr ((d.sym v a).trans ea),
        (d.neigh b v).mpr ((d.sym v b).trans eb)⟩
  have apart (i) (_ : i ∈ T) : Disjoint (Y A r q E L i) T := by
    apply Finset.disjoint_left.mpr
    intro x h t
    exact le.not_ge ((good x t).trans (mem_filter.mp h).2.2.2)
  have raw := sparse_bound A r q (2*E) d.sym d.row d.size d.bit d.nn d.low T
    (by linarith [d.ep]) inside (Y A r q E L) v y a b outside mem va vb ab ea eb uniq
    (fun k hk => d.avoid hy (good k hk)) (d.positive hy) ya yb ha hb apart
    (fun i hi => floorY i (good i hi))
    (fun i hi j hj ne => d.thin (good i hi) (good j hj) ne)
    (fun i hi _ h _ h' => d.separate (good i hi) h h')
  have loss := sum_le_sum (s := T) fun i _ => d.card_Y i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at loss
  have n4 : T.card ≤ 4 := by
    have t := card_le_card (filter_subset (fun i => 2*E ≤ r i) ({v,w,a,b} : Finset V))
    have := card_insert_le v ({w,a,b} : Finset V)
    have := card_insert_le w ({a,b} : Finset V)
    have := card_insert_le a ({b} : Finset V)
    have := card_singleton b
    unfold T
    omega
  have m : (T.card : ℚ) ≤ 4 := by exact_mod_cast n4
  have slack : T.card * ((T.card : ℚ)+2) ≤ 24 := by
    nlinarith [show (0 : ℚ) ≤ T.card by positivity]
  have small : (∑ k ∈ T, r k) - (∑ i ∈ T, ((Y A r q E L i).card : ℚ)) ≤ 12000000*E := by
    linarith only [loss,mul_le_mul_of_nonneg_right m (show 0 ≤ 3000000*E by linarith [d.ep])]
  have t := d.positive hy
  have nn : 0 ≤ r y := by linarith
  have cap : r v + r w ≤ ∑ k ∈ T, r k := by
    have sub : ({v,w} : Finset V) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with rfl|e
      · exact mem
      · exact (mem_singleton.mp e).symm ▸ other
    have su := sum_le_sum_of_subset_of_nonneg sub (f := r) (fun i h _ => inside i h)
    rwa [sum_insert (by simp [vw]),sum_singleton] at su
  have full := d.full hv hy
  unfold gaps at full
  have sy := (d.signed y).trans (mem_filter.mp hy).2.2.1
  have et := mul_le_mul_of_nonneg_left t (show 0 ≤ E by linarith [d.ep])
  linarith only [cap,raw,full,sy,d.budget,d.ep,et,t,
    mul_le_mul_of_nonneg_right m nn,mul_le_mul_of_nonneg_left small nn,
    mul_le_mul_of_nonneg_left slack nn,mul_le_mul_of_nonneg_right d.ep nn]
theorem two_large (paths : Routes A r q) (u w : V) (uw : u ≠ w) :
    max (r u) 0 * max (r w) 0 ≤ 45000000*q*E := by
  have e : 0 ≤ E := by linarith [d.ep]
  have qp : 0 < q := by linarith [d.large,d.ep]
  have mass : (∑ k, max (r k) 0) ≤ 3*q := by linarith [d.budget,d.large,d.ep]
  have top (i : V) : max (r i) 0 ≤ 2*q := by
    apply max_le <;> linarith [d.deg i,d.minD i,d.large,d.ep]
  have tiny (i j : V) (h : r i ≤ 3000000*E) :
      max (r i) 0 * max (r j) 0 ≤ 45000000*q*E := by
    have k : max (r i) 0 ≤ 3000000*E := max_le h (by positivity)
    linarith only [mul_le_mul k (top j) (le_max_right _ _) (by positivity),
      mul_nonneg qp.le e]
  by_cases hu : r u ≤ 3000000*E
  · exact tiny u w hu
  by_cases hw : r w ≤ 3000000*E
  · rw [mul_comm (max (r u) 0)]
    exact tiny w u hw
  have lu : 2*E ≤ r u := by linarith
  have lw : 2*E ≤ r w := by linarith
  let T := univ.filter (fun i => 2*E ≤ r i)
  let S := T.biUnion (Y A r q E L)
  have existsU : (Y A r q E L u).Nonempty := by
    apply card_pos.mp
    have pos : (0 : ℚ) < (Y A r q E L u).card := by linarith [d.card_Y u]
    exact_mod_cast pos
  obtain ⟨x,hx⟩ := existsU
  have live : S.Nonempty := ⟨x,mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,lu⟩,hx⟩⟩
  obtain ⟨y,ys,least⟩ := exists_min_image S r live
  obtain ⟨v,vt,hy⟩ := mem_biUnion.mp ys
  have hv := (mem_filter.mp vt).2
  have bottom (i) (hi : 2*E ≤ r i) (z) (hz : z ∈ Y A r q E L i) : r y ≤ r z :=
    least z (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hz⟩)
  have paid (i : V) (hi : 2*E ≤ r i) : (r i-3000000*E)*r y ≤ 3*q := by
    have low := sum_le_sum (s := Y A r q E L i) fun z hz =>
      (bottom i hi z hz).trans (le_max_left (r z) 0)
    rw [sum_const,nsmul_eq_mul] at low
    exact (mul_le_mul_of_nonneg_right (d.card_Y i) (show 0 ≤ r y by linarith [d.positive hy])).trans
      (low.trans ((sum_le_univ_sum_of_nonneg (fun k => le_max_right (r k) 0)).trans mass))
  have pair (i j : V) (hi : 3000000*E < r i) (hj : 2*E ≤ r j) (vj : v ≠ j) :
      r i * r j ≤ 45000000*q*E := by
    have limit := d.four paths hv hy bottom hj vj
    have p := mul_le_mul_of_nonneg_left limit (sub_nonneg.mpr hi.le)
    have s := mul_le_mul_of_nonneg_left (paid i (by linarith)) (show 0 ≤ 12000200*E by positivity)
    have m := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (top j)) e
    linarith only [p,s,m,mul_nonneg qp.le e]
  rw [max_eq_left (show 0 ≤ r u by linarith),max_eq_left (show 0 ≤ r w by linarith)]
  by_cases vw : v = w
  · rw [mul_comm (r u)]
    exact pair w u (lt_of_not_ge hw) lu (vw ▸ uw.symm)
  · exact pair u w (lt_of_not_ge hu) lw vw
end Frame
end Defect
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/e15bce8d48d99b97ac6e (via LTS Wiki)
open Matrix Finset
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem gap_row (i b : V) : gaps A r q i b = ∑ j ∈ M b, A i j := by
  have eq (j : V) : B A r q b j * A j i = if j ∈ M b then A i j else 0 := by
    simp only [d.sym j i, d.miss]
    rcases d.bb b j with h|h <;> simp [h]
  simp only [gaps, Matrix.mul_apply, eq, ← Finset.sum_filter]
  rw [show univ.filter (fun j => j ∈ M b) = M b by ext; simp]
theorem internal_count (b : V) :
    ((M b).card : ℚ)^2 + q*(M b).card =
      (∑ i, gaps A r q i b ^ 2) + (∑ i ∈ M b, r i) +
      ∑ i ∈ M b, ∑ j ∈ M b, B A r q i j := by
  have entry (i j : V) : (A*A) i j =
      1+(if i=j then q-r i else 0)-B A r q i j := by
    by_cases e : i = j <;> simp [B,J,e]
  simp only [fun i => d.gap_row i b, ← square_sum A d.sym (M b)]
  have row (i : V) (hi : i ∈ M b) :
      (∑ j ∈ M b, (A*A) i j) = (M b).card + (q-r i) - ∑ j ∈ M b, B A r q i j := by
    simp [entry, sum_sub_distrib, sum_add_distrib, hi]
  rw [sum_congr rfl row]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring
theorem internal_pairs (W : Finset V) :
    (∑ i ∈ W, ∑ j ∈ W, B A r q i j) ≤
      ((W.filter (fun i => 0 < r i)).card : ℚ)^2 +
        2*(W.card + ∑ i ∈ W, loadAt A r i) := by
  let P (i : V) : ℚ := if 0 < r i then 1 else 0
  let F (i j : V) : ℚ := if 0 < r i then 0 else B A r q i j
  have inc (i j : V) : B A r q i j ≤ P i * P j + F i j + F j i := by
    have u : B A r q i j ≤ 1 := by rcases d.bb i j with h|h <;> simp [h]
    by_cases hi : 0 < r i <;> by_cases hj : 0 < r j <;>
      simp [P,F,hi,hj,d.bs j i,u,d.nn i j]
  have cost (i : V) : (∑ j ∈ W, F i j) ≤ 1 + loadAt A r i := by
    by_cases h : 0 < r i
    · simp only [F, if_pos h, sum_const_zero]
      linarith [d.load_nonneg i]
    simp only [F, if_neg h]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun j _ _ => d.nn i j))
    rw [d.column_sum]
    linarith [d.signed i, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ q by linarith [d.large,d.ep]) (le_of_not_gt h)]
  have sumP : (∑ i ∈ W, P i) = ((W.filter (fun i => 0 < r i)).card : ℚ) := by
    simp [P]
  have bound := sum_le_sum (s := W) (fun i _ => cost i)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at bound
  have flip : (∑ i ∈ W, ∑ j ∈ W, F j i) = ∑ i ∈ W, ∑ j ∈ W, F i j := sum_comm
  apply le_trans (sum_le_sum (s := W) (fun i _ =>
    sum_le_sum (s := W) (fun j _ => inc i j)))
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sumP, flip]
  linarith
theorem internal_load (b : V) (τ : ℚ) (ht : 0 ≤ τ) (hk : 0 ≤ r b)
    (cap : ∀ i, i ≠ b → gaps A r q i b ≤ τ) :
    (∑ j ∈ M b, loadAt A r j) ≤ 3*q*τ + gaps A r q b b * r b := by
  have eq : (∑ j ∈ M b, loadAt A r j) =
      ∑ i, gaps A r q i b * max (r i) 0 := by
    unfold loadAt
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [d.gap_row, fun j => d.sym j i, ← Finset.sum_mul]
  rw [eq, ← add_sum_erase _ _ (mem_univ b), max_eq_left hk, add_comm]
  apply add_le_add_left
  calc
    _ ≤ ∑ i ∈ univ.erase b, τ * max (r i) 0 :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (cap i (mem_erase.mp hi).1) (le_max_right _ _)
    _ ≤ ∑ i, τ * max (r i) 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg ht (le_max_right _ _))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [d.budget,d.ep,d.large]) ht
def other (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) (N : V → Finset V) (a b i : V) :=
  ∑ j ∈ (N b).erase a, B A r q i j
def extra (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) (a i : V) :=
  B A r q i a + max (-r i) 0
omit d in
theorem square_error {t k g e τ : ℚ} (tk : t ≤ k + g + e) (ht : t ≤ τ)
    (tn : 0 ≤ t) (kn : 0 ≤ k) (gn : 0 ≤ g) (en : 0 ≤ e) (ec : e ≤ 3) :
    t^2 ≤ k^2 + (τ+k+3)*g + (2*k+3)*e := by
  nlinarith only [mul_le_mul_of_nonneg_right tk (add_nonneg tn kn),
    mul_le_mul_of_nonneg_right ht gn, mul_le_mul_of_nonneg_right tk en,
    mul_le_mul_of_nonneg_right ec en, mul_le_mul_of_nonneg_right ec gn]
theorem internal_square (a b i : V) (ha : a ∈ N b) (hk : 0 ≤ r b) (τ : ℚ)
    (cap : gaps A r q i b ≤ τ) :
    gaps A r q i b ^ 2 ≤ r b ^ 2 + (τ+r b+3)*other A r q N a b i +
      (2*r b+3)*extra A r q a i := by
  have eq : (B A r q * A) i b = B A r q i a + other A r q N a b i := by
    have val (j : V) : B A r q i j * A j b = if j ∈ N b then B A r q i j else 0 := by
      simp only [d.neigh]
      rcases d.bit j b with h|h <;> simp [h]
    simp only [Matrix.mul_apply, val, ← Finset.sum_filter]
    rw [show univ.filter (fun j => j ∈ N b) = N b by ext; simp,
      ← add_sum_erase _ _ ha]
    rfl
  have rev : gaps A r q i b = (A * B A r q) i b := by
    simp only [gaps, Matrix.mul_apply, fun j => d.sym j i, fun j => d.bs b j,
      fun j => mul_comm (B A r q j b) (A i j)]
  have gn : 0 ≤ other A r q N a b i := sum_nonneg (fun j _ => d.nn i j)
  have en : 0 ≤ extra A r q a i := add_nonneg (d.nn i a) (le_max_right _ _)
  refine square_error ?_ cap ?_ hk gn en ?_
  · unfold extra
    have h := commutator A r q d.sym d.row i b
    rw [eq, ← rev] at h
    rcases d.bit i b with e|e <;> rw [e] at h <;>
      linarith [le_max_left (-r i) 0,le_max_right (-r i) 0]
  · rw [d.count]
    exact Nat.cast_nonneg _
  · unfold extra
    have hb : B A r q i a ≤ 1 := by rcases d.bb i a with h|h <;> simp [h]
    linarith [show max (-r i) 0 ≤ 2 from max_le (by linarith [d.low i]) (by norm_num)]
theorem internal_bound (a b : V) (ha : a ∈ N b) (hk : 0 ≤ r b) (τ : ℚ)
    (ht : 0 ≤ τ) (cap : ∀ i, i ≠ b → gaps A r q i b ≤ τ) :
    ((M b).card : ℚ)^2 + q*(M b).card ≤
      (q^2+q+1+1)*r b^2 + gaps A r q b b ^ 2 +
      (τ+r b+3)*(∑ i, other A r q N a b i) +
      (2*r b+3)*(∑ i, extra A r q a i) + 7*q +
      (((M b).filter (fun i => 0 < r i)).card : ℚ)^2 +
      2*((M b).card + 3*q*τ + gaps A r q b b*r b) := by
  have allsq (i : V) : gaps A r q i b ^ 2 ≤
      r b ^ 2 + (τ+r b+3)*other A r q N a b i +
      (2*r b+3)*extra A r q a i + (if i = b then gaps A r q b b ^ 2 else 0) := by
    by_cases e : i = b
    · subst i
      rw [if_pos rfl]
      have g : 0 ≤ other A r q N a b b := sum_nonneg (fun j _ => d.nn b j)
      have f : 0 ≤ extra A r q a b := add_nonneg (d.nn b a) (le_max_right _ _)
      linarith only [sq_nonneg (r b), mul_nonneg (show 0 ≤ τ+r b+3 by linarith) g,
        mul_nonneg (show 0 ≤ 2*r b+3 by linarith) f]
    rw [if_neg e, add_zero]
    exact d.internal_square a b i ha hk τ (cap i e)
  have sq := sum_le_sum (s := univ) (fun i _ => allsq i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, d.size,
    ← Finset.mul_sum, sum_ite_eq', mem_univ, if_true] at sq
  have weight : (∑ i ∈ M b, r i) ≤ 7*q :=
    (sum_le_sum (fun i _ => le_abs_self (r i))).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => abs_nonneg (r i))).trans
        d.totals.2)
  rw [d.internal_count]
  linarith only [sq,weight,d.internal_pairs (M b),d.internal_load b τ ht hk cap]
theorem neighbor_load (b : V) (hk : 0 ≤ r b) :
    (∑ j ∈ N b, loadAt A r j) ≤ 3*q + q*r b := by
  have eq (i : V) : (∑ j ∈ N b, A j i) = (A*A) b i := by
    have val (j : V) : A b j * A j i = if j ∈ N b then A j i else 0 := by
      simp only [d.neigh, d.sym b j]
      rcases d.bit j b with h|h <;> simp [h]
    simp only [Matrix.mul_apply, val, ← Finset.sum_filter]
    rw [show univ.filter (fun j => j ∈ N b) = N b by ext; simp]
  have up (i : V) : (A*A) b i ≤ 1 + if b = i then q else 0 := by
    have h := d.nn b i
    by_cases e : b = i
    · subst i
      simp [B,J] at h
      simp only [if_true,eq_self]
      linarith
    simp [B,J,e] at h
    simp [e,h]
  unfold loadAt
  rw [sum_comm]
  simp only [← Finset.sum_mul, eq]
  apply le_trans (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (up i) (le_max_right (r i) 0)))
  simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
    if_true, max_eq_left hk]
  linarith [d.budget,d.ep,d.large]
theorem other_total (a b : V) (hk : 0 ≤ r b) :
    (∑ i, other A r q N a b i) ≤
      q*(5 + r b + ∑ j ∈ (N b).erase a, max (r j) 0) := by
  have qp : 0 ≤ q := by linarith [d.ep,d.large]
  have sz : (((N b).erase a).card : ℚ) ≤ 2*q := by
    have h : (((N b).erase a).card : ℚ) ≤ (N b).card := by
      exact_mod_cast card_le_card (erase_subset a (N b))
    linarith [d.degree_upper b]
  have ld : (∑ j ∈ (N b).erase a, loadAt A r j) ≤ 3*q+q*r b :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset a (N b))
      (fun j _ _ => d.load_nonneg j)).trans (d.neighbor_load b hk)
  have flip : (∑ i, other A r q N a b i) =
      ∑ j ∈ (N b).erase a, ∑ i, B A r q i j := Finset.sum_comm
  rw [flip]
  have cap (j : V) : (∑ i, B A r q i j) ≤ 1 + q*max (r j) 0 + loadAt A r j := by
    simp only [fun i => d.bs i j, d.column_sum]
    linarith [d.signed j,mul_le_mul_of_nonneg_left (le_max_left (r j) 0) qp]
  apply le_trans (sum_le_sum (s := (N b).erase a) (fun j _ => cap j))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  linarith only [sz,ld]
theorem extra_total (a : V) :
    (∑ i, extra A r q a i) ≤ 1 + q*r a + s A r a + 7*q := by
  simp only [extra, sum_add_distrib, fun i => d.bs i a, d.column_sum]
  have e : (∑ i, max (-r i) 0) ≤ 7*q :=
    (sum_le_sum (fun i _ => max_le (neg_le_abs (r i)) (abs_nonneg (r i)))).trans d.totals.2
  linarith only [e]
def remainder (A : Matrix V V ℚ) (r : V → ℚ) (q τ : ℚ)
    (N M : V → Finset V) (a b : V) : ℚ :=
  (q+2)*r b^2 + (τ+r b+3)*(q*(5+r b+∑ j ∈ (N b).erase a, max (r j) 0)) +
  (2*r b+3)*(1+q*r a+s A r a+7*q) + 7*q +
  (((M b).filter (fun i => 0 < r i)).card : ℚ)^2 +
  2*((M b).card + 3*q*τ + gaps A r q b b*r b) -
  (2*r b+1)*q*(1+s A r b)
theorem missing_degree (b : V) : ((M b).card : ℚ) = 1 + q*r b + s A r b := by
  have val (j : V) : B A r q b j = if j ∈ M b then 1 else 0 := by
    simp only [d.miss]
    rcases d.bb b j with h|h <;> simp [h]
  rw [← d.column_sum]
  simp only [val, ← Finset.sum_filter]
  rw [show univ.filter (fun j => j ∈ M b) = M b by ext; simp]
  simp
theorem internal_force (a b : V) (ha : a ∈ N b) (hk : 0 ≤ r b) (τ : ℚ)
    (ht : 0 ≤ τ) (cap : ∀ i, i ≠ b → gaps A r q i b ≤ τ) :
    q^2*r b ≤ gaps A r q b b ^ 2 + remainder A r q τ N M a b := by
  have sz := d.missing_degree b
  have bound := d.internal_bound a b ha hk τ ht cap
  unfold remainder
  rw [sz] at bound ⊢
  linarith only [bound,sq_nonneg (1+s A r b),
    mul_le_mul_of_nonneg_left (d.other_total a b hk) (show 0 ≤ τ+r b+3 by linarith),
    mul_le_mul_of_nonneg_left (d.extra_total a) (show 0 ≤ 2*r b+3 by linarith)]
theorem internal_obstruction (a b v : V) (ha : a ∈ N b)
    (hk : r b = 1 ∨ 2 ≤ r b) (τ : ℚ) (ht : 0 ≤ τ)
    (cap : ∀ i, i ≠ b → gaps A r q i b ≤ τ)
    (small : remainder A r q τ N M a b ≤ q^2/8)
    (path : gaps A r q b b ≤ r v * r b + q/64) : False := by
  have qp : 100 ≤ q := by linarith [d.large,d.ep]
  have pos : 1 ≤ r b := by rcases hk with e|e <;> linarith
  have force := d.internal_force a b ha (by linarith) τ ht cap
  have ts : 0 ≤ gaps A r q b b := by rw [d.count]; exact Nat.cast_nonneg _
  have lim : gaps A r q b b ≤ q := by
    rw [d.count]
    have sub : ((N b ∩ M b).card : ℚ) ≤ (N b).card := by
      exact_mod_cast card_le_card (inter_subset_left (s₁ := N b) (s₂ := M b))
    linarith [d.deg b]
  rcases hk with e|e
  · rw [e, mul_one] at path force
    have upper : gaps A r q b b ≤ 23*q/25 := by linarith [d.deg v,d.minD v]
    nlinarith only [force,small,pow_le_pow_left₀ ts upper 2,
      show 0 < q^2 by nlinarith]
  · nlinarith only [force,small,pow_le_pow_left₀ ts lim 2,
      mul_le_mul_of_nonneg_left e (sq_nonneg q),show 0 < q^2 by nlinarith]
theorem path_bound (a b v y : V) (ha : a ∈ N b) (hv : a ∈ N v) (hy : y ∈ N b)
    (ne : v ≠ b) (off : A b v = 0) :
    gaps A r q b b ≤ r v * r b +
      (((N v).card : ℚ) - gaps A r q v y + 3 + s A r v + s A r b) := by
  have common : 1 ≤ (A * A) v b := by
    rw [Matrix.mul_apply]
    have hh := single_le_sum (f := fun j => A v j * A j b)
      (fun j _ => mul_nonneg (d.nnA v j) (d.nnA j b)) (mem_univ a)
    simpa only [d.sym v a,(d.neigh v a).mp hv,(d.neigh b a).mp ha,one_mul] using hh
  have zero : B A r q v b = 0 := by
    have e : B A r q v b = 1 - (A*A) v b := by simp [B,J,ne]
    linarith [d.nn v b]
  have diag : -2 * (A * A) v b ≤ (A * diagonal r * A) v b := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith [mul_le_mul_of_nonneg_right (d.low k) (mul_nonneg (d.nnA v k) (d.nnA k b))]
  have aa : (A*A) v b ≤ 1 := by
    have t := d.nn v b
    simpa [B,J,ne] using t
  have via : gaps A r q v y ≤ (A * B A r q * A) v b := by
    have val : gaps A r q v y = (A * B A r q) v y := by
      simp only [gaps,Matrix.mul_apply,fun j => d.sym j v,fun j => d.bs y j,
        fun j => mul_comm (B A r q j y) (A v j)]
    rw [val]
    have step := single_le_sum (f := fun j => (A * B A r q) v j * A j b)
      (fun j _ => mul_nonneg (sum_nonneg (fun k _ =>
        mul_nonneg (d.nnA v k) (d.nn k j))) (d.nnA j b)) (mem_univ y)
    simpa only [Matrix.mul_apply,(d.neigh b y).mp hy,mul_one] using step
  have union : gaps A r q b b + gaps A r q b v ≤
      (∑ j, A b j) + (B A r q * B A r q) v b := by
    simp only [gaps,Matrix.mul_apply,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    simp only [d.sym j b, d.bs j b]
    rcases d.bit b j with x|x <;> rcases d.bb b j with z|z <;>
      rcases d.bb v j with w|w <;> norm_num [x,z,w]
  have seen : r v-r b ≤ gaps A r q b v := by
    have com := commutator A r q d.sym d.row b v
    rw [off] at com
    have rev : gaps A r q b v = (A * B A r q) b v := by
      simp only [gaps, Matrix.mul_apply, fun j => d.sym j b, fun j => d.bs v j,
        fun j => mul_comm (B A r q j v) (A b j)]
    have non : 0 ≤ (B A r q * A) b v :=
      sum_nonneg (fun j _ => mul_nonneg (d.nn b j) (d.nnA j v))
    linarith only [com,rev,non]
  have id := product A r q d.sym d.row 1 d.size v b ne
  rw [zero] at id
  linarith only [id,via,union,seen,diag,aa,d.row b,d.deg v]
theorem no_internal (a b v y : V) (ha : a ∈ N b) (hv : a ∈ N v) (hy : y ∈ N b)
    (ne : v ≠ b) (off : A b v = 0)
    (hk : r b = 1 ∨ 2 ≤ r b) (τ : ℚ) (ht : 0 ≤ τ)
    (cap : ∀ i, i ≠ b → gaps A r q i b ≤ τ)
    (small : remainder A r q τ N M a b ≤ q^2/8)
    (cover : ((N v).card : ℚ) - gaps A r q v y + 3 + s A r v + s A r b ≤ q/64) :
    False :=
  d.internal_obstruction a b v ha hk τ ht cap
    small ((d.path_bound a b v y ha hv hy ne off).trans (by linarith only [cover]))
end Defect.Frame
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem entry_zero (i j k : V) (hi : A k i = 1) (hj : A k j = 1) :
    B A r q i j = 0 := by
  by_cases e : i = j
  · subst j
    have sq : (A*A) i i = q+1-r i := by
      rw [Matrix.mul_apply, ← d.row i]
      apply sum_congr rfl
      intro x _
      rw [d.sym x i]
      rcases d.bit i x with u|u <;> simp [u]
    simp [B,J,sq]
    ring
  have h := single_le_sum (f := fun x => A i x * A x j)
    (fun x _ => mul_nonneg (d.nnA i x) (d.nnA x j)) (mem_univ k)
  rw [d.sym i k,hi,hj,one_mul] at h
  change 1 ≤ (A*A) i j at h
  have eq : B A r q i j = 1 - (A*A) i j := by simp [B,J,e]
  linarith [d.nn i j]
theorem column_paid (i j b v : V) (link : A b j = 1) (off : A j v = 0)
    (shared : B A r q v b = 0) :
    gaps A r q i b + A i v * (r v - r j) ≤ (A * B A r q * A) i j := by
  have rev : (B A r q * A) v j = (A * B A r q) j v := by
    simp only [Matrix.mul_apply, fun k => d.sym k j, fun k => d.bs v k,
      fun k => mul_comm (B A r q k v) (A j k)]
  have seen : r v - r j ≤ (B A r q * A) v j := by
    have eq := commutator A r q d.sym d.row j v
    rw [off] at eq
    have h : 0 ≤ (B A r q * A) j v :=
      sum_nonneg (fun x _ => mul_nonneg (d.nn j x) (d.nnA x v))
    linarith only [rev,eq,h]
  have step (x : V) :
      B A r q b x * A x i + (if x = v then A i v * (r v - r j) else 0) ≤
        A i x * (B A r q * A) x j := by
    rw [d.bs b x, d.sym x i]
    by_cases e : x = v
    · subst x
      rw [if_pos rfl,shared,zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left seen (d.nnA i v)
    rw [if_neg e,add_zero,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (d.nnA i x)
    have h := single_le_sum (f := fun k => B A r q x k * A k j)
      (fun k _ => mul_nonneg (d.nn x k) (d.nnA k j)) (mem_univ b)
    simpa only [Matrix.mul_apply,link,mul_one] using h
  have h := sum_le_sum (s := univ) (fun x _ => step x)
  rw [Matrix.mul_assoc]
  simpa only [gaps,Matrix.mul_apply,sum_add_distrib,sum_ite_eq',mem_univ,if_true] using h
theorem cap_route (i j b v : V) (ne : i ≠ j)
    (link : A b j = 1) (off : A j v = 0) (shared : B A r q v b = 0)
    (zero : B A r q i j = 0) :
    gaps A r q i b ≤ 3 + (s A r i - A i v*r v) + s A r j +
      A i v*r j + r i*r j := by
  have prod := product A r q d.sym d.row 1 d.size i j ne
  rw [zero] at prod
  have bb : 0 ≤ (B A r q * B A r q) i j :=
    sum_nonneg (fun x _ => mul_nonneg (d.nn i x) (d.nn x j))
  have aa : (A*A) i j ≤ 1 := by simpa [B,J,ne] using d.nn i j
  have diag : -2 * (A * A) i j ≤ (A * diagonal r * A) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith [mul_le_mul_of_nonneg_right (d.low k) (mul_nonneg (d.nnA i k) (d.nnA k j))]
  linarith only [prod,bb,aa,diag,d.column_paid i j b v link off shared]
theorem uniform_cap (routes : Routes A r q) (a b v : V) (ha : a ∈ N b) (hv : a ∈ N v)
    (ne : v ≠ b) (ρ m K : ℚ) (hr : 0 ≤ ρ) (hm : 2 ≤ m) (hk : 2 ≤ K)
    (second : ∀ i, i ≠ v → r i ≤ m)
    (small : ∀ j ∈ (N b).erase a, s A r j ≤ ρ ∧ r j ≤ K)
    (cut : ∀ i, i ≠ b → i = v ∨ ρ < s A r i - A i v*r v → gaps A r q i b ≤ ρ) :
    ∀ i, i ≠ b → gaps A r q i b ≤ 3+2*ρ+K+m*K := by
  intro i ib
  have prod : 4 ≤ m*K := by nlinarith
  by_cases low : gaps A r q i b ≤ ρ
  · linarith
  have iv : i ≠ v := fun e => low (cut i ib (Or.inl e))
  have light : s A r i - A i v*r v ≤ ρ := le_of_not_gt fun h => low (cut i ib (Or.inr h))
  have off : A i b = 0 := by
    rcases d.bit i b with e|e
    · exact e
    exfalso
    apply low
    have empty : N i ∩ M b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨xi,xb⟩ := mem_inter.mp hx
      have z := d.entry_zero b x i e ((d.sym i x).trans ((d.neigh i x).mp xi))
      linarith [(d.miss b x).mp xb]
    rw [d.count,empty,card_empty,Nat.cast_zero]
    exact hr
  obtain ⟨x,z,_,_,xz,ex,ez,ix,iz,bx,bz⟩ := routes b i ib.symm off
  have pick : ∃ j ∈ (N b).erase a, i ≠ j ∧ B A r q i j = 0 := by
    by_cases xa : x = a
    · exact ⟨z,mem_erase.mpr ⟨fun za => xz (xa.trans za.symm),
        (d.neigh b z).mpr ez⟩,iz,bz⟩
    exact ⟨x,mem_erase.mpr ⟨xa,(d.neigh b x).mpr ex⟩,ix,bx⟩
  obtain ⟨j,hj,ij,zero⟩ := pick
  obtain ⟨sj,rj⟩ := small j hj
  obtain ⟨ja,jb⟩ := mem_erase.mp hj
  have jv : A j v = 0 := by
    rcases d.bit j v with e|e
    · exact e
    exact False.elim (ja (card_le_one.mp (d.codeg v b ne) j
      (mem_inter.mpr ⟨(d.neigh v j).mpr e,jb⟩) a (mem_inter.mpr ⟨hv,ha⟩)))
  have share := d.entry_zero v b a ((d.neigh v a).mp hv) ((d.neigh b a).mp ha)
  have paid := d.cap_route i j b v ij ((d.sym b j).trans ((d.neigh b j).mp jb)) jv share zero
  have cross : r i * r j ≤ m*K := by
    by_cases pos : 0 ≤ r j
    · exact mul_le_mul (second i iv) rj pos (by linarith)
    have neg := mul_le_mul_of_nonpos_right (d.low i) (le_of_not_ge pos)
    linarith [d.low j]
  rcases d.bit i v with e|e <;> rw [e] at paid light <;> linarith
theorem route_exclusion (routes : Routes A r q) (a b v y : V)
    (ha : a ∈ N b) (hv : a ∈ N v) (hy : y ∈ N b) (ne : v ≠ b) (off : A b v = 0)
    (pos : r b = 1 ∨ 2 ≤ r b)
    (ρ m K : ℚ) (hr : 0 ≤ ρ) (hm : 2 ≤ m) (hk : 2 ≤ K)
    (second : ∀ i, i ≠ v → r i ≤ m)
    (small : ∀ j ∈ (N b).erase a, s A r j ≤ ρ ∧ r j ≤ K)
    (cut : ∀ i, i ≠ b → i = v ∨ ρ < s A r i - A i v*r v → gaps A r q i b ≤ ρ)
    (err : remainder A r q (3+2*ρ+K+m*K) N M a b ≤ q^2/8)
    (cover : ((N v).card : ℚ) - gaps A r q v y + 3 + s A r v + s A r b ≤ q/64) :
    False :=
  d.no_internal a b v y ha hv hy ne off pos (3+2*ρ+K+m*K) (by nlinarith)
    (d.uniform_cap routes a b v ha hv ne ρ m K hr hm hk second small cut) err cover
omit d in
theorem remainder_estimate (q k T K u z w t ℓ x : ℚ) (hk : 1 ≤ k) (kb : k ≤ K)
    (base : 5 ≤ K) (large : K ≤ T) (scale : 512*K*T ≤ q)
    (ub : u ≤ K) (zb : z ≤ 4*q*T) (wb : w ≤ 2*q*K)
    (tb : t ≤ q) (ln : 0 ≤ ℓ) (lb : ℓ ≤ q/8) (xb : -T ≤ x) :
    (q+2)*k^2 + (T+k+3)*(q*(5+k+u)) + (2*k+3)*z + 7*q +
      ℓ^2 + 2*(w+3*q*T+t*k) - (2*k+1)*q*x ≤ q^2/8 := by
  have kt : T ≤ K*T := by nlinarith
  have qp : 5 ≤ q := by linarith
  have q0 : 0 ≤ q := by linarith
  have qk := mul_le_mul_of_nonneg_left (show K ≤ K*T by linarith) q0
  have qt := mul_le_mul_of_nonneg_left kt q0
  have qq := mul_le_mul_of_nonneg_left (show 1 ≤ K*T by linarith) q0
  have ka : k^2 ≤ K*T := by nlinarith [mul_le_mul kb (kb.trans large) (by linarith) (by linarith)]
  have a := mul_le_mul (show q+2 ≤ 2*q by linarith) ka (sq_nonneg k) (by linarith)
  have b := mul_le_mul (show q*(5+k+u) ≤ q*(3*K) from
    mul_le_mul_of_nonneg_left (by linarith) q0) (show T+k+3 ≤ 3*T by linarith)
    (by linarith) (mul_nonneg q0 (by linarith))
  have c := mul_le_mul zb (show 2*k+3 ≤ 3*K by linarith)
    (by linarith) (by nlinarith)
  have e := mul_le_mul tb kb (by linarith) q0
  have f := mul_le_mul (show -x ≤ T by linarith)
    (mul_le_mul_of_nonneg_right (show 2*k+1 ≤ 3*K by linarith) q0)
    (mul_nonneg (by linarith) q0) (by linarith)
  linarith only [a,b,c,e,f,wb,qk,qt,qq,pow_le_pow_left₀ ln lb 2,
    mul_le_mul_of_nonneg_left scale q0,sq_nonneg q]
theorem small_remainder (a b : V) (T K : ℚ) (hk : 1 ≤ r b) (kb : r b ≤ K)
    (base : 5 ≤ K) (large : K ≤ T) (scale : 512*K*T ≤ q)
    (ra : r a ≤ T) (sb : |1+s A r b| ≤ T)
    (ub : (∑ j ∈ (N b).erase a, max (r j) 0) ≤ K)
    (lb : (((M b).filter (fun i => 0 < r i)).card : ℚ) ≤ q/8) :
    remainder A r q T N M a b ≤ q^2/8 := by
  have tq : T ≤ q := by nlinarith
  have qp : 0 ≤ q := by linarith
  have la : s A r a ≤ 3*q := by
    apply (d.signed a).trans
    apply le_trans _ (show (∑ i, max (r i) 0) ≤ 3*q by linarith [d.budget,d.ep,d.large])
    apply sum_le_sum
    intro i _
    rcases d.bit a i with e|e <;> simp [e]
  have sz := d.missing_degree b
  have tb : gaps A r q b b ≤ q := by
    rw [d.count]
    have sub : ((N b ∩ M b).card : ℚ) ≤ (N b).card := by
      exact_mod_cast card_le_card (inter_subset_left (s₁ := N b) (s₂ := M b))
    linarith [d.deg b]
  unfold remainder
  refine remainder_estimate q (r b) T K _ _ _ _ _ _ hk kb base large scale ub ?_ ?_
    tb (Nat.cast_nonneg _) lb (abs_le.mp sb).1
  · nlinarith [mul_le_mul_of_nonneg_left ra qp]
  · nlinarith [mul_le_mul_of_nonneg_left kb qp,(abs_le.mp sb).2]
theorem signed_erase (a b : V) (ha : a ∈ N b) : s A r b = r a + ∑ j ∈ (N b).erase a, r j := by
  have val (j : V) : A b j * r j = if j ∈ N b then r j else 0 := by
    simp only [d.neigh, d.sym b j]
    rcases d.bit j b with h|h <;> simp [h]
  simp only [s, val, ← Finset.sum_filter]
  rw [show univ.filter (fun j => j ∈ N b) = N b by ext; simp,
    ← add_sum_erase _ _ ha]
theorem path_test (routes : Routes A r q) (a b v y : V)
    (ha : a ∈ N b) (hv : a ∈ N v) (hy : y ∈ N b) (av : a ≠ v)
    (ne : v ≠ b) (off : A b v = 0) (pos : r b = 1 ∨ 2 ≤ r b)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (scale : 512*K*(3+2*ρ+K+m*K) ≤ q)
    (second : ∀ i, i ≠ v → r i ≤ m) (kb : r b ≤ K)
    (mass : (∑ j ∈ (N b).erase a, |r j|) ≤ K)
    (few : (((M b).filter (fun i => 0 < r i)).card : ℚ) ≤ q/8)
    (small : ∀ j ∈ (N b).erase a, s A r j ≤ ρ)
    (cut : ∀ i, i ≠ b → i = v ∨ ρ < s A r i - A i v*r v → gaps A r q i b ≤ ρ)
    (sv : s A r v ≤ ρ) (big : ((N v).card : ℚ) - gaps A r q v y ≤ ρ) : False := by
  let T := 3+2*ρ+K+m*K
  have large : K + m + 1 ≤ T := by unfold T; nlinarith
  have ra := second a av
  have sz := d.signed_erase a b ha
  have sb : |1+s A r b| ≤ T := by
    have h := (abs_sum_le_sum_abs r ((N b).erase a)).trans mass
    rw [abs_le] at h ⊢
    constructor <;> linarith [d.low a]
  have ub : (∑ j ∈ (N b).erase a, max (r j) 0) ≤ K :=
    (sum_le_sum (fun j _ => max_le (le_abs_self (r j)) (abs_nonneg (r j)))).trans mass
  have kk : 1 ≤ r b := by rcases pos with h|h <;> linarith
  have bound := d.small_remainder a b T K kk kb hk (by linarith) scale
    (by linarith) sb ub few
  apply d.route_exclusion routes a b v y ha hv hy ne off pos ρ m K (by linarith) hm
    (by linarith) second _ cut bound
  · change 512*K*T ≤ q at scale
    have rT : ρ ≤ T := by unfold T; nlinarith
    have lim : 512*T ≤ q := by nlinarith
    linarith [(abs_le.mp sb).2]
  · intro j hj
    exact ⟨small j hj, (le_abs_self (r j)).trans
      ((single_le_sum (f := fun x => |r x|) (fun x _ => abs_nonneg (r x)) hj).trans mass)⟩
theorem missing_overlap (a b c : V) (ab : a ∈ N b) (ac : a ∈ N c) (ne : b ≠ c) :
    ((M b ∩ M c).card : ℚ) ≤ 3 + s A r b + s A r c + r b*r c := by
  have eq (x : V) : B A r q b x * B A r q x c = if x ∈ M b ∩ M c then (1 : ℚ) else 0 := by
    rw [d.bs x c]
    simp only [mem_inter,d.miss]
    rcases d.bb b x with h|h <;> rcases d.bb c x with e|e <;> simp [h,e]
  have card : (B A r q * B A r q) b c = ((M b ∩ M c).card : ℚ) := by
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ M b ∩ M c) = M b ∩ M c by ext; simp]
    simp
  have aba : 0 ≤ (A * B A r q * A) b c := sum_nonneg (fun x _ =>
    mul_nonneg (sum_nonneg (fun k _ => mul_nonneg (d.nnA b k) (d.nn k x))) (d.nnA x c))
  have aa : (A*A) b c ≤ 1 := by simpa [B,J,ne] using d.nn b c
  have diag : -2 * (A * A) b c ≤ (A * diagonal r * A) b c := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith [mul_le_mul_of_nonneg_right (d.low k) (mul_nonneg (d.nnA b k) (d.nnA k c))]
  have h := product A r q d.sym d.row 1 d.size b c ne
  rw [d.entry_zero b c a ((d.neigh b a).mp ab) ((d.neigh c a).mp ac)] at h
  linarith only [h,card,aba,aa,diag]
theorem choose_sparse (S : Finset V) (num : S.card = 32)
    (pair : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ((M b ∩ M c).card : ℚ) ≤ q/1024) :
    ∃ b ∈ S, (((M b).filter (fun i => 0 < r i)).card : ℚ) ≤ q/8 := by
  let F (b : V) := (S.erase b).biUnion M
  let Y (b : V) := (M b).filter (fun i => 0 < r i)
  let Z (b : V) := Y b \ F b
  have qp : 381 < q := by linarith [d.large,d.ep]
  have loss (b : V) (hb : b ∈ S) : ((Y b ∩ F b).card : ℚ) ≤ q/32 := by
    unfold F
    rw [inter_biUnion]
    have h := card_biUnion_le (s := S.erase b) (t := fun c => Y b ∩ M c)
    have rat := Nat.cast_le (α := ℚ) |>.mpr h
    rw [Nat.cast_sum] at rat
    apply rat.trans
    calc
      _ ≤ ∑ _c ∈ S.erase b, q/1024 := by
        apply sum_le_sum
        intro c hc
        obtain ⟨ne,mem⟩ := mem_erase.mp hc
        apply le_trans _ (pair b hb c mem ne.symm)
        exact_mod_cast card_le_card (inter_subset_inter (filter_subset _ (M b)) (Subset.refl (M c)))
      _ ≤ q/32 := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hb,num]
        norm_num
        linarith
  have dis : (↑S : Set V).PairwiseDisjoint Z := by
    intro i _ j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have y := (mem_filter.mp (mem_sdiff.mp hy).1).1
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,y⟩)
  by_contra! bad
  have cost (b : V) (hb : b ∈ S) : 3*q/32 ≤ ∑ x ∈ Z b, max (r x) 0 := by
    have h : q/8 < ((Y b).card : ℚ) := bad b hb
    have eq : ((Z b).card : ℚ) + ((Y b ∩ F b).card : ℚ) = (Y b).card := by
      exact_mod_cast card_sdiff_add_card_inter (Y b) (F b)
    calc
      _ ≤ ∑ _x ∈ Z b, (1 : ℚ) := by simp only [sum_const,nsmul_eq_mul,mul_one]; linarith [loss b hb]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have pos : 0 < r x := (mem_filter.mp (mem_sdiff.mp hx).1).2
        rcases d.integral x with e|e
        · linarith
        exact e.trans (le_max_left _ _)
  have u := sum_le_univ_sum_of_nonneg (s := S.biUnion Z) (fun x => le_max_right (r x) 0)
  rw [sum_biUnion dis] at u
  have tot := sum_le_sum cost
  rw [sum_const,nsmul_eq_mul,num] at tot
  norm_num at tot
  linarith only [tot,u,d.budget,qp]
theorem path_family (routes : Routes A r q) (a v : V) (hv : a ∈ N v) (av : a ≠ v)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (scale : 1024*K*(3+2*ρ+K+m*K) ≤ q)
    (second : ∀ i, i ≠ v → r i ≤ m) (sv : s A r v ≤ ρ)
    (S : Finset V) (localData : ∀ b ∈ S, a ∈ N b ∧ v ≠ b ∧ A b v = 0 ∧
      (r b = 1 ∨ 2 ≤ r b) ∧ r b ≤ K ∧ (∑ j ∈ (N b).erase a, |r j|) ≤ K ∧
      (∀ j ∈ (N b).erase a, s A r j ≤ ρ) ∧
      (∀ i, i ≠ b → i = v ∨ ρ < s A r i - A i v*r v → gaps A r q i b ≤ ρ) ∧
      ∃ y ∈ N b, ((N v).card : ℚ) - gaps A r q v y ≤ ρ) :
    S.card ≤ 31 := by
  by_contra! many
  obtain ⟨U,sub,num⟩ := Finset.exists_subset_card_eq (show 32 ≤ S.card by omega)
  have info (b : V) (hb : b ∈ U) :
      a ∈ N b ∧ 1 ≤ r b ∧ r b ≤ K ∧ s A r b ≤ m + K := by
    obtain ⟨ab,_,_,pos,kb,mass,_⟩ := localData b (sub hb)
    refine ⟨ab,by rcases pos with h|h <;> linarith,kb,?_⟩
    rw [d.signed_erase a b ab]
    exact add_le_add (second a av) ((sum_le_sum (fun j _ => le_abs_self (r j))).trans mass)
  have large : 3+2*(m+K)+K*K ≤ K*(3+2*ρ+K+m*K) := by
    have mk : 2*m ≤ m*K := by nlinarith
    have n : 0 ≤ K*(m*K) := by apply mul_nonneg <;> linarith
    nlinarith
  have pairs (b : V) (hb : b ∈ U) (c : V) (hc : c ∈ U) (ne : b ≠ c) :
      ((M b ∩ M c).card : ℚ) ≤ q/1024 := by
    obtain ⟨ab,_,kb,sb⟩ := info b hb
    obtain ⟨ac,pc,kc,sc⟩ := info c hc
    have prod := mul_le_mul kb kc (by linarith) (by linarith)
    linarith only [d.missing_overlap a b c ab ac ne,prod,sb,sc,large,scale]
  obtain ⟨b,hb,few⟩ := d.choose_sparse U num pairs
  obtain ⟨ab,ne,off,pos,kb,mass,small,cut,y,hy,big⟩ := localData b (sub hb)
  have half : 512*K*(3+2*ρ+K+m*K) ≤ q := by linarith [d.ep,d.large]
  exact d.path_test routes a b v y ab hv hy av ne off pos ρ m K hm hr hk half
    second kb mass few small cut sv big
end Defect.Frame
end

section
-- uses note #2474767
-- Source: https://wiki.lefttosolve.com/api/lemmas/19d02bdfc887e1a75092 (via LTS Wiki)
open Matrix Finset
-- Source: Wiki lemma 1b3e0e14abe05a4c2ddf (via LTS Wiki)
-- Adapted from the cited proof. The lower degree ratio is relaxed to 1/9.
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem common_sum (a b c : V) (ab : a ∈ N b) (ac : a ∈ N c) (ne : b ≠ c) :
    (A * B A r q * A) b c + ((M b ∩ M c).card : ℚ) ≤ 3 + s A r b + s A r c + r b*r c := by
  have eq (x : V) : B A r q b x * B A r q x c = if x ∈ M b ∩ M c then (1 : ℚ) else 0 := by
    rw [d.bs x c]
    simp only [mem_inter,d.miss]
    rcases d.bb b x with h|h <;> rcases d.bb c x with e|e <;> simp [h,e]
  have card : (B A r q * B A r q) b c = ((M b ∩ M c).card : ℚ) := by
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ M b ∩ M c) = M b ∩ M c by ext; simp]
    simp
  have aa : (A*A) b c ≤ 1 := by simpa [B,J,ne] using d.nn b c
  have diag : -2 * (A * A) b c ≤ (A * diagonal r * A) b c := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith [mul_le_mul_of_nonneg_right (d.low k) (mul_nonneg (d.nnA b k) (d.nnA k c))]
  have h := product A r q d.sym d.row 1 d.size b c ne
  rw [d.entry_zero b c a ((d.neigh b a).mp ab) ((d.neigh c a).mp ac)] at h
  linarith only [h,card,aa,diag]
end Defect.Frame
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
theorem row_selection (S H : Finset V) (D : V → Finset V)
    (r : V → ℚ) (g : V → V → ℚ) (q ρ K C : ℚ)
    (hp : 0 < ρ) (kp : 0 < K)
    (total : (∑ j, |r j|) ≤ 7*q)
    (dis : (↑S : Set V).PairwiseDisjoint D)
    (gn : ∀ i b, 0 ≤ g i b)
    (inc : (∑ i ∈ H, ∑ b ∈ S, g i b) ≤ C) :
    ∃ U ⊆ S, ((S.card : ℚ) - U.card - H.card)*K*ρ ≤ 14*q*ρ + K*C ∧
      ∀ b ∈ U, r b ≤ K ∧ (∑ j ∈ D b, |r j|) ≤ K ∧
        (∀ j ∈ D b, j ∉ H) ∧ (∀ i ∈ H, g i b ≤ ρ) := by
  let f (j : V) : ℚ := if j ∈ H then 1 else 0
  let load (b : V) := ∑ j ∈ D b, |r j|
  let hits (b : V) := ∑ j ∈ D b, f j
  let row (b : V) := ∑ i ∈ H, g i b
  let cost (b : V) := (|r b| + load b)*ρ + K*row b + K*ρ*hits b
  let U := S.filter (fun b => cost b < K*ρ)
  have sub : U ⊆ S := filter_subset _ _
  have fn (j : V) : 0 ≤ f j := by unfold f; split <;> norm_num
  have ln (b : V) : 0 ≤ load b := sum_nonneg (fun _ _ => abs_nonneg _)
  have hn (b : V) : 0 ≤ hits b := sum_nonneg (fun _ _ => fn _)
  have rn (b : V) : 0 ≤ row b := sum_nonneg (fun _ _ => gn _ _)
  have pp := mul_pos kp hp
  have cn (b : V) : 0 ≤ cost b := add_nonneg
    (add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (ln b)) hp.le)
      (mul_nonneg kp.le (rn b))) (mul_nonneg pp.le (hn b))
  refine ⟨U,sub,?_,?_⟩
  · have weights := (sum_le_univ_sum_of_nonneg (s := S) (fun j => abs_nonneg (r j))).trans total
    have mass := (sum_le_univ_sum_of_nonneg (s := S.biUnion D)
      (fun j => abs_nonneg (r j))).trans total
    have count := sum_le_univ_sum_of_nonneg (s := S.biUnion D) fn
    rw [sum_biUnion dis] at mass count
    have eq : (∑ j, f j) = (H.card : ℚ) := by
      simp only [f, ← Finset.sum_filter]
      rw [show univ.filter (fun j => j ∈ H) = H by ext; simp]
      simp
    rw [eq] at count
    have cap : (∑ b ∈ S, row b) ≤ C := by unfold row; rw [sum_comm]; exact inc
    have pay : (∑ _b ∈ S \ U, K*ρ) ≤ ∑ b ∈ S, cost b := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S \ U ⊆ S from sdiff_subset)
        (fun b _ _ => cn b))
      apply sum_le_sum
      intro b hb
      obtain ⟨mem,out⟩ := mem_sdiff.mp hb
      exact le_of_not_gt (fun h => out (mem_filter.mpr ⟨mem,h⟩))
    simp only [cost,load,hits,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,
      Nat.cast_sub (card_le_card sub),sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at pay
    linarith only [pay,mul_le_mul_of_nonneg_right (add_le_add weights mass) hp.le,
      mul_le_mul_of_nonneg_left count pp.le,mul_le_mul_of_nonneg_left cap kp.le]
  · intro b hb
    have ok : cost b < K*ρ := (mem_filter.mp hb).2
    unfold cost at ok
    have l := mul_nonneg (ln b) hp.le
    have h := mul_nonneg pp.le (hn b)
    have u := mul_nonneg kp.le (rn b)
    have v := mul_nonneg (abs_nonneg (r b)) hp.le
    refine ⟨(le_abs_self _).trans (le_of_mul_le_mul_right (by linarith) hp),
      le_of_mul_le_mul_right (by linarith) hp,?_,?_⟩
    · intro j hj mem
      have one : 1 ≤ hits b := by
        have e := single_le_sum (f := f) (fun x _ => fn x) hj
        simpa only [hits,f,if_pos mem] using e
      linarith only [ok,l,v,u,mul_le_mul_of_nonneg_left one pp.le]
    · intro i hi
      have e : g i b ≤ row b := single_le_sum (f := fun x => g x b) (fun x _ => gn x b) hi
      exact e.trans (le_of_mul_le_mul_left (by linarith) kp)
end Defect
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem gap_total (i a : V) :
    (∑ b ∈ N a, gaps A r q i b) = (A * B A r q * A) i a := by
  have val (b : V) : (A * B A r q) i b * A b a =
      if b ∈ N a then gaps A r q i b else 0 := by
    simp only [d.neigh]
    rcases d.bit b a with h|h
    · simp [h]
    simp only [h,mul_one,eq_self,if_true,gaps,Matrix.mul_apply,fun k => d.sym k i,
      fun k => d.bs b k,fun k => mul_comm (B A r q k b) (A i k)]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [val,← Finset.sum_filter]
  rw [show univ.filter (fun b => b ∈ N a) = N a by ext; simp]
theorem select_family (a v : V) (hv : a ∈ N v) (av : a ≠ v)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (scale : 1024*K*(3+2*ρ+K+m*K) ≤ q)
    (second : ∀ i, i ≠ v → r i ≤ m) (sv : s A r v ≤ ρ) (rv : 0 ≤ r v)
    (int : ∀ b, r b ≤ 1 ∨ 2 ≤ r b)
    (H : Finset V) (cover : ∀ i, i = v ∨ ρ < s A r i - A i v*r v → i ∈ H)
    (S : Finset V) (candidates : ∀ b ∈ S, a ∈ N b ∧ v ≠ b ∧ A b v = 0 ∧
      ∃ y ∈ N b, ((N v).card : ℚ) - gaps A r q v y ≤ ρ) :
    ∃ U ⊆ S, ((S.card : ℚ) - U.card - H.card)*K*ρ ≤ 14*q*ρ + K*(H.card*(4650*q)) ∧
      ∀ b ∈ U, a ∈ N b ∧ v ≠ b ∧ A b v = 0 ∧
      (r b = 1 ∨ 2 ≤ r b) ∧ r b ≤ K ∧ (∑ j ∈ (N b).erase a, |r j|) ≤ K ∧
      (∀ j ∈ (N b).erase a, s A r j ≤ ρ) ∧
      (∀ i, i ≠ b → i = v ∨ ρ < s A r i - A i v*r v → gaps A r q i b ≤ ρ) ∧
      ∃ y ∈ N b, ((N v).card : ℚ) - gaps A r q v y ≤ ρ := by
  let D (b : V) := (N b).erase a
  have sub : S ⊆ N a := by
    intro b hb
    exact (d.neigh a b).mpr ((d.sym b a).trans ((d.neigh b a).mp (candidates b hb).1))
  have dis : (↑S : Set V).PairwiseDisjoint D := by
    intro b hb c hc ne
    apply Finset.disjoint_left.mpr
    intro j bj cj
    obtain ⟨ja,jb⟩ := mem_erase.mp bj
    exact ja (card_le_one.mp (d.codeg b c ne) j (mem_inter.mpr ⟨jb,(mem_erase.mp cj).2⟩)
      a (mem_inter.mpr ⟨(candidates b hb).1,(candidates c hc).1⟩))
  have gn (i b : V) : 0 ≤ gaps A r q i b := by rw [d.count]; exact Nat.cast_nonneg _
  have inc : (∑ i ∈ H, ∑ b ∈ S, gaps A r q i b) ≤ H.card*(4650*q) := by
    have row (i : V) : (∑ b ∈ S, gaps A r q i b) ≤ 4650*q := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => gn i b))
      rw [d.gap_total]
      exact d.linear i a
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := H) (fun i _ => row i)
  obtain ⟨U,us,num,good⟩ := row_selection S H D r (gaps A r q) q ρ K _
    (by linarith) (by linarith) d.totals.2 dis gn inc
  refine ⟨U,us,num,?_⟩
  intro b hb
  obtain ⟨ab,ne,off,y,hy,big⟩ := candidates b (us hb)
  obtain ⟨kb,mass,clean,cut⟩ := good b hb
  have small (j : V) (hj : j ∈ D b) : s A r j ≤ ρ := by
    obtain ⟨ja,jb⟩ := mem_erase.mp hj
    have jv : A j v = 0 := by
      rcases d.bit j v with e|e
      · exact e
      exact False.elim (ja (card_le_one.mp (d.codeg v b ne) j
        (mem_inter.mpr ⟨(d.neigh v j).mpr e,jb⟩) a (mem_inter.mpr ⟨hv,ab⟩)))
    exact le_of_not_gt (fun h => clean j hj (cover j (Or.inr (by rw [jv]; linarith))))
  refine ⟨ab,ne,off,?_,kb,mass,small,fun i _ e => cut i (cover i e),y,hy,big⟩
  have sb : s A r b ≤ m+K := by
    rw [d.signed_erase a b ab]
    exact add_le_add (second a av) ((sum_le_sum (fun j _ => le_abs_self (r j))).trans mass)
  have via : gaps A r q v y ≤ (A * B A r q * A) v b := by
    rw [← d.gap_total]
    exact single_le_sum (f := gaps A r q v) (fun j _ => gn v j) hy
  have pos : 1 ≤ r b := by
    rcases d.integral b with e|e
    · have paid := d.common_sum a v b hv ab ne
      have left : 0 ≤ ((M v ∩ M b).card : ℚ) := Nat.cast_nonneg _
      have high : 3+2*ρ+K+m*K ≤ K*(3+2*ρ+K+m*K) := by
        apply le_mul_of_one_le_left <;> nlinarith
      have mult := mul_nonpos_of_nonneg_of_nonpos rv e
      have mk : m ≤ m*K := by nlinarith
      linarith only [paid,left,high,mult,mk,scale,d.minD v,via,big,sv,sb,hm,hr,hk]
    exact e
  rcases int b with e|e
  · exact Or.inl (le_antisymm e pos)
  exact Or.inr e
end Defect.Frame
-- Source: Wiki lemma b1caee5238dbb33ea569 (via LTS Wiki)
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem heavy_rows (v : V) (ρ m : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ)
    (second : ∀ i, i ≠ v → r i ≤ m) :
    ∃ H : Finset V, (H.card : ℚ)*ρ^2 ≤ ρ^2 + (3*q + 2*q*m)*(3*q) ∧
      ∀ i, i = v ∨ ρ < s A r i - A i v*r v → i ∈ H := by
  let p (j : V) := if j = v then (0 : ℚ) else max (r j) 0
  let P (i : V) := ∑ j, A i j * p j
  have qp : 2 ≤ q := by linarith [d.ep,d.large]
  have pn (j : V) : 0 ≤ p j := by unfold p; split <;> simp
  have pb (j : V) : p j ≤ m := by
    unfold p
    split
    · linarith
    · exact max_le (second j (by assumption)) (by linarith)
  have budget : (∑ j, p j) ≤ 3*q := by
    apply le_trans _ (show (∑ j, max (r j) 0) ≤ 3*q by linarith [d.budget,d.ep,d.large])
    apply sum_le_sum
    intro j _
    unfold p
    split <;> simp
  have bound (i : V) : s A r i - A i v*r v ≤ P i := by
    have val (j : V) : A i j * r j ≤ A i j * p j + if j = v then A i v * r v else 0 := by
      by_cases e : j = v
      · simp [p,e]
      simpa [p,e] using mul_le_mul_of_nonneg_left (le_max_left (r j) 0) (d.nnA i j)
    have h := sum_le_sum (s := univ) (fun j _ => val j)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at h
    unfold s P
    linarith only [h]
  have weight (k : V) : (∑ i, A k i * P i) ≤ 3*q + 2*q*m := by
    have eq : (∑ i, A k i * P i) = ∑ j, (A*A) k j * p j := by
      simp only [P, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [sum_comm]
    have ent (j : V) : (A*A) k j * p j ≤ p j + if j = k then 2*q*m else 0 := by
      by_cases e : j = k
      · subst j
        have t := d.nn k k
        simp [B,J] at t
        simp only [eq_self, if_true]
        have h : (A*A) k k ≤ 1+2*q := by linarith [d.low k]
        linarith only [mul_le_mul_of_nonneg_right h (pn k),
          mul_le_mul_of_nonneg_left (pb k) (show 0 ≤ 2*q by linarith)]
      have t : (A*A) k j ≤ 1 := by simpa [B,J,Ne.symm e] using d.nn k j
      simpa only [if_neg e,add_zero,one_mul] using mul_le_mul_of_nonneg_right t (pn j)
    rw [eq]
    have u := sum_le_sum (s := univ) (fun j _ => ent j)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at u
    linarith only [u,budget]
  have total : (∑ i, P i ^ 2) ≤ (3*q + 2*q*m)*(3*q) := by
    have eq (i : V) : P i ^ 2 = ∑ k, A k i * P i * p k := by
      rw [sq]
      calc
        P i * P i = (∑ k, A i k * p k) * P i := rfl
        _ = _ := by
          rw [Finset.sum_mul]
          apply sum_congr rfl
          intro k _
          rw [d.sym i k,mul_right_comm]
    simp only [eq]
    rw [sum_comm]
    simp only [← Finset.sum_mul]
    apply le_trans (sum_le_sum (s := univ)
      (fun k _ => mul_le_mul_of_nonneg_right (weight k) (pn k)))
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left budget (by nlinarith)
  let R := univ.filter (fun i => ρ < P i)
  refine ⟨insert v R,?_,?_⟩
  · have few : (R.card : ℚ)*ρ^2 ≤ (3*q+2*q*m)*(3*q) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ ((sum_le_univ_sum_of_nonneg (s := R) (fun i => sq_nonneg (P i))).trans total)
      apply sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (by linarith) (mem_filter.mp hi).2.le _
    have card : ((insert v R).card : ℚ) ≤ R.card + 1 := by exact_mod_cast card_insert_le v R
    linarith only [few,mul_le_mul_of_nonneg_right card (sq_nonneg ρ)]
  · intro i hi
    rcases hi with e|e
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,e.trans_le (bound i)⟩))
-- uses note #2462471
-- Source: team note 2462471
theorem few_paths (routes : Routes A r q) (a v : V) (hv : a ∈ N v) (av : a ≠ v)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (unit : q = 4096*K*ρ) (fit : 3+K+m*K ≤ 2*ρ)
    (second : ∀ i, i ≠ v → r i ≤ m) (sv : s A r v ≤ ρ) (rv : 0 ≤ r v)
    (int : ∀ b, r b ≤ 1 ∨ 2 ≤ r b)
    (S : Finset V) (candidates : ∀ b ∈ S, a ∈ N b ∧ v ≠ b ∧ A b v = 0 ∧
      ∃ y ∈ N b, ((N v).card : ℚ) - gaps A r q v y ≤ ρ) :
    ((S.card : ℚ)-31)*K ≤ 14*q +
      K*(1 + (3+2*m)*3*(4096*K)^2)*(1 + 4650*(4096*K)) := by
  have hp : 0 < ρ := by linarith
  have kp : 0 < K := by linarith
  have scale : 1024*K*(3+2*ρ+K+m*K) ≤ q := by
    linarith only [unit,mul_le_mul_of_nonneg_left fit kp.le]
  obtain ⟨H,count,cover⟩ := d.heavy_rows v ρ m hm hr second
  have ch : (H.card : ℚ) ≤ 1 + (3+2*m)*3*(4096*K)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [unit] at count
    linarith only [count]
  obtain ⟨U,_,loss,localData⟩ := d.select_family a v hv av ρ m K hm hr hk scale
    second sv rv int H cover S candidates
  have small : (U.card : ℚ) ≤ 31 := by
    exact_mod_cast d.path_family routes a v hv av ρ m K hm hr hk scale second sv U localData
  have bound : ((S.card : ℚ)-31)*K ≤ 14*q + K*H.card*(1+4650*(4096*K)) := by
    apply le_of_mul_le_mul_right _ hp
    rw [unit] at loss ⊢
    linarith only [loss,mul_le_mul_of_nonneg_right small (mul_pos kp hp).le]
  exact bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ch kp.le) (by linarith)))
end Defect.Frame
-- uses note #2463314
-- uses note #2463318
-- uses note #2463325
-- uses note #2463329
-- uses note #2463331
-- Source: team notes 2463314, 2463318, 2463325, 2463329, 2463331
namespace Defect.Frame
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℚ} {r : V → ℚ} {q E L : ℚ} {N M : V → Finset V}
variable (d : Frame A r q E L N M)
include d
theorem first_load {v y a : V} {K m : ℚ} (hv : 2*E ≤ r v) (hy : y ∈ Y A r q E L v)
    (light : r y ≤ K) (hm : 0 ≤ m) (ma : r a ≤ m)
    (ea : A a v = 1) (ya : y ≠ a) (hit : B A r q y a = 0) :
    q+1-r v-(7*E+K+3+K*m) ≤ ∑ j ∈ (N a).erase v, max (r j) 0 := by
  have pos : 0 ≤ r y := by linarith [d.positive hy]
  have avoid (k : V) (e : k ∈ ({v} : Finset V)) : A y k = 0 := by
    rw [mem_singleton.mp e]
    exact d.avoid hy hv
  have pay := charge A r q d.sym d.row d.size d.bit d.nn d.low {v} v y a
    (mem_singleton_self _) ea avoid pos ya hit
  have eq : univ.filter (fun k => k ∉ ({v} : Finset V) ∧ A a k = 1) = (N a).erase v := by
    ext k
    simp [d.neigh,d.sym a k]
  rw [eq,card_singleton,Nat.cast_one] at pay
  have full := d.full hv hy
  unfold gaps at full
  have mult : r y * r a ≤ K*m := (mul_le_mul_of_nonneg_left ma pos).trans
    (mul_le_mul_of_nonneg_right light hm)
  linarith only [full,pay,light,mult,d.signed y,(mem_filter.mp hy).2.2.1]
theorem load_budget {v a b : V} {m : ℚ} (hv : 2*E ≤ r v) (loop : A v v = 0)
    (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b) (ea : A a v = 1) (eb : A b v = 1)
    (hm : 0 ≤ m) (second : ∀ i, i ≠ v → r i ≤ m) :
    s A r v + r v + ((Y A r q E L v).card : ℚ) +
      (∑ x ∈ (N a).erase v, max (r x) 0) + (∑ x ∈ (N b).erase v, max (r x) 0) ≤
      2*q+381+2*m+2 := by
  let p (x : V) := max (r x) 0
  let D (i : V) := (N i).erase v
  let R := Y A r q E L v
  let P := insert v (N v ∪ (D a ∪ D b))
  have pn (x : V) : 0 ≤ p x := le_max_right _ _
  have vanish : v ∉ N v := fun h => by linarith [(d.neigh v v).mp h]
  have nov : v ∉ R := by
    intro h
    have e : r v ≤ L := (mem_filter.mp h).2.2.2
    nlinarith [d.lsq,d.lp,d.ep]
  have off : Disjoint R (N v) := by
    apply Finset.disjoint_left.mpr
    intro x hx nx
    linarith [d.avoid hx hv,(d.neigh v x).mp nx]
  have dis : Disjoint (D a) (D b) := by
    apply Finset.disjoint_left.mpr
    intro k ka kb
    obtain ⟨ne,e⟩ := mem_erase.mp ka
    exact ne (card_le_one.mp (d.codeg a b ab) k (mem_inter.mpr ⟨e,(mem_erase.mp kb).2⟩)
      v (mem_inter.mpr ⟨(d.neigh a v).mpr ((d.sym v a).trans ea),
        (d.neigh b v).mpr ((d.sym v b).trans eb)⟩))
  have one (i : V) : (R ∩ D i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨xx,xd⟩ := mem_inter.mp hx
    obtain ⟨zz,zd⟩ := mem_inter.mp hz
    exact d.separate hv xx zz i ((d.sym i x).trans ((d.neigh i x).mp (mem_erase.mp xd).2))
      ((d.sym i z).trans ((d.neigh i z).mp (mem_erase.mp zd).2))
  have hits : (R ∩ P).card ≤ 2 := by
    have sub : R ∩ P ⊆ (R ∩ D a) ∪ (R ∩ D b) := by
      intro x hx
      obtain ⟨xr,xp⟩ := mem_inter.mp hx
      rcases mem_insert.mp xp with e|e
      · exact False.elim (nov (e ▸ xr))
      rcases mem_union.mp e with h|h
      · exact False.elim (Finset.disjoint_left.mp off xr h)
      exact inter_union_distrib_left R (D a) (D b) ▸ mem_inter.mpr ⟨xr,h⟩
    exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (one a) (one b)))
  have ycost : (R.card : ℚ) - 2 ≤ ∑ x ∈ R \ P, p x := by
    have n : R.card ≤ (R \ P).card + 2 := by
      have := card_sdiff_add_card_inter R P
      omega
    have m' : (R.card : ℚ) ≤ (R \ P).card + 2 := by exact_mod_cast n
    calc
      _ ≤ ∑ _x ∈ R \ P, (1 : ℚ) := by simp; linarith
      _ ≤ _ := sum_le_sum (fun x hx => (d.positive (mem_sdiff.mp hx).1).trans (le_max_left _ _))
  have both : (N v ∩ (D a ∪ D b)).card ≤ 2 := by
    rw [inter_union_distrib_left]
    have small (i : V) (ne : v ≠ i) : (N v ∩ D i).card ≤ 1 :=
      (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset v (N i)))).trans (d.codeg v i ne)
    exact (card_union_le _ _).trans (add_le_add (small a va) (small b vb))
  have loss : (∑ x ∈ N v ∩ (D a ∪ D b), p x) ≤ 2*m := by
    calc
      _ ≤ ∑ _x ∈ N v ∩ (D a ∪ D b), m := by
        apply sum_le_sum
        intro x hx
        exact max_le (second x (fun e => vanish (e ▸ (mem_inter.mp hx).1))) hm
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast both) hm
  have net : s A r v ≤ ∑ x ∈ N v, p x := by
    have eq (x : V) : A v x * r x = if x ∈ N v then r x else 0 := by
      simp only [d.neigh,d.sym v x]
      rcases d.bit x v with h|h <;> simp [h]
    simp only [s,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ N v) = N v by ext; simp]
    exact sum_le_sum (fun x _ => le_max_left _ _)
  have total := (sum_le_univ_sum_of_nonneg (s := P ∪ (R \ P)) pn).trans d.budget
  have apart : Disjoint P (R \ P) := Finset.disjoint_left.mpr
    (fun _ h k => (mem_sdiff.mp k).2 h)
  rw [sum_union apart] at total
  have pc : (∑ x ∈ P, p x) = p v + ∑ x ∈ N v ∪ (D a ∪ D b), p x :=
    sum_insert (by simp [D,vanish])
  have union : (∑ x ∈ N v ∪ (D a ∪ D b), p x) + (∑ x ∈ N v ∩ (D a ∪ D b), p x) =
      (∑ x ∈ N v, p x) + ∑ x ∈ D a ∪ D b, p x := sum_union_inter
  rw [sum_union dis] at union
  have pv : r v ≤ p v := le_max_left _ _
  unfold D R p at *
  linarith only [pv,net,pc,total,union,loss,ycost]
theorem center_load (routes : Routes A r q) {v y : V} {K m : ℚ}
    (hv : 2*E ≤ r v) (loop : A v v = 0)
    (hy : y ∈ Y A r q E L v) (light : r y ≤ K)
    (hm : 0 ≤ m) (second : ∀ i, i ≠ v → r i ≤ m) :
    s A r v ≤ 381 + 3000000*E + 2*m + 2*(7*E+K+3+K*m) := by
  have vy : v ≠ y := by
    intro eq
    have e := (mem_filter.mp hy).2.2.2
    have le : L < 2*E := by nlinarith [d.lsq,d.lp,d.ep]
    linarith [congrArg r eq]
  obtain ⟨a,b,va,vb,ab,ea,eb,ya,yb,ha,hb⟩ := routes v y vy (d.avoid hy hv)
  have la := d.first_load hv hy light hm (second a va.symm) ea ya ha
  have lb := d.first_load hv hy light hm (second b vb.symm) eb yb hb
  have cap := d.load_budget hv loop va vb ab ea eb hm second
  linarith only [cap,la,lb,d.card_Y v]
theorem witness_count (routes : Routes A r q) {v a : V}
    (hv : 2*E ≤ r v) (ha : a ∈ N v) (av : a ≠ v)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (unit : q = 4096*K*ρ) (fit : 3+K+m*K ≤ 2*ρ) (scale : 6*E ≤ ρ)
    (second : ∀ i, i ≠ v → r i ≤ m) (sv : s A r v ≤ ρ)
    (int : ∀ b, r b ≤ 1 ∨ 2 ≤ r b)
    (T : Finset V) (sub : T ⊆ Y A r q E L v)
    (hit : ∀ y ∈ T, y ≠ a ∧ B A r q y a = 0) :
    ((T.card : ℚ)-32)*K ≤ 14*q +
      K*(1 + (3+2*m)*3*(4096*K)^2)*(1 + 4650*(4096*K)) := by
  have chooseB (y : V) (hy : y ∈ T) : ∃ b, A b a = 1 ∧ A b y = 1 := by
    obtain ⟨ya,z⟩ := hit y hy
    have eq : (A*A) y a = 1 := by simp [B,J,ya] at z; linarith
    by_contra! bad
    have nil : (A*A) y a = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro b _
      rw [d.sym y b]
      rcases d.bit b a with e|e
      · simp [e]
      · rcases d.bit b y with f|f
        · simp [f]
        exact False.elim (bad b e f)
    linarith
  let f (y : V) := if h : y ∈ T then (chooseB y h).choose else v
  have info (y : V) (hy : y ∈ T) : A (f y) a = 1 ∧ A (f y) y = 1 := by
    simp only [f,dif_pos hy]
    exact (chooseB y hy).choose_spec
  have inj : Set.InjOn f ↑T := by
    intro y hy z hz eq
    have e := (info y hy).2
    rw [eq] at e
    exact d.separate hv (sub hy) (sub hz) (f z) e (info z hz).2
  let S := T.image f \ N v
  have cand (b : V) (hb : b ∈ S) : a ∈ N b ∧ v ≠ b ∧ A b v = 0 ∧
      ∃ y ∈ N b, ((N v).card : ℚ) - gaps A r q v y ≤ ρ := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
    obtain ⟨ea,ey⟩ := info y hy
    have ne : v ≠ f y := by
      intro e
      rw [← e,d.sym v y,d.avoid (sub hy) hv] at ey
      linarith
    have off : A (f y) v = 0 := (d.bit _ _).resolve_right (fun h => out ((d.neigh v _).mpr h))
    exact ⟨(d.neigh _ _).mpr ((d.sym _ _).trans ea),ne,off,y,
      (d.neigh _ _).mpr ((d.sym _ _).trans ey),by linarith [d.full hv (sub hy),d.deg v]⟩
  have cap := d.few_paths routes a v ha av ρ m K hm hr hk unit fit second sv
    (by linarith [d.ep]) int S cand
  have small : (T.image f ∩ N v).card ≤ 1 := by
    apply le_trans _ (d.codeg a v av)
    apply card_le_card
    intro b hb
    obtain ⟨e,mem⟩ := mem_inter.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    exact mem_inter.mpr ⟨(d.neigh _ _).mpr (info y hy).1,mem⟩
  have card : T.card ≤ S.card+1 := by
    have cnt := card_sdiff_add_card_inter (T.image f) (N v)
    have eq := card_image_of_injOn inj
    unfold S
    omega
  have c : (T.card : ℚ) ≤ S.card+1 := by exact_mod_cast card
  linarith only [cap,mul_le_mul_of_nonneg_right c (show 0 ≤ K by linarith)]
theorem one_large (routes : Routes A r q) {v : V}
    (hv : 2*E ≤ r v) (loop : A v v = 0)
    (ρ m K : ℚ) (hm : 2 ≤ m) (hr : m ≤ ρ) (hk : 5 ≤ K)
    (unit : q = 4096*K*ρ) (fit : 3+K+m*K ≤ 2*ρ)
    (slack : 381 + 3000000*E + 2*m + 2*(7*E+K+3+K*m) ≤ ρ)
    (second : ∀ i, i ≠ v → r i ≤ m)
    (int : ∀ b, r b ≤ 1 ∨ 2 ≤ r b) :
    (r v - 3000000*E)*K ≤ 3*q + 60*(32*K + 14*q +
      K*(1 + (3+2*m)*3*(4096*K)^2)*(1 + 4650*(4096*K))) := by
  let R := Y A r q E L v
  let T := R.filter (fun y => r y ≤ K)
  let F := (N v).filter (fun a => q/10 ≤ cost A r v a)
  let Z (a : V) := T.filter (fun y => y ≠ a ∧ B A r q y a = 0)
  let W := 32*K + 14*q + K*(1 + (3+2*m)*3*(4096*K)^2)*(1 + 4650*(4096*K))
  have kp : 0 ≤ K := by linarith
  have mp : 0 ≤ m := by linarith
  have qp : 0 < q := by linarith [d.large,d.ep]
  have km := mul_nonneg kp mp
  have sc : 6*E ≤ ρ := by linarith [d.ep]
  have qt : 512*ρ ≤ q := by nlinarith
  have tail : ((R.card : ℚ)-T.card)*K ≤ 3*q := by
    have b : (∑ _y ∈ R \ T, K) ≤ ∑ y, max (r y) 0 := by
      apply le_trans _ (sum_le_univ_sum_of_nonneg (s := R \ T) (fun y => le_max_right (r y) 0))
      apply sum_le_sum
      intro y hy
      obtain ⟨yy,out⟩ := mem_sdiff.mp hy
      exact (le_of_not_ge (fun h => out (mem_filter.mpr ⟨yy,h⟩))).trans (le_max_left (r y) 0)
    have sub : T ⊆ R := filter_subset _ _
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at b
    linarith [d.budget,d.ep,d.large]
  have starts : (F.card : ℚ) ≤ 60 := by
    have sub : F ⊆ N v := filter_subset _ _
    have cap : (∑ _i ∈ F, q/10) ≤ 6*q := by
      apply le_trans _ (d.score v)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := cost A r v)
        (fun _ _ _ => add_nonneg (le_max_right _ _)
          (sum_nonneg (fun _ _ => le_max_right _ _))))
      exact sum_le_sum (fun _ h => (mem_filter.mp h).2)
    rw [sum_const,nsmul_eq_mul] at cap
    exact le_of_mul_le_mul_right (by linarith only [cap]) qp
  have cover : T ⊆ F.biUnion Z := by
    intro y hy
    obtain ⟨yy,light⟩ := mem_filter.mp hy
    have vy : v ≠ y := by
      intro eq
      have t := (mem_filter.mp yy).2.2.2
      have l : L < 2*E := by nlinarith [d.lsq,d.lp,d.ep]
      linarith [congrArg r eq]
    obtain ⟨a,_,va,_,_,ea,_,ya,_,hit,_⟩ := routes v y vy (d.avoid yy hv)
    have pay := d.first_load hv yy light mp (second a va.symm) ea ya hit
    have high : q/10 ≤ cost A r v a := by
      have eq : univ.filter (fun j => j ∉ ({v} : Finset V) ∧ A a j = 1) = (N a).erase v := by
        ext j
        simp [d.neigh,d.sym a j]
      unfold cost
      rw [eq]
      linarith [d.deg v,d.minD v,le_max_right (r a) (0 : ℚ),d.ep]
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨(d.neigh v a).mpr ea,high⟩,
      mem_filter.mpr ⟨hy,ya,hit⟩⟩
  have wp : 0 ≤ W := by unfold W; positivity
  have small (a : V) (ha : a ∈ F) : ((Z a).card : ℚ)*K ≤ W := by
    by_cases empty : Z a = ∅
    · simpa [empty] using wp
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨yy,light⟩ := mem_filter.mp (mem_filter.mp hy).1
    have sv := (d.center_load routes hv loop yy light mp second).trans slack
    have ea := (mem_filter.mp ha).1
    have av : a ≠ v := by
      intro e
      subst a
      linarith [(d.neigh v v).mp ea]
    have z : Z a ⊆ Y A r q E L v :=
      fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have h := d.witness_count routes hv ea av ρ m K hm hr hk unit fit sc second sv int
      (Z a) z (fun _ h => (mem_filter.mp h).2)
    unfold W
    linarith only [h]
  have raw : T.card ≤ ∑ a ∈ F, (Z a).card := (card_le_card cover).trans card_biUnion_le
  have cnt := Nat.cast_le (α := ℚ) |>.mpr raw
  rw [Nat.cast_sum] at cnt
  have tot := sum_le_sum small
  rw [← Finset.sum_mul,sum_const,nsmul_eq_mul] at tot
  have cum : (T.card : ℚ)*K ≤ 60*W :=
    (mul_le_mul_of_nonneg_right cnt kp).trans (tot.trans (mul_le_mul_of_nonneg_right starts wp))
  have get : r v - 3000000*E ≤ (R.card : ℚ) := d.card_Y v
  unfold W at cum
  linarith only [tail,cum,mul_le_mul_of_nonneg_right get kp]
theorem sublinear (routes : Routes A r q) (loop : ∀ v, A v v = 0)
    (int : ∀ b, r b ≤ 1 ∨ 2 ≤ r b) (K : ℚ) (hk : 5 ≤ K)
    (size : 10^26*K^5*E ≤ q) (v : V) : r v*K ≤ 1000*q := by
  have qp : 0 < q := by linarith [d.ep,d.large]
  have kp : 0 < K := by linarith
  have ep : 0 < E := by linarith [d.ep]
  have k1 : 1 ≤ K := by linarith
  have step (n : ℕ) : K^n * E ≤ K^(n+1) * E := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg kp.le _) k1) ep.le
  have w1 : K ≤ K*E := le_mul_of_one_le_right kp.le (by linarith [d.ep])
  have w2 : K^2 ≤ K^2*E := le_mul_of_one_le_right (sq_nonneg K) (by linarith [d.ep])
  have w3 : K^3 ≤ K^3*E := le_mul_of_one_le_right (pow_nonneg kp.le _) (by linarith [d.ep])
  have w4 : K^4 ≤ K^4*E := le_mul_of_one_le_right (pow_nonneg kp.le _) (by linarith [d.ep])
  have c1 : K*E ≤ K^2*E := by simpa using step 1
  have c2 : K^2*E ≤ K^3*E := step 2
  have c3 : K^3*E ≤ K^4*E := step 3
  have c4 : K^4*E ≤ K^5*E := step 4
  by_contra! large
  have hv : 2*E ≤ r v := by
    apply le_of_mul_le_mul_right _ kp
    linarith only [size,w1,hk,c1,c2,c3,c4,large]
  let m := 50000*K*E
  have hm : 2 ≤ m := by unfold m; linarith only [hk,w1]
  have second (i : V) (ne : i ≠ v) : r i ≤ m := by
    by_cases pos : r i ≤ 0
    · linarith
    have prod := d.two_large routes v i ne.symm
    rw [max_eq_left (show 0 ≤ r v by linarith),max_eq_left (le_of_not_ge pos)] at prod
    apply le_of_mul_le_mul_left _ qp
    unfold m
    linarith only [mul_le_mul_of_nonneg_right large.le (le_of_not_ge pos),
      mul_le_mul_of_nonneg_right prod kp.le,mul_nonneg qp.le (le_of_not_ge pos)]
  let ρ := q/(4096*K)
  have den : 0 < 4096*K := by linarith
  have unit : q = 4096*K*ρ := (mul_div_cancel₀ q den.ne').symm
  have hr : m ≤ ρ := by
    apply le_of_mul_le_mul_left _ den
    rw [← unit]
    unfold m
    linarith only [hk,w1,c1,c2,c3,c4,size]
  have fit : 3+K+m*K ≤ 2*ρ := by
    apply le_of_mul_le_mul_left _ den
    rw [mul_left_comm (4096*K) 2 ρ,← unit]
    unfold m
    linarith only [hk,w1,w2,c1,c2,c3,c4,size]
  have slack : 381+3000000*E+2*m+2*(7*E+K+3+K*m) ≤ ρ := by
    apply le_of_mul_le_mul_left _ den
    rw [← unit]
    unfold m
    linarith only [hk,w1,w2,c1,c2,c3,c4,size]
  have bound := d.one_large routes hv (loop v) ρ m K hm hr hk unit fit slack second int
  unfold m at bound
  linarith only [hk,w1,w2,w3,w4,c1,c2,c3,c4,size,bound,large]
end Defect.Frame
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/7035f1bfb1e6581f9fc8 (via LTS Wiki)
open Matrix Finset
-- Source: Wiki lemma 79b22c42769cbd281ff6 (via LTS Wiki)
-- Adapted from the cited proof. The lower degree ratio is relaxed to 1/9.
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
theorem graph_inputs (N : V → Finset V) (q L : ℕ)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (irr : ∀ x, x ∉ N x)
    (size : Fintype.card V = q^2+q+2) (large : 100000000*L^2 ≤ q)
    (lp : 2 ≤ L) (scale : q ≤ L^3)
    (minD : ∀ i, q ≤ 9*(N i).card) (maxD : ∀ i, (N i).card ≤ q+3)
    (codeg : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1)
    (budget : (∑ i, (q+1-(N i).card)) ≤ 2*q+381)
    (linear : ∀ i j, i ≠ j →
      (∑ y ∈ N j, ((N i).filter (fun x => Disjoint (N x) (N y))).card) ≤ 4650*q)
    (paths : ∀ v y, v ≠ y → y ∉ N v → ∃ a ∈ N v, ∃ b ∈ N v, a ≠ b ∧
      (N a ∩ N y).Nonempty ∧ (N b ∩ N y).Nonempty) :
    ∃ (A : Matrix V V ℚ) (r : V → ℚ) (M : V → Finset V),
      Frame A r q ((L : ℚ)^2) L N M ∧ Frame.Routes A r q ∧
      (∀ v, A v v = 0) ∧ (∀ b, r b ≤ 1 ∨ 2 ≤ r b) ∧
      ∀ i, max (r i) 0 = ((q+1-(N i).card : ℕ) : ℚ) := by
  let A : Matrix V V ℚ := Matrix.of fun i j => if j ∈ N i then 1 else 0
  let r (i : V) := (q : ℚ)+1-(N i).card
  let M (i : V) := univ.filter fun j => i ≠ j ∧ Disjoint (N i) (N j)
  have ae (i j : V) : A i j = if j ∈ N i then 1 else 0 := rfl
  have asy (i j : V) : A i j = A j i := by simp only [ae,sym i j]
  have an (i j : V) : A i j = 1 ↔ j ∈ N i := by simp [ae]
  have aa (i j : V) : (A * A) i j = ((N i ∩ N j).card : ℚ) := by
    have eq (k : V) : A i k * A k j = if k ∈ N i ∩ N j then (1 : ℚ) else 0 := by
      rw [asy k j]
      by_cases h : k ∈ N i <;> by_cases t : k ∈ N j <;> simp [ae,h,t]
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ N i ∩ N j) = N i ∩ N j by ext; simp]
    simp
  have be (i j : V) : B A r q i j = if j ∈ M i then 1 else 0 := by
    by_cases ne : i = j
    · subst j
      simp [B,J,aa,r,M]
      ring
    have val : B A r q i j = 1 - ((N i ∩ N j).card : ℚ) := by simp [B,J,aa,ne]
    rw [val]
    by_cases dj : Disjoint (N i) (N j)
    · simp [M,ne,dj,disjoint_iff_inter_eq_empty.mp dj]
    have nz : (N i ∩ N j).card ≠ 0 := fun h => dj (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
    have one : (N i ∩ N j).card = 1 := by have := codeg i j ne; omega
    simp [one,M,dj]
  have mass (i : V) : max (r i) 0 = ((q+1-(N i).card : ℕ) : ℚ) := by
    unfold r
    by_cases h : (N i).card ≤ q+1
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,max_eq_left]
      exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))
  have rect (i j : V) : (A * B A r q * A) i j ≤ 4650*(q : ℚ) := by
    have col (y : V) : (A * B A r q) i y =
        (((N i).filter (fun x => y ∈ M x)).card : ℚ) := by
      simp only [Matrix.mul_apply,ae,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
      rw [show univ.filter (fun x => x ∈ N i) = N i by ext; simp]
      simp only [be,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have ac (y : V) : A y j = if y ∈ N j then 1 else 0 := asy y j
    rw [Matrix.mul_apply]
    simp only [ac,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    rw [show univ.filter (fun y => y ∈ N j) = N j by ext; simp]
    simp only [col,← Nat.cast_sum]
    have cmp : (∑ y ∈ N j, ((N i).filter (fun x => y ∈ M x)).card) ≤ 4650*q := by
      by_cases ne : i = j
      · subst j
        apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        apply sum_eq_zero
        intro y hy
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x hx h
        exact Finset.disjoint_left.mp (mem_filter.mp h).2.2 ((sym i x).mp hx) ((sym i y).mp hy)
      apply le_trans _ (linear i j ne)
      apply sum_le_sum
      intro y _
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp (mem_filter.mp hx).2).2.2⟩
    exact_mod_cast cmp
  have frame : Frame A r q ((L : ℚ)^2) L N M := by
    refine ⟨?_,?_,?_,le_rfl,?_,asy,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,codeg,?_,rect⟩
    · exact_mod_cast large
    · have : (2 : ℚ) ≤ L := by exact_mod_cast lp
      nlinarith
    · exact_mod_cast lp
    · rw [← pow_succ]
      exact_mod_cast scale
    · intro i j
      rw [ae]
      split <;> simp
    · intro i
      simp [ae,r]
    · rw [size]
      push_cast
      ring
    · intro i
      unfold r
      have h : ((N i).card : ℚ) ≤ q+3 := by exact_mod_cast maxD i
      linarith
    · intro i
      unfold r
      rcases le_or_gt (q+1) (N i).card with h|h
      · exact Or.inl (sub_nonpos.mpr (by exact_mod_cast h))
      · have h' : ((N i).card : ℚ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ h
        exact Or.inr (by linarith)
    · intro i j
      simp only [be,M,mem_filter,mem_univ,true_and,show (i ≠ j) ↔ (j ≠ i) from ⟨Ne.symm,Ne.symm⟩,
        disjoint_comm (a := N i) (b := N j)]
    · intro i j
      rw [be]
      split <;> simp
    · intro i x
      rw [an,sym]
    · intro i x
      simp [be]
    · intro i
      unfold r
      ring
    · intro i
      exact_mod_cast minD i
    · simp only [mass,← Nat.cast_sum]
      exact_mod_cast budget
  have route : Frame.Routes A r q := by
    intro v y ne zero
    have no : y ∉ N v := fun h => zero_ne_one (zero.symm.trans ((an y v).mpr ((sym v y).mp h)))
    obtain ⟨a,ha,b,hb,ab,pa,pb⟩ := paths v y ne no
    have hit (x : V) (p : (N x ∩ N y).Nonempty) : B A r q y x = 0 := by
      rw [be,if_neg]
      intro hx
      exact p.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hx).2.2.symm)
    exact ⟨a,b,fun h => irr v (h.symm ▸ ha),fun h => irr v (h.symm ▸ hb),ab,
      (an a v).mpr ((sym v a).mp ha),(an b v).mpr ((sym v b).mp hb),
      fun h => no (h.symm ▸ ha),fun h => no (h.symm ▸ hb),hit a pa,hit b pb⟩
  refine ⟨A,r,M,frame,route,?_,?_,mass⟩
  · intro v
    simp [ae,irr]
  · intro b
    unfold r
    rcases le_or_gt q (N b).card with h|h
    · have t : (q : ℚ) ≤ (N b).card := by exact_mod_cast h
      exact Or.inl (by linarith)
    have t : ((N b).card : ℚ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt h
    exact Or.inr (by linarith)
end Defect
-- uses note #2463640
-- Source: team note 2463640
namespace Defect
variable {V : Type} [Fintype V] [DecidableEq V]
theorem graph_sublinear (N : V → Finset V) (q L : ℕ)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (irr : ∀ x, x ∉ N x)
    (size : Fintype.card V = q^2+q+2) (large : 100000000*L^2 ≤ q)
    (lp : 2 ≤ L) (scale : q ≤ L^3)
    (minD : ∀ i, q ≤ 9*(N i).card) (maxD : ∀ i, (N i).card ≤ q+3)
    (codeg : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1)
    (budget : (∑ i, (q+1-(N i).card)) ≤ 2*q+381)
    (linear : ∀ i j, i ≠ j →
      (∑ y ∈ N j, ((N i).filter (fun x => Disjoint (N x) (N y))).card) ≤ 4650*q)
    (paths : ∀ v y, v ≠ y → y ∉ N v → ∃ a ∈ N v, ∃ b ∈ N v, a ≠ b ∧
      (N a ∩ N y).Nonempty ∧ (N b ∩ N y).Nonempty)
    (K : ℕ) (hk : 5 ≤ K) (big : 10^26*K^5*L^2 ≤ q) (v : V) :
    (q+1-(N v).card)*K ≤ 1000*q := by
  obtain ⟨A,r,M,frame,route,loop,int,mass⟩ := graph_inputs N q L sym irr size large lp scale
    minD maxD codeg budget linear paths
  have h := frame.sublinear route loop int K (by exact_mod_cast hk) (by exact_mod_cast big) v
  have t : max (r v) 0 * K ≤ 1000*(q : ℚ) := by
    rcases le_total (r v) 0 with e|e
    · rw [max_eq_right e,zero_mul]
      positivity
    · rwa [max_eq_left e]
  rw [mass] at t
  exact_mod_cast t
end Defect
end

section
-- uses note #2474114
-- Source: https://wiki.lefttosolve.com/api/lemmas/edc8a83188808ad5d60f (via LTS Wiki)
section
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
open OpenPaths CriticalOrders
lemma gaps_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (∑ y ∈ G.neighborFinset j,
        ((G.neighborFinset i).filter (fun a =>
          Disjoint (G.neighborFinset a) (G.neighborFinset y))).card) =
     RowColumn.pairCount G (G.neighborFinset i) (G.neighborFinset j) := by
  apply sum_congr rfl
  intro y _
  apply congrArg Finset.card
  apply filter_congr
  intro a _
  simp only [Finset.disjoint_left, mem_neighborFinset, RowColumn.zeroPair]
lemma inputs (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 2000000 ≤ q) (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hf : (cycleGraph 4).Free G) (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (hr : TwoRoutes G) :
    (∀ i, q ≤ 9 * (G.neighborFinset i).card) ∧
    (∀ i, (G.neighborFinset i).card ≤ q+3) ∧
    (∀ i j, i ≠ j → (G.neighborFinset i ∩ G.neighborFinset j).card ≤ 1) ∧
    (∑ i, (q+1-(G.neighborFinset i).card)) ≤ 2*q+381 ∧
    (∀ v y, v ≠ y → y ∉ G.neighborFinset v → ∃ a ∈ G.neighborFinset v,
      ∃ b ∈ G.neighborFinset v, a ≠ b ∧
      (G.neighborFinset a ∩ G.neighborFinset y).Nonempty ∧
      (G.neighborFinset b ∩ G.neighborFinset y).Nonempty) := by
  obtain ⟨minimum,maximum,_,budget⟩ := CriticalDegrees.uniform G q (by omega) he hn hf hedge
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [G.card_neighborFinset_eq_degree]
    have := minimum i
    omega
  · intro i
    rw [G.card_neighborFinset_eq_degree]
    have := maximum i
    omega
  · intro i j h
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_inter, mem_neighborFinset] at ha hb
    exact CenterMerge.unique_center hf h ha.1 ha.2 hb.1 hb.2
  · simp only [card_neighborFinset_eq_degree]
    exact budget.trans (by omega)
  · intro i j hij hm
    rw [mem_neighborFinset] at hm
    obtain ⟨a,b,c,d,ne,ia,ab,bj,ic,cd,dj⟩ := hr i j hij hm
    refine ⟨a, (G.mem_neighborFinset _ _).mpr ia,c,(G.mem_neighborFinset _ _).mpr ic,
      ne,⟨b,?_⟩,⟨d,?_⟩⟩
    · simp [ab,bj.symm]
    · simp [cd,dj.symm]
lemma base_large {K L q : ℕ} (hk : 5 ≤ K) (big : 10^26*K^5*L^2 ≤ q) :
    100000000*L^2 ≤ q := by
  have bh : 100000000 ≤ 10^26*K^5 := by
    have := Nat.one_le_pow 5 K (by omega)
    omega
  exact (Nat.mul_le_mul_right (L^2) bh).trans big
theorem sublinear (G : SimpleGraph V) [DecidableRel G.Adj] {q L K : ℕ}
    (hq : 2000000 ≤ q) (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hf : (cycleGraph 4).Free G) (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (hr : TwoRoutes G) (hl : 2 ≤ L) (hk : 5 ≤ K)
    (sc : q ≤ L^3) (big : 10^26*K^5*L^2 ≤ q) (x : V) :
    (q+1-G.degree x)*K ≤ 1000*q := by
  obtain ⟨mi,ma,co,bu,pa⟩ := inputs G hq he hn hf hedge hr
  have large := base_large hk big
  have gaps (i j : V) (ne : i ≠ j) :
      (∑ y ∈ G.neighborFinset j,
        ((G.neighborFinset i).filter (fun a =>
          Disjoint (G.neighborFinset a) (G.neighborFinset y))).card) ≤ 4650*q := by
    exact (gaps_eq G i j).trans_le (linear G hq he hn hf hedge i j ne)
  have sym : ∀ i j, j ∈ G.neighborFinset i ↔ i ∈ G.neighborFinset j :=
    fun i j => (G.mem_neighborFinset i j).trans
      ((G.adj_comm i j).trans (G.mem_neighborFinset j i).symm)
  have irr : ∀ i, i ∉ G.neighborFinset i := fun i h => G.loopless.irrefl _
    ((G.mem_neighborFinset i i).mp h)
  have endgame := Defect.graph_sublinear (V := V) (fun v => G.neighborFinset v) q L
    sym irr hn large hl sc mi ma co bu gaps pa K hk big x
  rw [G.card_neighborFinset_eq_degree] at endgame
  exact endgame
lemma scale_exists {q K : ℕ} (hk : 5 ≤ K) (h : (8*10^26*K^5)^3 ≤ q) :
    ∃ L : ℕ, 2 ≤ L ∧ q ≤ L^3 ∧ 10^26*K^5*L^2 ≤ q := by
  have ge : 2 ≤ 8*10^26*K^5 := by
    have := Nat.one_le_pow 5 K (by omega)
    omega
  have hq : 2 ≤ q := by
    have he := Nat.pow_le_pow_left ge 3
    omega
  have ex : ∃ t : ℕ, q ≤ t^3 :=
    ⟨q, by simpa using Nat.pow_le_pow_right (n := q) (by omega) (by decide : 1 ≤ 3)⟩
  let L := Nat.find ex
  have hs : q ≤ L^3 := Nat.find_spec ex
  have hl : 2 ≤ L := by
    by_contra! h
    have := Nat.pow_le_pow_left (show L ≤ 1 by omega) 3
    omega
  have ht : (L-1)^3 < q :=
    lt_of_not_ge (Nat.find_min ex (show L-1 < L by omega))
  have gt : 8*10^26*K^5 ≤ L := by
    by_contra! hn
    have := Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)
    omega
  refine ⟨L,hl,hs,?_⟩
  have hc := Nat.pow_le_pow_left (show L ≤ 2*(L-1) by omega) 3
  rw [mul_pow] at hc
  have hb := Nat.mul_le_mul_right (L^2) gt
  linarith
end Merger
end
section
open scoped Classical
namespace Merger
lemma balance {q r : ℕ} (hq : 0 < q) (hr : r ≤ q+1)
    (test : ∀ K : ℕ, 5 ≤ K → (8*10^26*K^5)^3 ≤ q → r*K ≤ 1000*q) :
    r^15 ≤ 10^126*q^14 := by
  let C : ℕ := (8*10^26)^3
  have hc : 1 ≤ C := by unfold C; norm_num
  have ex : ∃ t : ℕ, q < C*t^15 := by
    refine ⟨q+1, lt_of_lt_of_le (Nat.lt_succ_self q) ?_⟩
    calc q+1 = 1 * (q+1)^1 := by simp
         _ ≤ C*(q+1)^15 := Nat.mul_le_mul hc
           (Nat.pow_le_pow_right (by omega) (by decide))
  let t := Nat.find ex
  have upper : q < C*t^15 := Nat.find_spec ex
  have ht : 0 < t := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at upper
  have lower : (8*10^26*(t-1)^5)^3 ≤ q := by
    rw [mul_pow, ← pow_mul]
    exact le_of_not_gt (Nat.find_min ex (show t-1 < t by omega))
  have bound : r*(t-1) ≤ 1000*q := by
    by_cases h : 5 ≤ t-1
    · exact test _ h lower
    · have := Nat.mul_le_mul_left r (show t-1 ≤ 4 by omega)
      omega
  have small : r*t ≤ 1002*q := by
    have := congrArg (r * ·) (show t = t-1 + 1 by omega)
    rw [mul_add,mul_one] at this
    omega
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    r^15*q ≤ r^15*(C*t^15) := Nat.mul_le_mul_left _ upper.le
    _ = C*(r*t)^15 := by rw [mul_pow]; ac_rfl
    _ ≤ C*(1002*q)^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = C*1002^15*q^15 := by rw [mul_pow,mul_assoc]
    _ ≤ 10^126*q^15 := Nat.mul_le_mul_right _ (by unfold C; norm_num)
    _ = 10^126*q^14*q := by rw [mul_assoc, ← pow_succ]
end Merger
end
section
open Finset SimpleGraph PencilCompletion NearPlane
open scoped Classical
namespace Merger
variable {V : Type} [Fintype V] [DecidableEq V]
open OpenPaths CriticalOrders
theorem power_bound (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 0 < q) (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (hf : (cycleGraph 4).Free G) (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card)
    (hr : TwoRoutes G) (x : V) :
    (q+1-G.degree x)^15 ≤ 10^126*q^14 := by
  refine balance hq (Nat.sub_le _ _) ?_
  intro K hk big
  obtain ⟨L,hl,sc,low⟩ := scale_exists hk big
  have large := base_large hk low
  have := Nat.one_le_pow 2 L (by omega)
  exact sublinear G (by omega) he hn hf hedge hr hl hk sc low x
theorem extremal_power {k : ℕ} (hk : 0 < k) (all : TwoCopies (size (4^k)))
    (G : SimpleGraph (Fin (size (4^k)))) [DecidableRel G.Adj]
    (hf : C.Free G) (tight : G.edgeFinset.card = extremalNumber (size (4^k)) C)
    (x : Fin (size (4^k))) :
    (4^k+1-G.degree x)^15 ≤ 10^126*(4^k)^14 := by
  have he : Even (4^k : ℕ) := (by decide : Even (4 : ℕ)).pow_of_ne_zero hk.ne'
  refine power_bound G (by positivity) he (Fintype.card_fin _) hf ?_ (routes all hf tight) x
  have ex := excess hk all
  have par := he.mul_right ((4^k+1)^2)
  unfold cap at ex
  obtain ⟨z,hz⟩ := par
  omega
end Merger
end
end

-- Source: https://wiki.lefttosolve.com/api/lemmas/79bf4d9e7761fd8c1aba (via LTS Wiki)
section
open Finset
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos1104.erdos_1104.variants.lower.R1.H1.lean#L2455-L2481 (via LTS Wiki)
-- Adapted to rational weights and a uniform cost for each repeated point.
omit [Fintype V] in
theorem incidence (T : Finset V) (F : V → Finset V) (w : V → ℚ)
    (L M C : ℚ) (hm : ∀ x, w x ≤ M)
    (hc : 0 ≤ C) (hM : 0 ≤ M)
    (row : ∀ i ∈ T, L ≤ ∑ x ∈ F i, w x)
    (pairCap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ((F i ∩ F j).card : ℚ) ≤ C) :
    T.card * L ≤ (∑ x ∈ T.biUnion F, w x) + T.card^2 * C * M := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := ih (fun j hj => row j (mem_insert_of_mem hj))
      (fun j hj k hk => pairCap j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have cap : ((F i ∩ T.biUnion F).card : ℚ) ≤ T.card*C := by
      rw [inter_biUnion]
      refine (Nat.cast_le.mpr (card_biUnion_le (s := T) (t := fun j => F i ∩ F j))).trans ?_
      rw [Nat.cast_sum]
      have b := sum_le_sum (s := T) (fun j hj =>
        pairCap i (mem_insert_self i T) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
      simpa only [sum_const,nsmul_eq_mul] using b
    have used : (∑ x ∈ F i ∩ T.biUnion F, w x) ≤ T.card*C*M := by
      refine le_trans (sum_le_sum fun x _ => hm x) ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cap hM
    have eq : (∑ x ∈ F i ∪ T.biUnion F, w x) + (∑ x ∈ F i ∩ T.biUnion F, w x) =
        (∑ x ∈ F i, w x) + (∑ x ∈ T.biUnion F, w x) := sum_union_inter
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have extra := mul_nonneg (mul_nonneg (show 0 ≤ (T.card : ℚ)+1 by positivity) hc) hM
    linarith only [eq,h,row i (mem_insert_self i T),used,extra]
omit [Fintype V] in
theorem volume (T : Finset V) (F : V → Finset V) (S : Finset V) (L C : ℚ)
    (hc : 0 ≤ C) (sub : ∀ i ∈ T, F i ⊆ S)
    (row : ∀ i ∈ T, L ≤ (F i).card)
    (pairCap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ((F i ∩ F j).card : ℚ) ≤ C) :
    T.card * L ≤ (S.card : ℚ) + T.card^2*C := by
  have u : T.biUnion F ⊆ S := biUnion_subset.mpr sub
  have a := incidence T F (fun _ => 1) L 1 C
    (fun _ => le_rfl) hc (by norm_num) (by simpa using row) pairCap
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  exact a.trans (add_le_add (Nat.cast_le.mpr (card_le_card u)) le_rfl)
omit [DecidableEq V] in
theorem weight_bound (p : V → ℚ) (q : ℚ) (hp : ∀ x, 0 ≤ p x)
    (mass : (∑ x, p x) ≤ 3*q) (T : Finset V) (a b : ℚ) (hb : 0 ≤ b)
    (floor : ∀ x ∈ T, a ≤ b*p x) : T.card * a ≤ b*(3*q) := by
  have h := sum_le_sum floor
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg hp).trans mass) hb)
omit [Fintype V] in
theorem meet_bound (N : V → Finset V)
    (cap : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ 1)
    (S U : Finset V) :
    (S.biUnion fun a => (U.erase a).biUnion fun b => N a ∩ N b).card ≤ S.card * U.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _a ∈ S, U.card := by
      apply sum_le_sum
      intro a _
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _b ∈ U.erase a, 1 :=
          sum_le_sum fun b hb => cap a b (mem_erase.mp hb).1.symm
        _ ≤ U.card := by simpa only [sum_const,smul_eq_mul,mul_one] using
            (card_erase_le (a := a) (s := U))
    _ = _ := by simp
omit [Fintype V] in
theorem serve (T C : Finset V) (N : V → Finset V)
    (hit : ∀ y ∈ T, ∃ x ∈ C, x ∈ N y)
    (sep : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (N y) (N z)) :
    T.card ≤ C.card := by
  classical
  have : T ⊆ C.biUnion fun x => T.filter fun y => x ∈ N y := by
    intro y hy
    obtain ⟨x,hx,hn⟩ := hit y hy
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hn⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ C, 1 := by
      apply sum_le_sum
      intro x _
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨h,i⟩ := mem_filter.mp hy
      obtain ⟨k,j⟩ := mem_filter.mp hz
      exact by_contra fun ne => disjoint_left.mp (sep y h z k ne) i j
    _ = _ := by simp
end Narrow
open Finset
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
structure System (N Y : V → Finset V) (p : V → ℚ) (H R : Finset V) (q K : ℚ) : Prop where
  huge : (10:ℚ)^40 ≤ K
  scale : (10:ℚ)^40*K ≤ q
  nn : ∀ i, 0 ≤ p i
  bound : ∀ i, p i ≤ K
  mass : (∑ i, p i) ≤ 3*q
  sym : ∀ i j, i ∈ N j ↔ j ∈ N i
  cap : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1
  hubs : H.card ≤ 2
  rich : R.card ≤ 400
  many : ∀ i, (10:ℚ)^8 ≤ p i → p i ≤ 100*((Y i).card : ℚ)
  common : ∀ i j, i ≠ j → ((Y i ∩ Y j).card : ℚ) ≤ K/(10:ℚ)^27
  separate : ∀ i, ∀ y ∈ Y i, ∀ z ∈ Y i, y ≠ z →
    100*p y*p z ≤ q → Disjoint (N y) (N z)
  paths : ∀ i, ∀ y ∈ Y i, ∃ a ∈ N i, ∃ b ∈ N i, a ≠ b ∧
    (a ∈ H ∨ q ≤ 10*p y*p a) ∧ (b ∈ H ∨ q ≤ 10*p y*p b) ∧
    (i ∉ H → ∃ z ∈ N y, z ∈ N a ∧ (z ∈ R ∨ q ≤ 10*p i*p z))
namespace System
variable {N Y : V → Finset V} {p : V → ℚ} {H R : Finset V} {q K : ℚ}
    (d : System N Y p H R q K)
include d
theorem kp : 0 < K := by linarith only [d.huge]
theorem qp : 0 < q := by linarith only [d.huge,d.scale]
theorem cone (i y : V) (hi : i ∉ H.biUnion
    (fun a => (H.erase a).biUnion fun b => N a ∩ N b)) (hy : y ∈ Y i) :
    q ≤ (10*K)*p y := by
  obtain ⟨a,ha,b,hb,ab,x,z,_⟩ := d.paths i y hy
  have pay (a : V) (h : q ≤ 10*p y*p a) : q ≤ (10*K)*p y := by
    linarith only [h,mul_le_mul_of_nonneg_left (d.bound a) (d.nn y)]
  rcases x with x|x
  · rcases z with z|z
    · exact False.elim (hi (mem_biUnion.mpr ⟨a,x,mem_biUnion.mpr
        ⟨b,mem_erase.mpr ⟨ab.symm,z⟩,mem_inter.mpr ⟨(d.sym a i).mp ha,(d.sym b i).mp hb⟩⟩⟩))
    · exact pay b z
  · exact pay a x
theorem few :
    (univ.filter fun x => (K:ℚ) ≤ 10000000*p x).card ≤ 1000000000004 := by
  let J := univ.filter fun y => q ≤ 10*K*p y
  let B := H.biUnion fun a => (H.erase a).biUnion fun b => N a ∩ N b
  let L := univ.filter fun x => K ≤ 10000000*p x
  have jb : (J.card : ℚ) ≤ 30*K := by
    have cost := weight_bound p q d.nn d.mass J q (10*K)
      (mul_nonneg (by norm_num) d.kp.le) (fun x hx => (mem_filter.mp hx).2)
    apply le_of_mul_le_mul_right _ d.qp
    linarith only [cost]
  have bb : B.card ≤ 4 := (meet_bound N d.cap H H).trans (Nat.mul_le_mul d.hubs d.hubs)
  have small : (L \ B).card < 1000000000000 := by
    by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq many
    have je (i : V) (hi : i ∈ T) : Y i ⊆ J := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ y,d.cone i y (mem_sdiff.mp (ts hi)).2 hy⟩
    have row (i : V) (hi : i ∈ T) : K/1000000000 ≤ ((Y i).card : ℚ) := by
      have h : K ≤ 10000000*p i := (mem_filter.mp (mem_sdiff.mp (ts hi)).1).2
      have m := d.many i (by linarith only [h,d.huge])
      linarith only [h,m]
    have inc := volume T Y J (K/1000000000) (K/(10:ℚ)^27)
      (by have := d.kp; positivity) je row (fun i _ j _ ne => d.common i j ne)
    rw [tc] at inc
    norm_num at inc
    linarith only [inc,jb,d.kp]
  have cut := card_sdiff_add_card_inter L B
  have hit := card_le_card (inter_subset_right (s₁ := L) (s₂ := B))
  change L.card ≤ _
  omega
theorem force (i : V) (hi : (10:ℚ)^16 ≤ p i) :
    let D := H ∪ (univ.filter fun x => 1000000*q ≤ K*p x)
    ∃ a ∈ N i, ∃ b ∈ N i, a ≠ b ∧ a ∈ D ∧ b ∈ D := by
  let L := univ.filter fun x => K ≤ 10000000*p x
  have row := d.many i (by linarith only [hi])
  have free : ¬Y i ⊆ L := by
    intro sub
    have u : ((Y i).card : ℚ) ≤ 1000000000004 := by
      exact_mod_cast (card_le_card sub).trans d.few
    linarith only [row,u,hi]
  obtain ⟨y,hy,notL⟩ := not_subset.mp free
  have hyk : 10000000*p y < K :=
    lt_of_not_ge fun h => notL (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨a,ha,b,hb,ne,x,z,_⟩ := d.paths i y hy
  have pay (u : V) (h : u ∈ H ∨ q ≤ 10*p y*p u) :
      u ∈ H ∪ (univ.filter fun x => 1000000*q ≤ K*p x) := by
    rcases h with t|t
    · exact mem_union_left _ t
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _, by
        linarith only [t,mul_le_mul_of_nonneg_right hyk.le (d.nn u)]⟩
  exact ⟨a,ha,b,hb,ne,pay a x,pay b z⟩
end System
end Narrow
namespace Narrow.System
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {N Y : V → Finset V} {p : V → ℚ} {H R : Finset V} {q K : ℚ}
    (d : System N Y p H R q K)
include d
theorem off {i a b : V} (hi : i ∉ N i) (ha : a ∈ N i) (hb : b ∈ N i)
    (ab : a ≠ b) (aH : a ∈ H) (bH : b ∈ H) : i ∉ H := by
  intro h
  have ia : i ≠ a := by rintro rfl; contradiction
  have ib : i ≠ b := by rintro rfl; contradiction
  have sub : ({i,a,b} : Finset V) ⊆ H := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption
  have cnt := (card_le_card sub).trans d.hubs
  simp [ia,ib,ab] at cnt
theorem capture (i : V) (hi : i ∉ N i) (y : V) (hy : y ∈ Y i) :
    let D := H ∪ (univ.filter fun x => 1000000*q ≤ K*p x)
    let C := (D ∪ R) ∪ (H.biUnion fun a => (D.erase a).biUnion fun b => N a ∩ N b)
    ∃ z ∈ C, z ∈ N y := by
  intro D C
  by_cases heavy : (10:ℚ)^16 ≤ p y
  · obtain ⟨a,ha,_,_,_,h,_⟩ := d.force y heavy
    exact ⟨a,mem_union_left _ (mem_union_left _ h),ha⟩
  obtain ⟨a,ha,b,hb,ab,A,B,back⟩ := d.paths i y hy
  have needs (u : V) (h : u ∈ H ∨ q ≤ 10*p y*p u) : u ∈ H := by
    rcases h with t|t
    · exact t
    · have lim := mul_le_mul_of_nonneg_left (d.bound u) (d.nn y)
      have sm := mul_le_mul_of_nonneg_right (le_of_not_ge heavy) d.kp.le
      exfalso
      linarith only [t,lim,sm,d.scale,d.kp]
  have ah := needs a A
  have un := d.off hi ha hb ab ah (needs b B)
  obtain ⟨z,hz,hza,pay⟩ := back un
  refine ⟨z,?_,hz⟩
  rcases pay with zr|zp
  · exact mem_union_left _ (mem_union_right _ zr)
  have zh : (10:ℚ)^16 ≤ p z := by
    apply le_of_mul_le_mul_left _ d.kp
    linarith only [mul_le_mul_of_nonneg_right (d.bound i) (d.nn z),zp,d.scale,d.kp]
  obtain ⟨s,hs,t,ht,st,sD,tD⟩ := d.force z zh
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨a,ah,mem_biUnion.mpr ?_⟩
  by_cases e : s = a
  · exact ⟨t,mem_erase.mpr ⟨e ▸ st.symm,tD⟩,mem_inter.mpr ⟨hza,(d.sym t z).mp ht⟩⟩
  · exact ⟨s,mem_erase.mpr ⟨e,sD⟩,mem_inter.mpr ⟨hza,(d.sym s z).mp hs⟩⟩
theorem pool (i : V) (hi : i ∉ N i) (T : Finset V) (sub : T ⊆ Y i)
    (sep : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (N y) (N z)) :
    1000*(T.card : ℚ) ≤ K := by
  let D₀ := univ.filter fun x => 1000000*q ≤ K*p x
  let D := H ∪ D₀
  let F := H.biUnion fun a => (D.erase a).biUnion fun b => N a ∩ N b
  let C := (D ∪ R) ∪ F
  have m := weight_bound p q d.nn d.mass D₀ (1000000*q) K d.kp.le
    (fun _ hx => (mem_filter.mp hx).2)
  have count : 1000000*(D₀.card : ℚ) ≤ 3*K := by
    apply le_of_mul_le_mul_right _ d.qp
    linarith only [m]
  have d1 : D.card ≤ 2 + D₀.card :=
    (card_union_le _ _).trans (Nat.add_le_add d.hubs le_rfl)
  have d2 : F.card ≤ 2*D.card :=
    (meet_bound N d.cap H D).trans (Nat.mul_le_mul d.hubs le_rfl)
  have h : T.card ≤ C.card := serve T C N (fun y h => d.capture i hi y (sub h)) sep
  have useC : T.card ≤ 406 + 3*D₀.card := by
    have d3 := card_union_le (D ∪ R) F
    have d4 := card_union_le D R
    unfold C at h
    have := d.rich
    omega
  have c : (T.card : ℚ) ≤ 406+3*D₀.card := by exact_mod_cast useC
  linarith only [count,c,d.huge]
theorem impossible (i : V) (hi : i ∉ N i) (top : p i = K) : False := by
  let W := univ.filter fun x => 10000*q ≤ K*p x
  let L := univ.filter fun x => K ≤ 10000000*p x
  let T := Y i \ (W ∪ L)
  have light (y : V) (hy : y ∈ T) :
      y ∈ Y i ∧ K*p y < 10000*q ∧ 10000000*p y < K := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact ⟨a, lt_of_not_ge fun h => b (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),
      lt_of_not_ge fun h => b (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have sep (y : V) (hy : y ∈ T) (z : V) (hz : z ∈ T) (ne : y ≠ z) :
      Disjoint (N y) (N z) := by
    obtain ⟨a,_,b⟩ := light y hy
    obtain ⟨c,f,_⟩ := light z hz
    apply d.separate i y a z c ne
    linarith only [f,mul_le_mul_of_nonneg_right b.le (d.nn z),d.qp]
  have pool := d.pool i hi T (fun y hy => (light y hy).1) sep
  have cost := weight_bound p q d.nn d.mass W (10000*q) K d.kp.le
    (fun _ hx => (mem_filter.mp hx).2)
  have c1 : 10000*(W.card : ℚ) ≤ 3*K := by
    apply le_of_mul_le_mul_right _ d.qp
    linarith only [cost]
  have c2 : (L.card : ℚ) ≤ 1000000000004 := by exact_mod_cast d.few
  have c3 : (Y i).card ≤ T.card+W.card+L.card := by
    have u := card_sdiff_add_card_inter (Y i) (W ∪ L)
    have w := (card_le_card (inter_subset_right (s₁ := Y i) (s₂ := W ∪ L))).trans
      (card_union_le W L)
    unfold T
    omega
  have c4 : ((Y i).card : ℚ) ≤ T.card+(W.card:ℚ)+L.card := by exact_mod_cast c3
  have many := d.many i (by linarith only [top,d.huge])
  linarith only [c1,c2,c4,pool,many,top,d.huge]
end Narrow.System
open Finset Matrix Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℚ} {r : V → ℚ} {q E L K : ℚ} {N M : V → Finset V}
def wt (r : V → ℚ) (x : V) := max (r x) 0
def hubs (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) : Finset V :=
  univ.filter fun x => 7*q ≤ 10*loadAt A r x
def richSet (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) : Finset V :=
  univ.filter fun x => q ≤ 100*loadAt A r x
def wide (A : Matrix V V ℚ) (r : V → ℚ) (q : ℚ) (i : V) : Finset V :=
  univ.filter fun y => y ≠ i ∧ 100*loadAt A r y < q ∧ 19*q ≤ 20*gaps A r q i y
structure Setting (A : Matrix V V ℚ) (r : V → ℚ) (q E L K : ℚ) (N M : V → Finset V)
    : Prop extends Frame A r q E L N M where
  hK : (10:ℚ)^40 ≤ K
  ratio : (10:ℚ)^40*K ≤ q
  maxK : ∀ i, wt r i ≤ K
  irr : ∀ i, i ∉ N i
  routes : Frame.Routes A r q
namespace Setting
variable (d : Setting A r q E L K N M)
include d
theorem kp : 0 < K := by linarith only [d.hK]
theorem qp : 0 < q := by linarith only [d.hK,d.ratio]
theorem rmax (x : V) : r x ≤ K := (le_max_left _ _).trans (d.maxK x)
theorem mass : (∑ x, wt r x) ≤ 3*q := by
  unfold wt
  linarith only [d.budget,d.hK,d.ratio]
theorem symN (x y : V) : x ∈ N y ↔ y ∈ N x := by rw [d.neigh,d.neigh,d.sym x y]
theorem load (x : V) : loadAt A r x = ∑ y ∈ N x, wt r y := by
  have a (y : V) : A x y = if y ∈ N x then 1 else 0 := by
    simp only [d.sym x y,d.neigh]
    rcases d.bit y x with h|h <;> simp [h]
  simp only [loadAt,wt,a,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  rw [show univ.filter (fun y => y ∈ N x) = N x by ext; simp]
theorem loadBound (x : V) : loadAt A r x ≤ 3*q := by
  rw [d.load]
  exact (sum_le_univ_sum_of_nonneg (fun y => le_max_right (r y) 0)).trans d.mass
theorem loadCount (T : Finset V) (b : ℚ) (h : ∀ x ∈ T, b ≤ loadAt A r x) :
    T.card*b ≤ 2*q+381+T.card^2*K := by
  have c := incidence T N (wt r) b K 1 d.maxK (by norm_num) d.kp.le
    (fun x hx => (h x hx).trans_eq (d.load x))
    (fun i _ j _ ne => by exact_mod_cast d.codeg i j ne)
  rw [mul_one] at c
  have m : (∑ x ∈ T.biUnion N, wt r x) ≤ 2*q+381 :=
    (sum_le_univ_sum_of_nonneg (fun x => le_max_right (r x) 0)).trans d.budget
  exact c.trans (add_le_add m le_rfl)
theorem hubBound : (hubs A r q).card ≤ 2 := by
  by_contra! big
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show 3 ≤ (hubs A r q).card by omega)
  have b := d.loadCount T (7*q/10) fun x hx => by
    linarith only [(mem_filter.mp (sub hx)).2]
  rw [tc] at b
  norm_num at b
  linarith only [b,d.hK,d.ratio]
theorem richBound : (richSet A r q).card ≤ 400 := by
  by_contra! big
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show 400 ≤ (richSet A r q).card by omega)
  have b := d.loadCount T (q/100) fun x hx => by
    linarith only [(mem_filter.mp (sub hx)).2]
  rw [tc] at b
  norm_num at b
  linarith only [b,d.hK,d.ratio]
theorem gapBounds (i y : V) : 0 ≤ gaps A r q i y ∧ gaps A r q i y ≤ 2*q := by
  rw [d.toFrame.count]
  exact ⟨by positivity, (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
    (by linarith only [d.toFrame.degree_upper i,d.qp])⟩
theorem gapSmall (i y : V) (h : r y ≤ 0) : gaps A r q i y ≤ 1+loadAt A r y := by
  have b : gaps A r q i y ≤ ∑ x, B A r q y x := by
    apply sum_le_sum
    intro x _
    rcases d.bit x i with e|e <;> simp [e,d.toFrame.nn]
  rw [d.toFrame.column_sum] at b
  linarith only [b,mul_nonpos_of_nonneg_of_nonpos d.qp.le h,d.toFrame.signed y]
theorem noEdge {i y : V} (hg : 0 < gaps A r q i y) : A y i = 0 := by
  rcases d.bit y i with z|e
  · exact z
  have empty : N i ∩ M y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have hit := (d.miss y x).mp b
    by_cases ne : y = x
    · subst x
      have diag : (A*A) y y = ((N y).card : ℚ) := by
        have aux (z : V) : A y z * A z y = if z ∈ N y then 1 else 0 := by
          simp only [d.sym y z,d.neigh]; rcases d.bit z y with t|t <;> simp [t]
        simp only [Matrix.mul_apply,aux,← Finset.sum_filter]
        rw [show univ.filter (fun z => z ∈ N y) = N y by ext; simp]
        simp
      simp [B,Defect.J,diag,d.deg] at hit
      linarith
    have zero := (shared A r q d.sym d.toFrame.nnA d.toFrame.nn i y x
      ((d.sym i y).trans e) ((d.sym i x).trans ((d.neigh i x).mp a)) ne).1
    exact zero_ne_one (zero.symm.trans hit)
  rw [d.toFrame.count,empty,card_empty,Nat.cast_zero] at hg
  exact False.elim (lt_irrefl _ hg)
theorem reverse {i y : V} (h : y ∈ wide A r q i) : 9*q ≤ 10*gaps A r q y i := by
  have hg := (mem_filter.mp h).2.2.2
  have e : A y i = 0 := d.noEdge (by linarith only [hg,d.qp] : 0 < gaps A r q i y)
  have swap : (A * B A r q) y i = gaps A r q y i := by
    simp only [gaps,Matrix.mul_apply,fun k => d.sym y k,fun k => d.bs k i,
      fun k => mul_comm (A k y) (B A r q i k)]
  have eq := commutator A r q d.sym d.row y i
  rw [swap,e] at eq
  change 19*q ≤ 20*((B A r q * A) y i) at hg
  linarith only [eq,hg,d.low i,d.rmax y,d.ratio,d.hK]
end Setting
end Narrow
open Finset Matrix Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℚ} {r : V → ℚ} {q E L K : ℚ} {N M : V → Finset V}
namespace Setting
variable (d : Setting A r q E L K N M)
include d
theorem costBounds (i a : V) :
    wt r a ≤ cost A r i a ∧ cost A r i a ≤ wt r a + loadAt A r a := by
  let T := univ.filter fun k => k ∉ ({i} : Finset V) ∧ A a k = 1
  have sub : T ⊆ N a := by
    intro k hk
    exact (d.neigh a k).mpr ((d.sym k a).trans (mem_filter.mp hk).2.2)
  have s : (∑ x ∈ T, wt r x) ≤ ∑ x ∈ N a, wt r x :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => le_max_right (r x) 0)
  rw [d.load]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun x _ => le_max_right _ _),add_le_add le_rfl s⟩
theorem bill {i y a : V} (hg : 0 < gaps A r q i y) (hpos : 0 ≤ r y)
    (edge : A a i = 1) (hit : B A r q y a = 0) :
    gaps A r q i y ≤ cost A r i a + wt r y + 3 + loadAt A r y + wt r y*wt r a := by
  have zero := d.noEdge hg
  have ne : y ≠ a := by rintro rfl; exact zero_ne_one (zero.symm.trans edge)
  have pay := charge A r q d.sym d.row d.size d.bit d.toFrame.nn d.low {i} i y a
    (mem_singleton_self _) edge (by simpa using zero) hpos ne hit
  rw [card_singleton,Nat.cast_one,one_mul] at pay
  have mult := mul_le_mul_of_nonneg_left (le_max_left (r a) 0) hpos
  unfold gaps cost wt
  rw [max_eq_left hpos]
  linarith only [pay,mult,d.toFrame.signed y,le_max_right (r a) 0]
theorem affordable {i y : V} (hg : 20*gaps A r q i y < 19*q) :
    ∃ a ∈ N i, B A r q y a = 0 ∧ cost A r i a ≤ 150 := by
  by_contra! fail
  have f : 150*((N i \ M y).card : ℚ) ≤ ∑ x ∈ N i, cost A r i x := by
    calc
      _ = ∑ _x ∈ N i \ M y, (150:ℚ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ x ∈ N i \ M y, cost A r i x := by
        apply sum_le_sum
        intro a ha
        obtain ⟨mem,off⟩ := mem_sdiff.mp ha
        have ht := (d.bb y a).resolve_right (fun e => off ((d.miss y a).mpr e))
        exact (fail a mem ht).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun x _ _ => (le_max_right (r x) 0).trans (d.costBounds i x).1)
  have eq : ((N i \ M y).card:ℚ) + gaps A r q i y = (N i).card := by
    rw [d.toFrame.count]
    exact_mod_cast card_sdiff_add_card_inter (N i) (M y)
  linarith only [eq,d.toFrame.score i,f,hg,d.deg i,d.rmax i,d.ratio,d.hK]
theorem moderate {i y : V} (ne : y ≠ i) (off : y ∉ wide A r q i) :
    gaps A r q i y ≤ 200+200*loadAt A r y+200*wt r y := by
  have nn := d.toFrame.load_nonneg y
  have p : 0 ≤ wt r y := le_max_right _ _
  by_cases exp : q ≤ 100*loadAt A r y
  · linarith only [exp,p,(d.gapBounds i y).2]
  have hg : 20*gaps A r q i y < 19*q := lt_of_not_ge fun h =>
    off (mem_filter.mpr ⟨mem_univ _,ne,lt_of_not_ge exp,h⟩)
  by_cases h : r y ≤ 0
  · linarith only [d.gapSmall i y h,nn,p]
  by_cases pos : 0 < gaps A r q i y
  · obtain ⟨a,ha,hit,price⟩ := d.affordable hg
    have base := d.bill pos (le_of_not_ge h) ((d.neigh i a).mp ha) hit
    have u := mul_le_mul_of_nonneg_left ((d.costBounds i a).1.trans price) p
    linarith only [base,u,price,nn,p]
  linarith only [pos,nn,p]
end Setting
end Narrow
open Finset Matrix Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℚ} {r : V → ℚ} {q E L K : ℚ} {N M : V → Finset V}
namespace Setting
variable (d : Setting A r q E L K N M)
include d
theorem squareSum (i : V) :
    (∑ y, (gaps A r q i y)^2) ≤
      (3000000+4*((wide A r q i).card : ℚ))*q^2 := by
  let g := gaps A r q i
  let P := loadAt A r
  let T := insert i (wide A r q i)
  have point (y : V) :
      (g y)^2 ≤ 200*g y + 200*(g y*P y) + (400*q)*wt r y +
      (if y ∈ T then 4*q^2 else 0) := by
    have a : 0 ≤ g y := (d.gapBounds i y).1
    have b : g y ≤ 2*q := (d.gapBounds i y).2
    have c : 0 ≤ P y := d.toFrame.load_nonneg y
    have e : 0 ≤ wt r y := le_max_right _ _
    by_cases hy : y ∈ T
    · rw [if_pos hy]
      linarith only [a,mul_self_le_mul_self a b,mul_nonneg a c,mul_nonneg d.qp.le e]
    rw [if_neg hy]
    have h : g y ≤ 200+200*P y+200*wt r y :=
      d.moderate (fun e => hy (mem_insert.mpr (.inl e)))
        (fun k => hy (mem_insert_of_mem k))
    linarith only [mul_le_mul_of_nonneg_left h a,mul_le_mul_of_nonneg_right b e]
  have total := sum_le_sum (s := univ) (fun y _ => point y)
  have sumT : (∑ y, if y ∈ T then 4*q^2 else 0) = (T.card : ℚ)*(4*q^2) := by
    rw [← Finset.sum_filter, show univ.filter (fun y => y ∈ T) = T by ext; simp]
    rw [sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sumT,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum] at total
  have mix : (∑ y, g y*P y) ≤ 4650*q*(3*q) :=
    (weighted A r q d.sym d.bs i (d.linear i)).trans
      (mul_le_mul_of_nonneg_left d.mass (by have := d.qp; positivity))
  have tc : (T.card : ℚ) ≤ (wide A r q i).card + (1:ℚ) := by
    exact_mod_cast card_insert_le i (wide A r q i)
  have first : (∑ y, g y) ≤ 8*q^2 := d.toFrame.first i
  change (∑ y, (g y)^2) ≤ _
  linarith only [total,first,mix,mul_le_mul_of_nonneg_left d.mass d.qp.le,
    mul_le_mul_of_nonneg_right tc (sq_nonneg q),sq_nonneg q]
theorem numerous (i : V) (h : (10:ℚ)^8 ≤ wt r i) :
    wt r i ≤ 100*((wide A r q i).card : ℚ) := by
  have pos : 0 ≤ r i := by
    by_contra! lt
    rw [wt,max_eq_right lt.le] at h
    norm_num at h
  rw [wt,max_eq_left pos] at h ⊢
  have degree : q/2 ≤ ((N i).card:ℚ) := by
    linarith only [d.deg i,d.rmax i,d.ratio,d.hK]
  have lo := mul_self_le_mul_self (half_pos d.qp).le degree
  have m := d.toFrame.moment i
  have s := d.squareSum i
  apply le_of_mul_le_mul_right _ (pow_pos d.qp 2)
  linarith only [m,s,mul_le_mul_of_nonneg_left lo pos,mul_le_mul_of_nonneg_right h
    (sq_nonneg q), mul_nonneg (Nat.cast_nonneg (α := ℚ) (wide A r q i).card) (sq_nonneg q)]
end Setting
end Narrow
open Finset Matrix Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℚ} {r : V → ℚ} {q E L K : ℚ} {N M : V → Finset V}
omit [Fintype V] in
theorem triple (X Y Z : Finset V) :
    ((X ∩ Y).card : ℚ) + ((X ∩ Z).card : ℚ) ≤
      X.card + ((X ∩ (Y ∩ Z)).card : ℚ) := by
  have sub : (X ∩ Y) ∪ (X ∩ Z) ⊆ X :=
    union_subset inter_subset_left inter_subset_left
  have eq : X ∩ Y ∩ (X ∩ Z) = X ∩ (Y ∩ Z) := by ext; simp; tauto
  have u := card_union_add_card_inter (X ∩ Y) (X ∩ Z)
  rw [eq] at u
  exact_mod_cast (u.symm.trans_le (Nat.add_le_add (card_le_card sub) le_rfl))
namespace Setting
variable (d : Setting A r q E L K N M)
include d
-- Source: https://wiki.lefttosolve.com/api/lemmas/cf62a0aba80fef5fccfa (via LTS Wiki)
theorem missingOverlap (i j : V) (ne : i ≠ j) :
    ((M i ∩ M j).card : ℚ) ≤ q*B A r q i j + 11 +
      loadAt A r i + loadAt A r j + wt r i * wt r j := by
  have eq (x : V) : B A r q i x * B A r q x j = if x ∈ M i ∩ M j then (1 : ℚ) else 0 := by
    rw [d.bs x j]
    simp only [mem_inter,d.miss]
    rcases d.bb i x with h|h <;> rcases d.bb j x with e|e <;> simp [h,e]
  have card : (B A r q * B A r q) i j = ((M i ∩ M j).card : ℚ) := by
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ M i ∩ M j) = M i ∩ M j by ext; simp]
    simp
  have aba : 0 ≤ (A * B A r q * A) i j := sum_nonneg (fun x _ =>
    mul_nonneg (sum_nonneg (fun k _ => mul_nonneg (d.toFrame.nnA i k) (d.toFrame.nn k x)))
      (d.toFrame.nnA x j))
  have aa : (A * A) i j ≤ 1 := by
    have b := d.toFrame.nn i j
    simp [B,Defect.J,ne] at b
    linarith
  have diag : -2 * (A * A) i j ≤ (A * diagonal r * A) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [Matrix.mul_diagonal]
    linarith only [mul_le_mul_of_nonneg_right (d.low k)
      (mul_nonneg (d.toFrame.nnA i k) (d.toFrame.nnA k j))]
  have mult : r i*r j ≤ wt r i*wt r j + 4 := by
    have non : 0 ≤ wt r i*wt r j := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    by_cases a : 0 ≤ r i
    · have t : r i * r j ≤ wt r i*wt r j :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) a).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _))
      linarith only [t]
    by_cases b : 0 ≤ r j
    · linarith only [non,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) b]
    have h := mul_le_mul (neg_le_neg (d.low i)) (neg_le_neg (d.low j))
      (neg_nonneg.mpr (le_of_not_ge b)) (by norm_num)
    linarith only [h,non]
  have cut : -4 ≤ (r i + r j)*B A r q i j := by
    rcases d.bb i j with e|e <;> rw [e] <;> linarith only [d.low i,d.low j]
  linarith only [product A r q d.sym d.row 1 d.size i j ne,card,aba,aa,diag,
    d.toFrame.signed i,d.toFrame.signed j,mult,cut]
theorem apart {i y z : V} (hy : y ∈ wide A r q i) (hz : z ∈ wide A r q i)
    (ne : y ≠ z) (prod : 100*wt r y*wt r z ≤ q) : Disjoint (N y) (N z) := by
  apply disjoint_left.mpr
  intro a hay haz
  have base := d.missingOverlap y z ne
  have zero := (shared A r q d.sym d.toFrame.nnA d.toFrame.nn a y z
    ((d.neigh y a).mp hay)
    ((d.neigh z a).mp haz) ne).1
  rw [zero,mul_zero] at base
  obtain ⟨_,x,u⟩ := (mem_filter.mp hy).2
  obtain ⟨_,w,v⟩ := (mem_filter.mp hz).2
  rw [d.toFrame.count] at u v
  have sub : ((N i ∩ (M y ∩ M z)).card : ℚ) ≤ (M y ∩ M z).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  linarith only [triple (N i) (M y) (M z),x,u,w,v,d.toFrame.degree_upper i,
    sub,prod,base,d.hK,d.ratio]
theorem commonBound {i j : V} (ne : i ≠ j) (T : Finset V)
    (sub : T ⊆ wide A r q i ∩ wide A r q j) (tc : (T.card:ℚ) ≤ 2*K) :
    (T.card:ℚ) ≤ K/(10:ℚ)^27 := by
  let F (x : V) := N x ∩ (M i ∩ M j)
  have row (x : V) (hx : x ∈ T) : q/2 ≤ ((F x).card:ℚ) := by
    obtain ⟨a,b⟩ := mem_inter.mp (sub hx)
    have x1 := d.reverse a
    have x2 := d.reverse b
    rw [d.toFrame.count] at x1 x2
    unfold F
    linarith only [triple (N x) (M i) (M j),x1,x2,d.toFrame.degree_upper x,d.qp]
  have overCap (x : V) (_ : x ∈ T) (y : V) (_ : y ∈ T) (xy : x ≠ y) :
      ((F x ∩ F y).card:ℚ) ≤ 1 := by
    have ss : F x ∩ F y ⊆ N x ∩ N y :=
      inter_subset_inter inter_subset_left inter_subset_left
    exact_mod_cast (card_le_card ss).trans (d.codeg x y xy)
  have cnt := volume T F (M i ∩ M j) (q/2) 1 (by norm_num)
    (fun _ _ => inter_subset_right) row overCap
  have cap : ((M i ∩ M j).card:ℚ) ≤ 8*q + K^2 := by
    have b : B A r q i j ≤ 1 := by rcases d.bb i j with e|e <;> simp [e]
    have mult := mul_le_mul (d.maxK i) (d.maxK j) (le_max_right (r j) 0) d.kp.le
    linarith only [d.missingOverlap i j ne,d.loadBound i,d.loadBound j,mult,
      mul_le_mul_of_nonneg_left b d.qp.le,d.hK,d.ratio]
  have sq := mul_self_le_mul_self (Nat.cast_nonneg _) tc
  apply le_of_mul_le_mul_right _ d.qp
  linarith only [cnt,cap,sq,mul_le_mul_of_nonneg_right d.hK d.qp.le,
    mul_le_mul_of_nonneg_right d.ratio d.kp.le,sq_nonneg K,d.qp]
end Setting
end Narrow
open Finset Matrix Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℚ} {r : V → ℚ} {q E L K : ℚ} {N M : V → Finset V}
namespace Setting
variable (d : Setting A r q E L K N M)
include d
theorem routeCost {i y a : V} (gap : 9*q ≤ 10*gaps A r q i y)
    (hl : loadAt A r y + loadAt A r a < 71*q/100)
    (e : A a i = 1) (hit : B A r q y a = 0) :
    q ≤ 10*wt r y*wt r a := by
  have pos : 0 ≤ r y := by
    by_contra! neg
    have h := d.gapSmall i y neg.le
    linarith only [gap,h,hl,d.toFrame.load_nonneg a,d.ratio,d.hK]
  have pay := d.bill (by linarith only [gap,d.qp] : 0 < gaps A r q i y) pos e hit
  linarith only [pay,gap,(d.costBounds i a).2,hl,d.maxK a,d.maxK y,d.ratio,d.hK]
theorem through {y a : V} (ne : y ≠ a) (hit : B A r q y a = 0) :
    ∃ z ∈ N y, z ∈ N a := by
  have one : (A * A) y a = 1 := by simp [B,Defect.J,ne] at hit; linarith
  by_contra! fail
  have zero : (A * A) y a = 0 := by
    apply sum_eq_zero
    intro z _
    change A y z * A z a = 0
    rcases d.bit y z with h|h
    · rw [h,zero_mul]
    rcases d.bit z a with e|e
    · rw [e,mul_zero]
    exact False.elim (fail z ((d.neigh y z).mpr ((d.sym z y).trans h)) ((d.neigh a z).mpr e))
  exact zero_ne_one (zero.symm.trans one)
theorem twoPaths (i y : V) (h : y ∈ wide A r q i) :
    ∃ a ∈ N i, ∃ b ∈ N i, a ≠ b ∧
      (a ∈ hubs A r q ∨ q ≤ 10*wt r y*wt r a) ∧
      (b ∈ hubs A r q ∨ q ≤ 10*wt r y*wt r b) ∧
      (i ∉ hubs A r q → ∃ z ∈ N y, z ∈ N a ∧
        (z ∈ richSet A r q ∨ q ≤ 10*wt r i*wt r z)) := by
  obtain ⟨yi,load,hi⟩ := (mem_filter.mp h).2
  have gap : 9*q ≤ 10*gaps A r q i y := by linarith only [hi,d.qp]
  have off : A y i = 0 := d.noEdge (by linarith only [gap,d.qp] : 0 < gaps A r q i y)
  obtain ⟨a,b,_,_,ab,ea,eb,ya,_,ha,hb⟩ := d.routes i y yi.symm off
  have forward (u : V) (e : A u i = 1) (pay : B A r q y u = 0) :
      u ∈ hubs A r q ∨ q ≤ 10*wt r y*wt r u := by
    by_cases big : 7*q ≤ 10*loadAt A r u
    · exact .inl (mem_filter.mpr ⟨mem_univ _,big⟩)
    exact .inr (d.routeCost gap (by linarith only [load,big]) e pay)
  refine ⟨a,(d.neigh i a).mpr ea,b,(d.neigh i b).mpr eb,ab,forward a ea ha,
    forward b eb hb,?_⟩
  intro small
  have si : 10*loadAt A r i < 7*q :=
    lt_of_not_ge fun t => small (mem_filter.mpr ⟨mem_univ _,t⟩)
  obtain ⟨z,zy,za⟩ := d.through ya ha
  refine ⟨z,zy,za,?_⟩
  by_cases zbig : q ≤ 100*loadAt A r z
  · exact .inl (mem_filter.mpr ⟨mem_univ _,zbig⟩)
  have iz : i ≠ z := by
    rintro rfl
    have bad := (d.sym y i).trans ((d.neigh y i).mp zy)
    exact zero_ne_one (off.symm.trans bad)
  have e := (d.sym a z).trans ((d.neigh a z).mp za)
  have back := (shared A r q d.sym d.toFrame.nnA d.toFrame.nn a i z ea e iz).1
  exact .inr (d.routeCost (d.reverse h) (by linarith only [si,zbig]) ((d.neigh y z).mp zy) back)
theorem ruleout (i : V) (htop : wt r i = K) : False := by
  have thin (x : V) : ∃ T ⊆ wide A r q x,
      T.card = min (wide A r q x).card ⌈K⌉₊ := exists_subset_card_eq (min_le_left _ _)
  choose Y sub tc using thin
  have sys : System N Y (wt r) (hubs A r q) (richSet A r q) q K := by
    refine ⟨d.hK,d.ratio,fun _ => le_max_right _ _,d.maxK,d.mass,d.symN,d.codeg,
      d.hubBound,d.richBound,?_,?_,?_,?_⟩
    · intro x hx
      rw [tc]
      rcases min_choice (wide A r q x).card ⌈K⌉₊ with h|h
      · rw [h]
        exact d.numerous x hx
      · rw [h]
        linarith only [d.maxK x,Nat.le_ceil K,d.kp]
    · intro x y ne
      apply d.commonBound ne _ (inter_subset_inter (sub x) (sub y))
      have c : ((Y x ∩ Y y).card : ℚ) ≤ (⌈K⌉₊ : ℚ) := by
        exact_mod_cast (card_le_card inter_subset_left).trans
          ((tc x).trans_le (min_le_right _ _))
      linarith only [c,Nat.ceil_lt_add_one d.kp.le,d.hK]
    · exact fun x y hy z hz ne => d.apart (sub x hy) (sub x hz) ne
    · exact fun x y hy => d.twoPaths x y (sub x hy)
  exact sys.impossible i (d.irr i) htop
end Setting
end Narrow
open Matrix Finset Defect
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V]
-- Source: https://wiki.lefttosolve.com/api/lemmas/cf62a0aba80fef5fccfa (via LTS Wiki)
theorem bounded (N : V → Finset V) (q : ℕ)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (irr : ∀ x, x ∉ N x)
    (size : Fintype.card V = q^2+q+2)
    (maxD : ∀ i, (N i).card ≤ q+3)
    (codeg : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1)
    (budget : (∑ i, (q+1-(N i).card)) ≤ 2*q+381)
    (linear : ∀ i j, i ≠ j →
      (∑ y ∈ N j, ((N i).filter (fun x => Disjoint (N x) (N y))).card) ≤ 4650*q)
    (paths : ∀ v y, v ≠ y → y ∉ N v → ∃ a ∈ N v, ∃ b ∈ N v, a ≠ b ∧
      (N a ∩ N y).Nonempty ∧ (N b ∩ N y).Nonempty)
    (small : ∀ i, 10^40*(q+1-(N i).card) ≤ q) (v : V) :
    q+1-(N v).card < 10^40 := by
  by_contra! bad
  obtain ⟨u,_,best⟩ := exists_max_image univ (fun i => q+1-(N i).card)
    (show (univ : Finset V).Nonempty from ⟨v,mem_univ v⟩)
  let K : ℚ := (q+1-(N u).card : ℕ)
  have huge : (10:ℚ)^40 ≤ K := by
    unfold K
    exact_mod_cast bad.trans (best v (mem_univ v))
  have ratio : (10:ℚ)^40*K ≤ q := by
    unfold K
    exact_mod_cast small u
  have minD (i : V) : q ≤ 9*(N i).card := by
    have h := small i
    norm_num at h
    omega
  let A : Matrix V V ℚ := Matrix.of fun i j => if j ∈ N i then 1 else 0
  let r (i : V) := (q : ℚ)+1-(N i).card
  let M (i : V) := univ.filter fun j => i ≠ j ∧ Disjoint (N i) (N j)
  have ae (i j : V) : A i j = if j ∈ N i then 1 else 0 := rfl
  have asy (i j : V) : A i j = A j i := by simp only [ae,sym i j]
  have an (i j : V) : A i j = 1 ↔ j ∈ N i := by simp [ae]
  have aa (i j : V) : (A * A) i j = ((N i ∩ N j).card : ℚ) := by
    have eq (k : V) : A i k * A k j = if k ∈ N i ∩ N j then (1 : ℚ) else 0 := by
      rw [asy k j]
      by_cases h : k ∈ N i <;> by_cases t : k ∈ N j <;> simp [ae,h,t]
    simp only [Matrix.mul_apply,eq,← Finset.sum_filter]
    rw [show univ.filter (fun x => x ∈ N i ∩ N j) = N i ∩ N j by ext; simp]
    simp
  have be (i j : V) : B A r q i j = if j ∈ M i then 1 else 0 := by
    by_cases ne : i = j
    · subst j
      simp [B,Defect.J,aa,r,M]
      ring
    have val : B A r q i j = 1 - ((N i ∩ N j).card : ℚ) := by simp [B,Defect.J,aa,ne]
    rw [val]
    by_cases dj : Disjoint (N i) (N j)
    · simp [M,ne,dj,disjoint_iff_inter_eq_empty.mp dj]
    have nz : (N i ∩ N j).card ≠ 0 := fun h => dj (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
    have one : (N i ∩ N j).card = 1 := by have := codeg i j ne; omega
    simp [one,M,dj]
  have mass (i : V) : max (r i) 0 = ((q+1-(N i).card : ℕ) : ℚ) := by
    unfold r
    by_cases h : (N i).card ≤ q+1
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,max_eq_left]
      exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))
  have rect (i j : V) : (A * B A r q * A) i j ≤ 4650*(q : ℚ) := by
    have col (y : V) : (A * B A r q) i y =
        (((N i).filter (fun x => y ∈ M x)).card : ℚ) := by
      simp only [Matrix.mul_apply,ae,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
      rw [show univ.filter (fun x => x ∈ N i) = N i by ext; simp]
      simp only [be,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have ac (y : V) : A y j = if y ∈ N j then 1 else 0 := asy y j
    rw [Matrix.mul_apply]
    simp only [ac,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    rw [show univ.filter (fun y => y ∈ N j) = N j by ext; simp]
    simp only [col,← Nat.cast_sum]
    have cmp : (∑ y ∈ N j, ((N i).filter (fun x => y ∈ M x)).card) ≤ 4650*q := by
      by_cases ne : i = j
      · subst j
        apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        apply sum_eq_zero
        intro y hy
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x hx h
        exact Finset.disjoint_left.mp (mem_filter.mp h).2.2 ((sym i x).mp hx) ((sym i y).mp hy)
      apply le_trans _ (linear i j ne)
      apply sum_le_sum
      intro y _
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp (mem_filter.mp hx).2).2.2⟩
    exact_mod_cast cmp
  have frame : Frame A r q ((q:ℚ)/10^9) (10^9) N M := by
    refine ⟨?_,?_,?_,?_,?_,asy,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,codeg,?_,rect⟩
    · linarith only [huge,ratio]
    · linarith only [huge,ratio]
    · norm_num
    · linarith only [huge,ratio]
    · linarith only
    · intro i j
      rw [ae]
      split <;> simp
    · intro i
      simp [ae,r]
    · rw [size]
      push_cast
      ring
    · intro i
      unfold r
      have h : ((N i).card : ℚ) ≤ q+3 := by exact_mod_cast maxD i
      linarith
    · intro i
      unfold r
      rcases le_or_gt (q+1) (N i).card with h|h
      · exact Or.inl (sub_nonpos.mpr (by exact_mod_cast h))
      · have h' : ((N i).card : ℚ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ h
        exact Or.inr (by linarith)
    · intro i j
      simp only [be,M,mem_filter,mem_univ,true_and,show (i ≠ j) ↔ (j ≠ i) from ⟨Ne.symm,Ne.symm⟩,
        disjoint_comm (a := N i) (b := N j)]
    · intro i j
      rw [be]
      split <;> simp
    · intro i x
      rw [an,sym]
    · intro i x
      simp [be]
    · intro i
      unfold r
      ring
    · intro i
      exact_mod_cast minD i
    · simp only [mass,← Nat.cast_sum]
      exact_mod_cast budget
  have route : Frame.Routes A r q := by
    intro v y ne zero
    have no : y ∉ N v := fun h => zero_ne_one (zero.symm.trans ((an y v).mpr ((sym v y).mp h)))
    obtain ⟨a,ha,b,hb,ab,pa,pb⟩ := paths v y ne no
    have hit (x : V) (p : (N x ∩ N y).Nonempty) : B A r q y x = 0 := by
      rw [be,if_neg]
      intro hx
      exact p.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hx).2.2.symm)
    exact ⟨a,b,fun h => irr v (h.symm ▸ ha),fun h => irr v (h.symm ▸ hb),ab,
      (an a v).mpr ((sym v a).mp ha),(an b v).mpr ((sym v b).mp hb),
      fun h => no (h.symm ▸ ha),fun h => no (h.symm ▸ hb),hit a pa,hit b pb⟩
  have top (i : V) : wt r i ≤ K := by
    rw [wt,mass]
    exact Nat.cast_le.mpr (best i (mem_univ i))
  have eq : wt r u = K := mass u
  have ready : Setting A r q ((q:ℚ)/10^9) (10^9) K N M :=
    ⟨frame,huge,ratio,top,irr,route⟩
  exact ready.ruleout u eq
end Narrow
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/8438afbdb89600c0027e (via LTS Wiki)
open Finset
namespace MissingPairs
variable {V : Type*} [Fintype V] [DecidableEq V]
def sz (S : Finset V) : ℤ := S.card
def bit (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0
def cost (F : V → Finset V) (f : V → ℤ) (x : V) := ∑ i ∈ F x, f i
omit [Fintype V] [DecidableEq V] in
theorem pos (S : Finset V) : 0 ≤ sz S := Int.natCast_nonneg _
omit [Fintype V] [DecidableEq V] in
theorem units (S : Finset V) (a : ℤ) : ∑ _x ∈ S, a = sz S * a := by
  simp only [sum_const,nsmul_eq_mul,sz]
omit [Fintype V] in
theorem restrict (S T : Finset V) (f : V → ℤ) :
    ∑ x ∈ S, bit T x * f x = ∑ x ∈ S ∩ T, f x := by
  have he : S.filter (fun i => i ∈ T) = S ∩ T := by ext; simp
  simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,he]
omit [Fintype V] in
theorem inner (S T : Finset V) : ∑ x ∈ S, bit T x = sz (S ∩ T) := by
  simpa only [units,mul_one] using restrict S T (fun _ => 1)
omit [Fintype V] in
theorem flip {F : V → Finset V} (hs : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (i j : V) : bit (F j) i = bit (F i) j := by simp only [bit,hs i j]
theorem cross {F : V → Finset V} (hs : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (S : Finset V) (f : V → ℤ) :
    (∑ x ∈ S, ∑ i ∈ F x, f i) = ∑ i, sz (F i ∩ S) * f i := by
  have eq (x : V) (_ : x ∈ S) :
      ∑ i ∈ F x, f i = ∑ i, bit (F i) x * f i := by
    simp_rw [flip hs x]
    rw [restrict,univ_inter]
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,inner,inter_comm]
theorem pair_product {F : V → Finset V} (hs : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (S T : Finset V) : (∑ i, sz (F i ∩ S)*sz (F i ∩ T)) =
      ∑ x ∈ S, ∑ y ∈ T, sz (F x ∩ F y) := by
  rw [← cross hs S (fun i => sz (F i ∩ T))]
  refine sum_congr rfl fun x _ => ?_
  have eq (i : V) (_ : i ∈ F x) : sz (F i ∩ T) = ∑ y ∈ T, bit (F y) i := by
    simp_rw [← flip hs _ i]
    rw [inner,inter_comm]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_congr rfl fun y _ => inner (F x) (F y)
theorem second {F : V → Finset V} (hs : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (S : Finset V) : (∑ i, (sz (F i ∩ S))^2) = ∑ x ∈ S, ∑ y ∈ S, sz (F x ∩ F y) := by
  simp_rw [pow_two]
  exact pair_product hs S S
variable {F B : V → Finset V} {q : ℤ} {f : V → ℤ}
structure Rows (q : ℤ) (F B : V → Finset V) (f : V → ℤ) : Prop where
  order : (Fintype.card V : ℤ) = q^2+q+2
  sym : ∀ i j, i ∈ F j ↔ j ∈ F i
  bs : ∀ i j, i ∈ B j ↔ j ∈ B i
  diag : ∀ i, i ∉ B i
  deg : ∀ i, sz (F i) = q+1-f i
  gram : ∀ x y, sz (F x ∩ F y) =
    1 + (if x=y then q-f x else 0) - bit (B x) y
theorem sum_common (h : Rows q F B f) (S : Finset V) (x : V) :
    (∑ y ∈ S, sz (F x ∩ F y)) =
    sz S + bit S x * (q-f x) - sz (S ∩ B x) := by
  simp_rw [h.gram]
  rw [sum_sub_distrib,sum_add_distrib,units,mul_one,sum_ite_eq,inner]
  simp [bit]
theorem row (h : Rows q F B f) (x : V) :
    sz (B x) = 1 + q*f x + cost F f x := by
  have he : (∑ i ∈ F x, sz (F i)) = ∑ y, sz (F x ∩ F y) := by
    have ht := cross h.sym (F x) (fun _ => 1)
    simp only [units,mul_one] at ht
    rw [ht]
    exact sum_congr rfl fun y _ => by rw [inter_comm]
  have hn : sz (univ : Finset V) = q^2+q+2 := by rw [sz,card_univ,h.order]
  simp_rw [h.deg] at he
  rw [sum_sub_distrib,units,h.deg,sum_common h,univ_inter,hn,
    show bit univ x = 1 by simp [bit]] at he
  unfold cost
  linarith
theorem commute (h : Rows q F B f) (x y : V) :
    sz (B x ∩ F y) = sz (F x ∩ B y) + (f x-f y)*(1-bit (F x) y) := by
  have eq : (∑ i ∈ F y, sz (F x ∩ F i)) = ∑ j ∈ F x, sz (F y ∩ F j) := by
    calc
      _ = ∑ i ∈ F y, ∑ j ∈ F x, bit (F i) j :=
        sum_congr rfl fun i _ => (inner _ _).symm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        simp_rw [flip h.sym j]
        rw [inner]
  rw [sum_common h,sum_common h,h.deg,h.deg,inter_comm (F y) (B x),flip h.sym x y] at eq
  linarith
theorem block (h : Rows q F B f) (S T : Finset V) :
    (∑ x ∈ S, ∑ y ∈ T, sz (F x ∩ F y)) =
      sz S * sz T + q * sz (S ∩ T) - (∑ i ∈ S ∩ T, f i) -
      ∑ x ∈ S, sz (B x ∩ T) := by
  simp_rw [sum_common h,inter_comm T (B _)]
  rw [sum_sub_distrib,sum_add_distrib,units,restrict,sum_sub_distrib,units]
  ring
theorem expand (h : Rows q F B f) {x y : V} (ne : x ≠ y) :
    sz (B x ∩ B y) + (∑ i ∈ F x, sz (B i ∩ F y)) =
    1 + f x * f y + cost F f x + cost F f y +
    (q-f x-f y)*bit (B x) y - (∑ i ∈ F x ∩ F y, f i) := by
  have ha : (∑ i ∈ F x, sz (F i ∩ B y)) =
      sz (B y) + bit (B x) y * (q-f x) - sz (B x ∩ B y) := by
    have he (i : V) (_ : i ∈ F x) : sz (F i ∩ B y) = ∑ j ∈ B y, bit (F j) i := by
      simp_rw [← flip h.sym _ i]
      rw [inner,inter_comm]
    rw [sum_congr rfl he,sum_comm]
    simp_rw [inner]
    rw [sum_common h,flip h.bs x y,inter_comm (B y) (B x)]
  have he (i : V) (_ : i ∈ F x) :
      sz (B i ∩ F y) = sz (F i ∩ B y) + ((f i - f y) - bit (F y) i * (f i - f y)) := by
    rw [commute h,flip h.sym i y]
    ring
  rw [sum_congr rfl he,sum_add_distrib,ha,sum_sub_distrib,restrict,sum_sub_distrib,
    sum_sub_distrib,units,units,h.gram,if_neg ne,h.deg,row h]
  unfold cost
  ring
theorem cube (h : Rows q F B f) (x : V) :
    (∑ i ∈ B x, sz (B i ∩ B x)) =
      (sz (B x))^2 + q * sz (B x) - (∑ i ∈ B x, f i) -
        ∑ i, sz (F i ∩ B x)^2 := by
  rw [second h.sym,block h,inter_self]
  ring
theorem thin (h : Rows q F B f) {x y : V} (ne : x ≠ y) : sz (F x ∩ F y) ≤ 1 := by
  rw [h.gram,if_neg ne,bit]
  split <;> omega
theorem share (h : Rows q F B f) {x y i : V} (hi : i ∈ F x) (hj : i ∈ F y) :
    y ∉ B x := by
  intro hy
  have he : x ≠ y := fun e => h.diag x (e.symm ▸ hy)
  have hp : 0 < sz (F x ∩ F y) := by
    unfold sz
    exact_mod_cast (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)
  rw [h.gram,if_neg he,bit,if_pos hy] at hp
  omega
def plus (f : V → ℤ) (x : V) := max (f x) 0
def lows (f : V → ℤ) := univ.filter fun x => 0 < f x
structure Bounded (q K : ℤ) (F B : V → Finset V) (f : V → ℤ) : Prop extends Rows q F B f where
  base : 20 ≤ K
  big : K ≤ q
  lower : ∀ i, -1 ≤ f i
  upper : ∀ i, (f i)^2 ≤ K
  mass : (∑ i, plus f i) ≤ 2*q+7
  neg : (∑ i, plus (fun j => -f j) i) ≤ 11
variable {K : ℤ}
omit [DecidableEq V] [Fintype V] in
theorem nonneg (f : V → ℤ) (x : V) : 0 ≤ plus f x := le_max_right ..
omit [Fintype V] [DecidableEq V] in
theorem sz_mono {S T : Finset V} (h : S ⊆ T) : sz S ≤ sz T := by
  unfold sz
  exact_mod_cast card_le_card h
omit [DecidableEq V] in
theorem sub_sum (S : Finset V) (g : V → ℤ) (hg : ∀ j, 0 ≤ g j) :
    (∑ i ∈ S, g i) ≤ ∑ i, g i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)
theorem limits (h : Bounded q K F B f) (x : V) :
    plus f x ≤ K ∧ sz (F x) ≤ q+2 ∧ cost F f x ≤ cost F (plus f) x ∧
      0 ≤ cost F (plus f) x ∧ cost F (plus f) x ≤ 2*q+7 ∧ -11 ≤ cost F f x := by
  have hi (i : V) : 0 ≤ f i + plus (fun j => -f j) i := by simp only [plus]; omega
  have hlo := sum_nonneg (s := F x) (fun i _ => hi i)
  rw [sum_add_distrib] at hlo
  have hl := (sub_sum (F x) _ (nonneg (fun j => -f j))).trans h.neg
  refine ⟨?_,?_,sum_le_sum (fun _ _ => le_max_left ..),sum_nonneg (fun _ _ => nonneg _ _),
    (sub_sum _ _ (nonneg f)).trans h.mass,?_⟩
  · unfold plus
    exact max_le (by nlinarith [h.upper x,h.base]) (by have := h.base; omega)
  · rw [h.deg]; have := h.lower x; omega
  · unfold cost
    omega
theorem low_card (f : V → ℤ) (S : Finset V) :
    sz (S ∩ lows f) ≤ ∑ i ∈ S, plus f i := by
  rw [← inner]
  refine sum_le_sum fun i _ => ?_
  simp only [bit,lows,mem_filter,mem_univ,true_and,plus]
  split <;> omega
theorem missing_bounds (h : Bounded q K F B f) (x : V) :
    q*f x - 10 ≤ sz (B x) ∧ sz (B x) ≤ 2*K*q := by
  obtain ⟨h1,_,h2,_,h3,h4⟩ := limits h x
  rw [row h.toRows]
  have h5 : f x ≤ K := (le_max_left ..).trans h1
  have := h.base
  have := h.big
  constructor
  · omega
  · nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ q by omega)]
theorem nearby (h : Bounded q K F B f) (x : V) :
    (∑ i ∈ F x, cost F (plus f) i) ≤ 2*K*q := by
  unfold cost
  rw [cross h.sym]
  have h1 := (limits h x).1
  have h2 := (limits h x).2.1
  calc
    _ ≤ ∑ i, (plus f i + if i=x then sz (F x)*plus f x else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases he : i=x
      · subst i
        rw [inter_self,if_pos rfl]
        exact le_add_of_nonneg_left (nonneg ..)
      rw [if_neg he,add_zero]
      exact (mul_le_mul_of_nonneg_right (thin h.toRows he) (nonneg ..)).trans_eq (one_mul _)
    _ = (∑ i, plus f i) + sz (F x)*plus f x := by simp [sum_add_distrib]
    _ ≤ _ := by
      have := h.base
      have := h.big
      nlinarith [h.mass,mul_le_mul h2 h1 (nonneg ..) (by omega)]
theorem joint (h : Bounded q K F B f) {x y : V} (ne : x ≠ y) :
    sz (B x ∩ B y) + (∑ i ∈ F x, sz (B i ∩ F y)) ≤
      K+2 + cost F (plus f) x + cost F (plus f) y + (q+2)*bit (B x) y := by
  have hl : -(1:ℤ) ≤ ∑ i ∈ F x ∩ F y, f i := by
    have ht := thin h.toRows ne
    calc
      _ ≤ sz (F x ∩ F y)*(-1) := by omega
      _ = ∑ _i ∈ F x ∩ F y, (-1:ℤ) := (units ..).symm
      _ ≤ _ := sum_le_sum fun i _ => h.lower i
  have h1 : f x*f y ≤ K := by nlinarith [sq_nonneg (f x-f y),h.upper x,h.upper y]
  have h2 := (limits h x).2.2.1
  have h3 := (limits h y).2.2.1
  rw [expand h.toRows ne]
  have := h.lower x
  have := h.lower y
  unfold bit
  split <;> linarith
theorem common (h : Bounded q K F B f) {x y v : V}
    (hx : x ∈ F v) (hy : y ∈ F v) (ne : x ≠ y) :
    sz (B x ∩ B y) ≤ K+2 + cost F (plus f) x + cost F (plus f) y := by
  have he := share h.toRows ((h.sym x v).mp hx) ((h.sym y v).mp hy)
  have hj := joint h ne
  rw [bit,if_neg he,mul_zero,add_zero] at hj
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => pos _)).trans hj
variable {T : ℤ} {v : V}
structure Calm (K T : ℤ) (F B : V → Finset V) (f : V → ℤ) (v : V) : Prop where
  big : K ≤ T
  localCost : cost F (plus f) v ≤ T
  misses : ∀ i, sz (B i ∩ F v) ≤ T
theorem total (h : Bounded q K F B f) (c : Calm K T F B f v) :
    (∑ i, sz (B i ∩ F v)) ≤ 5*T*q := by
  have he := cross h.bs (F v) (fun _ => 1)
  simp only [units,mul_one] at he
  rw [← he]
  have hr (i : V) (_ : i ∈ F v) :
      sz (B i) ≤ 1 + q * plus f i + cost F (plus f) i := by
    rw [row h.toRows]
    have := h.big
    have := h.base
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
      (show f i ≤ plus f i from le_max_left ..) (by omega : 0 ≤ q)) _) (limits h i).2.2.1
  have hb := sum_le_sum hr
  rw [sum_add_distrib,sum_add_distrib,units,mul_one,← mul_sum] at hb
  have hv := c.localCost
  unfold cost at hv
  have := h.base
  have := h.big
  have := c.big
  nlinarith only [hb,nearby h v,(limits h v).2.1,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ q by omega),
    mul_le_mul_of_nonneg_right c.big (show 0 ≤ q by omega),
    mul_le_mul_of_nonneg_right (show 2 ≤ T by omega) (show 0 ≤ q by omega),
    show 2 ≤ q by omega]
theorem small_row (h : Bounded q K F B f) (c : Calm K T F B f v)
    (x : V) (hx : x ∈ F v ∩ lows f) :
    (∑ y ∈ F v ∩ lows f, sz (B x ∩ B y)) ≤
      4*K*q + T*(K+2+cost F (plus f) x) := by
  let U := F v ∩ lows f
  have hsum : (∑ y ∈ U, cost F (plus f) y) ≤ 2*K*q :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun y _ _ => (limits h y).2.2.2.1)) (nearby h v)
  have hcard : sz U ≤ T := (low_card f (F v)).trans c.localCost
  have hk := h.base
  have hp := (limits h x).2.2.2.1
  calc
    _ ≤ ∑ y ∈ U, (K+2+cost F (plus f) x + cost F (plus f) y +
        if x=y then sz (B x) else 0) := by
      refine sum_le_sum fun y hy => ?_
      by_cases hx' : x=y
      · subst y; rw [if_pos rfl,inter_self]; omega
      rw [if_neg hx',add_zero]
      exact common h (mem_inter.mp hx).1 (mem_inter.mp hy).1 hx'
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,units,sum_ite_eq,if_pos hx]
      linarith only [hsum,(missing_bounds h x).2,
        mul_le_mul_of_nonneg_right hcard (show 0 ≤ K+2+cost F (plus f) x by omega)]
theorem small_moment (h : Bounded q K F B f) (c : Calm K T F B f v) :
    (∑ i, sz (B i ∩ (F v ∩ lows f))^2) ≤ 8*K*T*q := by
  let U := F v ∩ lows f
  have hs := sum_le_sum (small_row h c)
  have hl : sz U ≤ T := (low_card f (F v)).trans c.localCost
  have hb : (∑ y ∈ U, cost F (plus f) y) ≤ 2*K*q :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun y _ _ => (limits h y).2.2.2.1)) (nearby h v)
  have := h.base
  have := h.big
  have := c.big
  rw [second h.bs]
  apply hs.trans
  rw [sum_add_distrib,units,← mul_sum,sum_add_distrib,units]
  have hle : sz U*(K+2) ≤ 2*K*q :=
    le_trans (mul_le_mul_of_nonneg_right
      ((sz_mono (show U ⊆ F v from inter_subset_left)).trans (limits h v).2.1)
      (show 0 ≤ K+2 by omega)) (by nlinarith [h.base,h.big])
  have hcost : sz U*(K+2) + (∑ y ∈ U, cost F (plus f) y) ≤ 4*K*q := by linarith
  change sz U*(4*K*q) + T*(sz U*(K+2) + ∑ y ∈ U, cost F (plus f) y) ≤ _
  have h0 : 0 ≤ K := by omega
  have h1 : 0 ≤ q := by omega
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*K*q by
    exact mul_nonneg (by omega) h1),mul_le_mul_of_nonneg_left hcost (show 0 ≤ T by omega)]
theorem other_total (h : Bounded q K F B f) (v : V) :
    (∑ i, sz (B i ∩ (F v \ lows f))) ≤ 3*K*q := by
  let U := F v \ lows f
  have he := cross h.bs U (fun _ => 1)
  simp only [units,mul_one] at he
  rw [← he]
  have hk := h.base
  have hq := h.big
  have hs (i : V) (hi : i ∈ U) : sz (B i) ≤ 1 + cost F (plus f) i := by
    have hlo := (mem_sdiff.mp hi).2
    simp [lows] at hlo
    rw [row h.toRows]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) hlo,(limits h i).2.2.1]
  apply (sum_le_sum hs).trans
  rw [sum_add_distrib,units,mul_one]
  have hle : (∑ i ∈ U, cost F (plus f) i) ≤ 2*K*q :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => (limits h i).2.2.2.1)) (nearby h v)
  have hc := (sz_mono (show U ⊆ F v from sdiff_subset)).trans (limits h v).2.1
  nlinarith
theorem moment (h : Bounded q K F B f) (c : Calm K T F B f v) :
    (∑ i, sz (B i ∩ F v)^2) ≤ 22*K*T*q := by
  let u := fun i => sz (B i ∩ (F v ∩ lows f))
  let w := fun i => sz (B i ∩ (F v \ lows f))
  have pt (i : V) (_ : i ∈ (univ : Finset V)) : sz (B i ∩ F v)^2 ≤ 2*u i^2+2*T*w i := by
    have he : sz (B i ∩ F v) = w i + u i := by
      have e : B i ∩ (F v \ lows f) = (B i ∩ F v) \ lows f := by
        ext; simp [and_assoc]
      unfold w u
      rw [e,← inter_assoc]
      unfold sz
      exact_mod_cast (card_sdiff_add_card_inter (B i ∩ F v) (lows f)).symm
    have hl : w i ≤ T :=
      (sz_mono (inter_subset_inter (Subset.refl _) sdiff_subset)).trans (c.misses i)
    rw [he]
    nlinarith only [sq_nonneg (w i - u i),mul_le_mul_of_nonneg_right hl (show 0 ≤ w i from pos _)]
  apply (sum_le_sum pt).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have := c.big
  have := h.base
  have hu : (∑ i, u i^2) ≤ 8*K*T*q := small_moment h c
  have hw : (∑ i, w i) ≤ 3*K*q := other_total h v
  nlinarith only [hu,mul_le_mul_of_nonneg_left hw (show 0 ≤ T by omega)]
theorem reverse_point (h : Bounded q K F B f) (hv : 0 < f v) (i : V) :
    sz (F i ∩ B v)^2 ≤ (f v)^2 + sz (B i ∩ F v)^2 + (2*K+2)*sz (B i ∩ F v) +
      (2*K+1)*plus (fun j => -f j) i := by
  let n := plus (fun j => -f j) i
  let p := sz (B i ∩ F v)
  have h0 : 0 ≤ n := nonneg ..
  have hp : 0 ≤ p := pos _
  have hv' : f v ≤ K := (le_max_left ..).trans (limits h v).1
  have hn : n ≤ 1 := by have := h.lower i; simp only [n,plus]; omega
  have he : sz (F i ∩ B v) ≤ f v+p+n := by
    rw [inter_comm,commute h.toRows,inter_comm (F v) (B i)]
    unfold p n
    simp only [plus,bit]
    split <;> omega
  apply (pow_le_pow_left₀ (pos _) he 2).trans
  change (f v+p+n)^2 ≤ (f v)^2+p^2+(2*K+2)*p+(2*K+1)*n
  nlinarith only [mul_le_mul_of_nonneg_right hv' hp,mul_le_mul_of_nonneg_right hv' h0,
    mul_le_mul_of_nonneg_right hn h0,mul_le_mul_of_nonneg_right hn hp]
theorem reverse_moment (h : Bounded q K F B f) (c : Calm K T F B f v) (hv : 0 < f v) :
    (∑ i, sz (F i ∩ B v)^2) ≤ q^2*(f v)^2+40*K*T*q := by
  have := h.base
  have := h.big
  have := c.big
  apply (sum_le_sum fun i _ => reverse_point h hv i).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,units,
    show sz (univ : Finset V) = q^2+q+2 by rw [sz,card_univ,h.order],
    ← mul_sum,← mul_sum]
  have hk : 0 ≤ K := by omega
  have hq : 0 ≤ q := by omega
  have ht : 0 ≤ T := by omega
  have h1 : (q+2)*(f v)^2 ≤ 2*K*T*q := by
    nlinarith only [mul_le_mul_of_nonneg_left (h.upper v) (show 0 ≤ q+2 by omega),
      mul_le_mul_of_nonneg_right (show 1 ≤ T by omega) (mul_nonneg hk hq),
      mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) hk]
  have h2 : (2*K+1)*11 ≤ 2*K*T*q := by
    have htq : 20 ≤ T*q := by nlinarith [show 1 ≤ T by omega,show 20 ≤ q by omega]
    nlinarith only [mul_le_mul_of_nonneg_left htq hk,show 20 ≤ K by omega]
  nlinarith only [moment h c,h1,h2,mul_le_mul_of_nonneg_left h.neg (show 0 ≤ 2*K+1 by omega),
    mul_le_mul_of_nonneg_left (total h c) (show 0 ≤ 2*K+2 by omega),
    mul_le_mul_of_nonneg_right (show 20 ≤ K by omega) (mul_nonneg ht hq)]
theorem lower_cube (h : Bounded q K F B f) (c : Calm K T F B f v) (hv : 0 < f v) :
    q^2 * f v - 42*K*T*q ≤ ∑ i ∈ B v, sz (B i ∩ B v) := by
  have hK := h.base
  have hq := h.big
  have hT := c.big
  have hv' : f v ≤ K := (le_max_left ..).trans (limits h v).1
  have hh := (missing_bounds h v).1
  have hlo : 0 ≤ q*f v - 10 := by nlinarith [show 1 ≤ f v by omega]
  have hsum : (∑ i ∈ B v, f i) ≤ 2*q+7 :=
    (sum_le_sum (s := B v) (fun i _ => (show f i ≤ plus f i from le_max_left ..))).trans
      ((sub_sum _ _ (nonneg f)).trans h.mass)
  rw [cube h.toRows]
  have h0 : 0 ≤ q := by omega
  have h1 : 0 ≤ K := by omega
  have hc : 20*q*K + 12*q + 7 ≤ 2*K*T*q := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 20 ≤ T by omega) (mul_nonneg h0 h1),
      mul_le_mul_of_nonneg_left hK h0,show 20 ≤ q by omega]
  nlinarith only [hc,hsum,reverse_moment h c hv,pow_le_pow_left₀ hlo hh 2,
    mul_le_mul_of_nonneg_left hh h0,mul_le_mul_of_nonneg_left hv' h0]
omit [Fintype V] in
theorem split_sum (S L : Finset V) (g : V → ℤ) :
    (∑ i ∈ S, g i) = (∑ i ∈ S ∩ L, g i) + ∑ i ∈ S \ L, g i := by
  rw [sum_inter_add_sum_sdiff]
omit [Fintype V] in
theorem flip_sum {B : V → Finset V} (bs : ∀ i j, i ∈ B j ↔ j ∈ B i) (S T : Finset V) :
    (∑ i ∈ S, sz (B i ∩ T)) = ∑ i ∈ T, sz (B i ∩ S) := by
  have eq (S T : Finset V) : (∑ i ∈ S, sz (B i ∩ T)) = ∑ i ∈ S, ∑ j ∈ T, bit (B i) j := by
    simp_rw [inner,inter_comm T]
  rw [eq,eq T S,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => flip bs _ _
omit [Fintype V] in
theorem outside (bs : ∀ i j, i ∈ B j ↔ j ∈ B i) (S L : Finset V) :
    (∑ i ∈ S, sz (B i ∩ S)) ≤ sz (S ∩ L)^2 + 2*∑ i ∈ S \ L, sz (B i) := by
  rw [split_sum S L,flip_sum bs (S ∩ L) S,split_sum S L]
  have h1 : (∑ i ∈ S ∩ L, sz (B i ∩ (S ∩ L))) ≤ sz (S ∩ L)^2 := by
    rw [pow_two,← units]
    exact sum_le_sum fun _ _ => sz_mono inter_subset_right
  have h2 (T : Finset V) : (∑ i ∈ S \ L, sz (B i ∩ T)) ≤ ∑ i ∈ S \ L, sz (B i) :=
    sum_le_sum fun _ _ => sz_mono inter_subset_left
  linarith only [h1,h2 S,h2 (S ∩ L)]
theorem outside_cost (h : Bounded q K F B f) {E : Finset V}
    (he : sz E ≤ T) (reg : ∀ i, i ∉ E → cost F (plus f) i ≤ T) (ht : K ≤ T) (v : V) :
    (∑ i ∈ B v \ lows f, sz (B i)) ≤ 6*K*T*q := by
  let S := B v \ lows f
  have hk := h.base
  have hq := h.big
  have h0 : 0 ≤ K := by omega
  have h1 : 0 ≤ q := by omega
  have h2 : 0 ≤ T := by omega
  rw [split_sum _ E]
  have ex : (∑ i ∈ S ∩ E, sz (B i)) ≤ T*(2*K*q) := by
    calc
      _ ≤ ∑ _i ∈ S ∩ E, 2*K*q := sum_le_sum fun i _ => (missing_bounds h i).2
      _ ≤ _ := by
        rw [units]
        exact mul_le_mul_of_nonneg_right ((sz_mono inter_subset_right).trans he)
          (mul_nonneg (by omega) h1)
  have rest : (∑ i ∈ S \ E, sz (B i)) ≤ 2*K*q*(1+T) := by
    calc
      _ ≤ ∑ _i ∈ S \ E, (1+T) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hs,he⟩ := mem_sdiff.mp hi
        have hlo := (mem_sdiff.mp hs).2
        simp [lows] at hlo
        rw [row h.toRows]
        linarith only [mul_nonpos_of_nonneg_of_nonpos h1 hlo,(limits h i).2.2.1,reg i he]
      _ ≤ _ := by
        rw [units]
        exact mul_le_mul_of_nonneg_right
          ((sz_mono (show S \ E ⊆ B v from sdiff_subset.trans sdiff_subset)).trans
            (missing_bounds h v).2) (by omega)
  change (∑ i ∈ S ∩ E, sz (B i)) + (∑ i ∈ S \ E, sz (B i)) ≤ _
  nlinarith only [ex,rest,mul_le_mul_of_nonneg_right (show 1 ≤ T by omega) (mul_nonneg h0 h1)]
theorem dense (h : Bounded q K F B f) (c : Calm K T F B f v) (hv : 0 < f v)
    {E : Finset V} (he : sz E ≤ T) (reg : ∀ i, i ∉ E → cost F (plus f) i ≤ T)
    (scale : 10000*K*T ≤ q) : 9*q < 10*sz (B v ∩ lows f) := by
  have hk := h.base
  have hq := h.big
  have ht := c.big
  have h1 := lower_cube h c hv
  have h2 := outside h.bs (B v) (lows f)
  have h3 := outside_cost h he reg c.big v
  have h0 : 0 < q := by omega
  by_contra! hn
  nlinarith only [h1,h2,h3,mul_le_mul_of_nonneg_left scale h0.le,
    mul_le_mul_of_nonneg_left (show 1 ≤ f v by omega) (sq_nonneg q),
    pow_le_pow_left₀ (show 0 ≤ 10*sz (B v ∩ lows f) by have := pos (B v ∩ lows f); omega) hn 2,
    sq_pos_of_pos h0]
omit [Fintype V] in
theorem three_sets (X Y Z L : Finset V) :
    sz (X ∩ L) + sz (Y ∩ L) + sz (Z ∩ L) ≤
      sz L + sz (X ∩ Y) + sz (X ∩ Z) + sz (Y ∩ Z) := by
  let A := X ∩ L
  let C := Y ∩ L
  let D := Z ∩ L
  have hs : (A ∪ C) ∪ D ⊆ L := union_subset
    (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have h1 : A ∩ C ⊆ X ∩ Y := inter_subset_inter inter_subset_left inter_subset_left
  have h2 : (A ∪ C) ∩ D ⊆ (X ∩ Z) ∪ (Y ∩ Z) := by
    rw [union_inter_distrib_right]
    exact union_subset_union
      (inter_subset_inter inter_subset_left inter_subset_left)
      (inter_subset_inter inter_subset_left inter_subset_left)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have := card_le_card hs
  have := card_le_card h1
  have := card_union_add_card_inter A C
  have := card_union_add_card_inter (A ∪ C) D
  change sz A + sz C + sz D ≤ _
  unfold sz
  omega
theorem two (h : Bounded q K F B f) {E : Finset V}
    (he : sz E ≤ T) (reg : ∀ i, i ∉ E → Calm K T F B f i)
    (ht : K ≤ T) (scale : 10000*K*T ≤ q) (x : V) :
    ((F x ∩ lows f) \ E).card ≤ 2 := by
  let U := (F x ∩ lows f) \ E
  have big (y : V) (hy : y ∈ U) : 9*q < 10*sz (B y ∩ lows f) := by
    obtain ⟨hyl,hye⟩ := mem_sdiff.mp hy
    exact dense h (reg y hye) (mem_filter.mp (mem_inter.mp hyl).2).2 he
      (fun i hi => (reg i hi).localCost) scale
  have little (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (ne : y ≠ z) :
      sz (B y ∩ B z) ≤ K+2+2*T := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    obtain ⟨hc,hd⟩ := mem_sdiff.mp hz
    have hh := common h (mem_inter.mp ha).1 (mem_inter.mp hc).1 ne
    have := (reg y hb).localCost
    have := (reg z hd).localCost
    omega
  have hl := low_card f univ
  rw [univ_inter] at hl
  have := h.mass
  have := h.base
  have hq : 10000*T ≤ q := by
    nlinarith only [scale,mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (show 0 ≤ T by omega)]
  by_contra! ge
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp ge
  have := three_sets (B a) (B b) (B c) (lows f)
  have := big a ha
  have := big b hb
  have := big c hc
  have := little a ha b hb ab
  have := little a ha c hc ac
  have := little b hb c hc bc
  omega
theorem uniform_cost (h : Bounded q K F B f) {E : Finset V}
    (he : sz E ≤ T) (reg : ∀ i, i ∉ E → Calm K T F B f i)
    (ht : K ≤ T) (scale : 10000*K*T ≤ q) (x : V) :
    cost F (plus f) x ≤ (2+sz E)*K := by
  have hk := h.base
  have hsub : F x ∩ lows f ⊆ ((F x ∩ lows f) \ E) ∪ E := by
    intro i hi
    by_cases h : i ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hc : sz (F x ∩ lows f) ≤ 2+sz E := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := two h he reg ht scale x
    unfold sz
    omega
  have hsum : cost F (plus f) x = ∑ i ∈ F x ∩ lows f, plus f i := by
    unfold cost
    rw [← restrict]
    refine sum_congr rfl fun i _ => ?_
    simp only [bit,lows,mem_filter,mem_univ,true_and,plus]
    split <;> simp
    omega
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ F x ∩ lows f, K := sum_le_sum fun i _ => (limits h i).1
    _ ≤ _ := by rw [units]; exact mul_le_mul_of_nonneg_right hc (by omega)
end MissingPairs
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/c3e02d403f04f88dfd98 (via LTS Wiki)
open Finset
namespace MissingPairs
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q K L J : ℤ} {f : V → ℤ}
def heavy (L : ℤ) (F : V → Finset V) (f : V → ℤ) :=
  univ.filter fun i => L < cost F (plus f) i
def Large (L : ℤ) (F B : V → Finset V) (v i : V) :=
  5*L ≤ sz (B v ∩ F i) ∧ 5*L ≤ sz (B i ∩ F v)
def partners (L : ℤ) (F B : V → Finset V) (v : V) :=
  univ.filter fun i => 5*L ≤ sz (B v ∩ F i) ∧ 5*L ≤ sz (B i ∩ F v)
structure Scale (q K L J : ℤ) : Prop where
  cutoff : K ≤ L
  small : 100000*K*L ≤ q
  bound : 20*K^2*q^2 ≤ J*L^2
  nonneg : 1 ≤ J
theorem raw_second (h : Bounded q K F B f) (S : Finset V) :
    (∑ i, sz (F i ∩ S)^2) ≤ sz S*(sz S+(q+2)) := by
  rw [second h.sym,← units]
  refine sum_le_sum fun x hx => ?_
  calc
    _ ≤ ∑ y ∈ S, (1 + if x=y then q+2 else 0) := by
      refine sum_le_sum fun y _ => ?_
      by_cases he : x=y
      · subst y; rw [if_pos rfl,inter_self]
        have := (limits h x).2.1
        omega
      rw [if_neg he,add_zero]
      exact thin h.toRows he
    _ = _ := by rw [sum_add_distrib,units,mul_one,sum_ite_eq,if_pos hx]
theorem cutoff_count (h : Bounded q K F B f) (s : Scale q K L J)
    (S : Finset V) (g : V → ℤ) (lower : ∀ i ∈ S, L ≤ g i)
    (upper : (∑ i, g i ^ 2) ≤ 20*K^2*q^2) : sz S ≤ J := by
  have hb := h.base
  have hl := s.cutoff
  have hs : sz S*L^2 ≤ J*L^2 := by
    rw [← units]
    exact (sum_le_sum fun i hi => pow_le_pow_left₀ (by omega : 0 ≤ L) (lower i hi) 2).trans
      ((sub_sum _ (fun i => g i^2) (fun i => sq_nonneg _)).trans (upper.trans s.bound))
  exact le_of_mul_le_mul_right hs (sq_pos_of_pos (by omega))
theorem heavy_count (h : Bounded q K F B f) (s : Scale q K L J) :
    sz (heavy L F f) ≤ J := by
  have hk := h.base
  have hq := h.big
  have hlo := low_card f univ
  rw [univ_inter] at hlo
  have hl := hlo.trans h.mass
  have hc (i : V) : cost F (plus f) i ≤ K*sz (F i ∩ lows f) := by
    rw [mul_comm,← units,← restrict]
    refine sum_le_sum fun j _ => ?_
    by_cases e : 0 < f j
    · rw [bit,if_pos (show j ∈ lows f from mem_filter.mpr ⟨mem_univ _,e⟩),one_mul]
      exact (limits h j).1
    rw [bit,if_neg (show j ∉ lows f from fun he => e (mem_filter.mp he).2)]
    unfold plus; omega
  refine cutoff_count h s _ (cost F (plus f)) (fun i hi => (mem_filter.mp hi).2.le) ?_
  have hle : sz (lows f)*(sz (lows f)+(q+2)) ≤ 20*q^2 := by
    have hh : sz (lows f) ≤ 3*q := by omega
    have hr : sz (lows f)+(q+2) ≤ 5*q := by omega
    nlinarith only [mul_le_mul hh hr (by have := pos (lows f); omega) (by omega),sq_nonneg q]
  calc
    _ ≤ ∑ i, (K^2 * sz (F i ∩ lows f)^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (limits h i).2.2.2.1 (hc i) 2
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left ((raw_second h (lows f)).trans hle) (sq_nonneg K)]
theorem partner_count (h : Bounded q K F B f) (s : Scale q K L J) (v : V) :
    sz (partners L F B v) ≤ J := by
  have hk := h.base
  have hq := h.big
  have hl := s.cutoff
  refine cutoff_count h s _ (fun i => sz (F i ∩ B v)) ?_ ?_
  · intro i hi
    have ha := (mem_filter.mp hi).2.1
    rw [inter_comm]
    omega
  apply (raw_second h (B v)).trans
  have hp := pos (B v)
  have hu := (missing_bounds h v).2
  have ht : q+2 ≤ K*q := by nlinarith
  have hv : sz (B v) + (q+2) ≤ 3*K*q := by linarith
  nlinarith only [mul_le_mul hu hv (by omega) (by omega),sq_nonneg (K*q)]
variable {i j x y v w : V}
omit [Fintype V] in
theorem Large.rev (a : Large L F B i j) : Large L F B j i := ⟨a.2,a.1⟩
omit [DecidableEq V] in
theorem light (hi : i ∉ heavy L F f) : cost F (plus f) i ≤ L :=
  le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
theorem extreme (h : Bounded q K F B f) (s : Scale q K L J)
    (ht : 9*L ≤ sz (B i ∩ F v)) : Large L F B v i := by
  have hh := commute h.toRows v i
  rw [inter_comm (F v) (B i)] at hh
  have hv := h.lower v
  have hi : f i ≤ K := (le_max_left ..).trans (limits h i).1
  have := h.base
  have := s.cutoff
  unfold bit at hh
  unfold Large
  split at hh <;> omega
theorem nonedge (h : Bounded q K F B f) (s : Scale q K L J)
    (a : Large L F B v i) : i ∉ F v := by
  intro hi
  have sub : B i ∩ F v ⊆ {v} := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    exact False.elim ((share h.toRows ((h.sym i v).mp hi) ((h.sym y v).mp h2)) h1)
  have hh := sz_mono sub
  have he : sz ({v} : Finset V) = 1 := by simp [sz]
  have := h.base
  have := s.cutoff
  have := a.2
  omega
theorem forced_heavy (h : Bounded q K F B f) (s : Scale q K L J)
    (a : Large L F B v i) (hi : i ∉ heavy L F f) (hx : x ∈ F v)
    (hc : x ∉ B i) : x ∈ heavy L F f := by
  by_contra no
  have ne : x ≠ i := fun e => nonedge h s a (e ▸ hx)
  have hj := joint h ne
  rw [bit,if_neg (show i ∉ B x from fun h' => hc ((h.bs i x).mp h')),mul_zero] at hj
  have hsub : sz (B v ∩ F i) ≤ ∑ j ∈ F x, sz (B j ∩ F i) :=
    single_le_sum (f := fun j => sz (B j ∩ F i)) (fun _ _ => pos _) ((h.sym x v).mp hx)
  have := light hi
  have := light no
  have := s.cutoff
  have := h.base
  have := a.1
  have := pos (B x ∩ B i)
  omega
theorem central (h : Bounded q K F B f) (s : Scale q K L J)
    (a : Large L F B v i) (hv : v ∉ heavy L F f) (hi : i ∉ heavy L F f)
    (hx : x ∈ F v) (hy : y ∈ F i) (edge : y ∈ F x) :
    x ∈ heavy L F f ∧ y ∈ heavy L F f := by
  exact ⟨forced_heavy h s a hi hx (share h.toRows hy edge),
    forced_heavy h s a.rev hv hy (share h.toRows hx ((h.sym y x).mp edge))⟩
theorem almost_all (h : Bounded q K F B f) (s : Scale q K L J)
    (a : Large L F B v i) (hi : i ∉ heavy L F f) :
    q+1-K-J ≤ sz (B i ∩ F v) := by
  have hs : F v \ B i ⊆ heavy L F f := fun _ hy =>
    forced_heavy h s a hi (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  have hu := (sz_mono hs).trans (heavy_count h s)
  have he : sz (F v \ B i) + sz (B i ∩ F v) = sz (F v) := by
    rw [inter_comm]
    unfold sz
    exact_mod_cast card_sdiff_add_card_inter (F v) (B i)
  rw [h.deg] at he
  have : f v ≤ K := (le_max_left ..).trans (limits h v).1
  omega
omit [Fintype V] in
theorem rectangle (bs : ∀ i j, i ∈ B j ↔ j ∈ B i)
    {S T : Finset V} (hx : x ∈ S) (hy : y ∈ T) :
    sz (B x ∩ T) + sz (B y ∩ S) ≤ (∑ j ∈ S, sz (B j ∩ T)) + 1 := by
  have h1 : sz (B y ∩ S) ≤ sz (B y ∩ S.erase x) + 1 := by
    have hsub : B y ∩ S ⊆ insert x (B y ∩ S.erase x) := by
      intro j hj
      by_cases e : j=x
      · exact mem_insert.mpr (.inl e)
      obtain ⟨ha,hb⟩ := mem_inter.mp hj
      exact mem_insert_of_mem (mem_inter.mpr ⟨ha,mem_erase.mpr ⟨e,hb⟩⟩)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    unfold sz; omega
  have h2 : sz (B y ∩ S.erase x) ≤ ∑ j ∈ T, sz (B j ∩ S.erase x) :=
    single_le_sum (f := fun j => sz (B j ∩ S.erase x)) (fun _ _ => pos _) hy
  rw [flip_sum bs T (S.erase x)] at h2
  have he := sum_erase_add S (fun j => sz (B j ∩ T)) hx
  omega
theorem no_parallel (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (a : Large L F B v i) (b : Large L F B w j)
    (hv : v ∉ heavy L F f) (hw : w ∉ heavy L F f)
    (hi : i ∉ heavy L F f) (hjl : j ∉ heavy L F f)
    (ne : v ≠ j) (e : w ∈ F v) (e' : i ∈ F j) : False := by
  have hu := rectangle h.bs e e'
  have hh := joint h ne
  have h1 := almost_all h s b.rev hw
  have h2 := almost_all h s a hi
  have := light hv
  have := light hjl
  have := pos (B v ∩ B j)
  have := h.base
  have := s.cutoff
  have hq : 100*L ≤ q := by nlinarith [s.small]
  unfold bit at hh
  split at hh <;> omega
structure Matching (L : ℤ) (F B : V → Finset V) (f : V → ℤ) (R : V → Finset V) : Prop where
  sym : ∀ x y, x ∈ R y ↔ y ∈ R x
  single : ∀ x, (R x).card ≤ 1
  light : ∀ x y, y ∈ R x → x ∉ heavy L F f
  large : ∀ x y, y ∈ R x → Large L F B x y
variable {R G : V → Finset V}
theorem no_new_square (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (m : Matching L F B f R)
    (sub : ∀ i, G i ⊆ F i) (gs : ∀ i j, i ∈ G j ↔ j ∈ G i)
    (blocked : ∀ v i, i ∈ R v → ∀ x ∈ G v, ∀ y ∈ G i, y ∉ G x)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (ab : b ∈ R a) (bc : c ∈ G b ∪ R b) (cd : d ∈ G c ∪ R c) (ad : d ∈ G a ∪ R a) :
    False := by
  have ba := (m.sym b a).mp ab
  have bc' := (mem_union.mp bc).resolve_right
    (fun r => hac (card_le_one.mp (m.single b) a ba c r))
  have ad' := (mem_union.mp ad).resolve_right
    (fun r => hbd (card_le_one.mp (m.single a) b ab d r))
  rcases mem_union.mp cd with hcd|hcd
  · exact blocked a b ab d ad' c bc' ((gs d c).mp hcd)
  have dc := (m.sym d c).mp hcd
  exact no_parallel h s hj (m.large a b ab) (m.large d c dc)
    (m.light a b ab) (m.light d c dc) (m.light b a ba) (m.light c d hcd)
    hac (sub a ad') ((h.sym c b).mp (sub b bc'))
theorem exchange_thin (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (m : Matching L F B f R)
    (sub : ∀ i, G i ⊆ F i) (gs : ∀ i j, i ∈ G j ↔ j ∈ G i)
    (blocked : ∀ v i, i ∈ R v → ∀ x ∈ G v, ∀ y ∈ G i, y ∉ G x) :
    ∀ a c, a ≠ c → ((G a ∪ R a) ∩ (G c ∪ R c)).card ≤ 1 := by
  intro a c ne
  apply card_le_one.mpr
  intro b hb d hd
  by_contra hbd
  obtain ⟨ab,cb⟩ := mem_inter.mp hb
  obtain ⟨ad,cd⟩ := mem_inter.mp hd
  have rev (i j : V) : i ∈ G j ∪ R j ↔ j ∈ G i ∪ R i := by
    simp only [mem_union,gs i j,m.sym i j]
  have kill {a b c d : V} := no_new_square h s hj m sub gs blocked (a := a) (b := b) (c := c) (d := d)
  have ab' := (mem_union.mp ab).resolve_right
    (fun r => kill ne hbd r ((rev b c).mp cb) cd ad)
  have cb' := (mem_union.mp cb).resolve_right
    (fun r => kill (Ne.symm ne) hbd r ((rev b a).mp ab) ad cd)
  have ad' := (mem_union.mp ad).resolve_right
    (fun r => kill ne (Ne.symm hbd) r ((rev d c).mp cd) cb ab)
  have cd' := (mem_union.mp cd).resolve_right
    (fun r => kill (Ne.symm ne) (Ne.symm hbd) r ((rev d a).mp ad) ab cb)
  have ht : (F a ∩ F c).card ≤ 1 := by
    have := thin h.toRows ne
    unfold sz at this
    omega
  exact hbd (card_le_one.mp ht b (mem_inter.mpr ⟨sub a ab',sub c cb'⟩)
    d (mem_inter.mpr ⟨sub a ad',sub c cd'⟩))
def active (R : V → Finset V) := univ.filter fun i => (R i).Nonempty
omit [DecidableEq V] in
theorem active_mem (hr : i ∈ R j) : j ∈ active R :=
  mem_filter.mpr ⟨mem_univ _,i,hr⟩
theorem maximal (L : ℤ) (F B : V → Finset V) (f : V → ℤ) :
    ∃ R : V → Finset V, Matching L F B f R ∧ (∀ i, i ∉ R i) ∧
      ∀ v i, v ≠ i → v ∉ heavy L F f → i ∉ heavy L F f → Large L F B v i →
        v ∈ active R ∨ i ∈ active R := by
  classical
  let M := univ.filter fun R : V → Finset V => Matching L F B f R ∧ ∀ i, i ∉ R i
  have h0 : M.Nonempty := by
    refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,⟨?_,?_,?_,?_⟩,?_⟩⟩ <;> simp
  obtain ⟨R,hR,hm⟩ := exists_max_image M (fun R => (active R).card) h0
  obtain ⟨_,m,ir⟩ := mem_filter.mp hR
  refine ⟨R,m,ir,?_⟩
  intro v i ne hv hi a
  by_contra no
  let D := fun x => (R x) ∪ ({v,i} : Finset V).filter (fun y => x=v ∧ y=i ∨ x=i ∧ y=v)
  have entry (x y : V) : y ∈ D x ↔ y ∈ R x ∨ (x=v ∧ y=i) ∨ (x=i ∧ y=v) := by
    simp only [D,mem_union,mem_filter,mem_insert,mem_singleton]
    tauto
  have ed (x : V) : x ∉ D x := by
    rw [entry]
    rintro (r|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ir x r
    · exact ne rfl
    · exact ne rfl
  have dm : Matching L F B f D := by
    constructor
    · intro x y
      rw [entry,entry,m.sym x y]
      tauto
    · intro x
      apply card_le_one.mpr
      intro y hy z hz
      rw [entry] at hy hz
      have ep (r : x ∈ active R) : x ≠ v ∧ x ≠ i :=
        ⟨fun e => no (.inl (e ▸ r)),fun e => no (.inr (e ▸ r))⟩
      rcases hy with hy|hy|hy <;> rcases hz with hz|hz|hz
      · exact card_le_one.mp (m.single x) y hy z hz
      · exact False.elim ((ep (active_mem hy)).1 hz.1)
      · exact False.elim ((ep (active_mem hy)).2 hz.1)
      · exact False.elim ((ep (active_mem hz)).1 hy.1)
      · exact hy.2.trans hz.2.symm
      · exact False.elim (ne (hy.1.symm.trans hz.1))
      · exact False.elim ((ep (active_mem hz)).2 hy.1)
      · exact False.elim (ne (hz.1.symm.trans hy.1))
      · exact hy.2.trans hz.2.symm
    · intro x y hy
      rcases (entry x y).mp hy with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact m.light x y r
      · exact hv
      · exact hi
    · intro x y hy
      rcases (entry x y).mp hy with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact m.large x y r
      · exact a
      · exact a.rev
  have sub : insert v (active R) ⊆ active D := by
    intro x hx
    rcases mem_insert.mp hx with e|hx
    · subst x
      exact active_mem ((entry v i).mpr (.inr (.inl ⟨rfl,rfl⟩)))
    obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
    exact active_mem ((entry x y).mpr (.inl hy))
  have hh := (card_le_card sub).trans (hm D (mem_filter.mpr ⟨mem_univ _,dm,ed⟩))
  rw [card_insert_of_notMem (show v ∉ active R from fun h => no (.inl h))] at hh
  omega
def Extremal (F : V → Finset V) : Prop :=
  ∀ U : V → Finset V, (∀ i j, i ∈ U j ↔ j ∈ U i) → (∀ i, i ∉ U i) →
    (∀ i j, i ≠ j → (U i ∩ U j).card ≤ 1) → (∑ i, sz (U i)) ≤ ∑ i, sz (F i)
theorem exchange_bound (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (ex : Extremal F) (diag : ∀ x, x ∉ F x)
    (m : Matching L F B f R) (ir : ∀ i, i ∉ R i) :
    sz (active R) ≤ J^2 := by
  let H := heavy L F f
  let G := fun i => (F i).filter fun j => i ∉ H ∨ j ∉ H
  have sub (i : V) : G i ⊆ F i := filter_subset ..
  have gs (i j : V) : i ∈ G j ↔ j ∈ G i := by
    simp only [G,mem_filter,h.sym i j,or_comm]
  have blocked (v i : V) (hr : i ∈ R v) (x : V) (hx : x ∈ G v) (y : V) (hy : y ∈ G i) :
      y ∉ G x := by
    intro hxy
    have hc := central h s (m.large v i hr) (m.light v i hr)
      (m.light i v ((m.sym i v).mp hr)) (sub _ hx) (sub _ hy) (sub _ hxy)
    exact (mem_filter.mp hxy).2.elim (fun e => e hc.1) (fun e => e hc.2)
  have hs := ex (fun i => G i ∪ R i)
    (fun i j => by simp only [mem_union,gs i j,m.sym i j])
    (fun i hi => (mem_union.mp hi).elim (fun r => diag i (sub i r)) (ir i))
    (exchange_thin h s hj m sub gs blocked)
  have hd (i : V) : Disjoint (G i) (R i) := by
    exact disjoint_left.mpr fun j hg hr => nonedge h s (m.large i j hr) (sub i hg)
  have pt (i : V) (_ : i ∈ (univ : Finset V)) :
      sz (F i) + bit (active R) i ≤ sz (G i ∪ R i) + bit H i * sz H := by
    have eq : sz (G i ∪ R i) = sz (G i) + sz (R i) := by
      unfold sz; rw [card_union_of_disjoint (hd i),Nat.cast_add]
    have rle : bit (active R) i ≤ sz (R i) := by
      unfold bit
      split
      · rename_i ha
        have hp := card_pos.mpr (mem_filter.mp ha).2
        unfold sz; omega
      · exact pos _
    have gle : sz (F i) ≤ sz (G i) + bit H i * sz H := by
      by_cases hi : i ∈ H
      · have hsub : F i ⊆ G i ∪ H := by
          intro j hj
          by_cases hj' : j ∈ H
          · exact mem_union_right _ hj'
          exact mem_union_left _ (mem_filter.mpr ⟨hj,.inr hj'⟩)
        rw [bit,if_pos hi,one_mul]
        unfold sz
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have he : G i = F i := by ext; simp [G,hi]
      rw [he,bit,if_neg hi,zero_mul,add_zero]
    omega
  have hh := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,inner,univ_inter,← sum_mul,inner,univ_inter] at hh
  have hc : sz H ≤ J := heavy_count h s
  have ht := pow_le_pow_left₀ (pos H) hc 2
  rw [pow_two (sz H)] at ht
  omega
omit [Fintype V] in
theorem union_bound {A : Finset V} (g : V → Finset V) {k : ℤ}
    (hg : ∀ i ∈ A, sz (g i) ≤ k) : sz (A.biUnion g) ≤ sz A * k := by
  rw [← units]
  apply le_trans (b := ∑ i ∈ A, sz (g i)) _ (sum_le_sum hg)
  unfold sz
  exact_mod_cast (card_biUnion_le (s := A) (t := g))
omit [Fintype V] in
theorem union_size (S T : Finset V) : sz (S ∪ T) ≤ sz S + sz T := by
  unfold sz
  exact_mod_cast card_union_le S T
def both (H : Finset V) (F : V → Finset V) :=
  H.biUnion fun x => (H.erase x).biUnion fun y => F x ∩ F y
theorem both_count (h : Bounded q K F B f) {H : Finset V} (hj : sz H ≤ J) :
    sz (both H F) ≤ J^2 := by
  have h0 := (pos H).trans hj
  calc
    _ ≤ sz H * J := by
      refine union_bound _ (fun i _ => ?_)
      have h1 := (sz_mono (erase_subset i H)).trans hj
      calc
        _ ≤ sz (H.erase i)*1 :=
          union_bound _ (fun j he => thin h.toRows (Ne.symm (mem_erase.mp he).1))
        _ ≤ J := by omega
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hj h0
theorem exceptions (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (ex : Extremal F) (diag : ∀ x, x ∉ F x) :
    ∃ E : Finset V, sz E ≤ 5*J^3 ∧ ∀ v, v ∉ E →
      v ∉ heavy L F f ∧ (∀ i, Large L F B v i → i=v) ∧
      (Large L F B v v → ∀ x ∈ F v, ∀ y ∈ F v, y ∉ F x) := by
  obtain ⟨R,m,ir,maxi⟩ := maximal L F B f
  let H := heavy L F f
  let U := H ∪ active R
  let E := (U ∪ U.biUnion (partners L F B)) ∪ both H F
  refine ⟨E,?_,?_⟩
  · have h0 := s.nonneg
    have hh : sz H ≤ J := heavy_count h s
    have hm := exchange_bound h s hj ex diag m ir
    have hu : sz U ≤ J+J^2 := (union_size _ _).trans (add_le_add hh hm)
    have hb := both_count h hh
    have hp : sz (U.biUnion (partners L F B)) ≤ (J+J^2)*J :=
      (union_bound _ (fun i _ => partner_count h s i)).trans (mul_le_mul_of_nonneg_right hu (by omega))
    have hle := (union_size _ _).trans (add_le_add ((union_size _ _).trans (add_le_add hu hp)) hb)
    apply hle.trans
    have h1 : J ≤ J^2 := by nlinarith
    have h2 : J^2 ≤ J^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ J)]
    linarith
  · intro v hv
    have hu : v ∉ U := fun e => hv (mem_union_left _ (mem_union_left _ e))
    have light : v ∉ H := fun e => hu (mem_union_left _ e)
    refine ⟨light,?_,?_⟩
    · intro i a
      have hi : i ∉ U := fun e => hv (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,e,mem_filter.mpr ⟨mem_univ _,a.rev⟩⟩)))
      by_contra ne
      exact (maxi v i (Ne.symm ne) light (fun e => hi (mem_union_left _ e)) a).elim
        (fun e => hu (mem_union_right _ e)) (fun e => hi (mem_union_right _ e))
    · intro a x hx y hy edge
      obtain ⟨h1,h2⟩ := central h s a light light hx hy edge
      have ne : y ≠ x := fun e => diag x (e ▸ edge)
      exact hv (mem_union_right _ (mem_biUnion.mpr ⟨x,h1,
        mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne,h2⟩,mem_inter.mpr
          ⟨(h.sym x v).mp hx,(h.sym y v).mp hy⟩⟩⟩))
end MissingPairs
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/f04c041cbcaea5b65856 (via LTS Wiki)
open Finset
namespace MissingPairs
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q K L J : ℤ} {f : V → ℤ}
def missing (F : V → Finset V) (x : V) :=
  univ.filter fun y => y ≠ x ∧ Disjoint (F x) (F y)
def defect (q : ℤ) (F : V → Finset V) (i : V) := q+1-sz (F i)
theorem build (F : V → Finset V) (hn : (Fintype.card V : ℤ) = q^2+q+2)
    (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (sparse : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1) :
    Rows q F (missing F) (defect q F) := by
  refine ⟨hn,sym,?_,?_,?_,?_⟩
  · intro i j
    simp only [missing,mem_filter,mem_univ,ne_comm,disjoint_comm]
  · intro i
    simp [missing]
  · intro i
    unfold defect; omega
  · intro i j
    by_cases h : i=j
    · subst j
      simp [bit,missing,defect]; omega
    rw [if_neg h,bit]
    have hu := sparse i j h
    unfold sz
    by_cases h0 : (F i ∩ F j).card = 0
    · have h1 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      rw [if_pos (show j ∈ missing F i from mem_filter.mpr ⟨mem_univ _,Ne.symm h,h1⟩)]
      omega
    have nn : j ∉ missing F i := fun e => h0
      (card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (mem_filter.mp e).2.2))
    rw [if_neg nn]
    omega
theorem old_gap (h : Rows q F B f) {G : V → Finset V} (sub : ∀ i, F i ⊆ G i)
    (i : V) : missing G i ⊆ B i := by
  intro y hy
  obtain ⟨_,ne,hd⟩ := mem_filter.mp hy
  have hs : Disjoint (F i) (F y) := Disjoint.mono (sub _) (sub _) hd
  have he := h.gram i y
  rw [disjoint_iff_inter_eq_empty.mp hs,sz,card_empty,if_neg (Ne.symm ne),bit] at he
  by_contra no
  rw [if_neg no] at he
  omega
def diagSet (S : Finset V) (i : V) : Finset V := if i ∈ S then {i} else ∅
def added (S : Finset V) (F : V → Finset V) (i : V) := F i ∪ diagSet S i
variable {S : Finset V}
omit [Fintype V] in
theorem on_diagonal (S : Finset V) (i j : V) :
    j ∈ diagSet S i ↔ j=i ∧ i ∈ S := by
  by_cases hi : i ∈ S <;> simp [diagSet,hi]
omit [Fintype V] in
theorem added_sub (S : Finset V) (F : V → Finset V) (i : V) : F i ⊆ added S F i :=
  subset_union_left
omit [Fintype V] in
theorem added_sym (S : Finset V) (sym : ∀ i j, i ∈ F j ↔ j ∈ F i)
    (i j : V) : i ∈ added S F j ↔ j ∈ added S F i := by
  by_cases e : i=j
  · subst j; rfl
  simp [added,on_diagonal,e,Ne.symm e,sym i j]
theorem loop_thin (h : Bounded q K F B f) (s : Scale q K L J) (hj : J ≤ L)
    (conditions : ∀ i ∈ S, i ∉ heavy L F f ∧ Large L F B i i ∧
      ∀ x ∈ F i, ∀ y ∈ F i, y ∉ F x) :
    ∀ i j, i ≠ j → (added S F i ∩ added S F j).card ≤ 1 := by
  have m : Matching L F B f (diagSet S) := by
    constructor
    · intro i j
      by_cases e : i=j
      · subst j; rfl
      simp [on_diagonal,e,Ne.symm e]
    · intro i
      unfold diagSet; split <;> simp
    · intro x y hy
      exact (conditions x ((on_diagonal S x y).mp hy).2).1
    · intro x y hy
      obtain ⟨rfl,hx⟩ := (on_diagonal S x y).mp hy
      exact (conditions _ hx).2.1
  refine exchange_thin h s hj m (fun _ => Subset.rfl) h.sym ?_
  intro v i hi
  obtain ⟨rfl,hv⟩ := (on_diagonal S v i).mp hi
  exact (conditions _ hv).2.2
theorem loop_defect (h : Bounded q K F B f) (diag : ∀ x, x ∉ F x)
    (S : Finset V) (i : V) :
    defect q (added S F) i = if i ∈ S then f i-1 else f i := by
  have hd := h.deg i
  unfold defect
  by_cases hi : i ∈ S
  · have he : added S F i = insert i (F i) := by ext; simp [added,diagSet,hi]
    rw [if_pos hi,he]
    unfold sz at *
    rw [card_insert_of_notMem (diag i)]
    omega
  have he : added S F i = F i := by simp [added,diagSet,hi]
  rw [if_neg hi,he,hd]
  omega
theorem loop_pos (h : Bounded q K F B f) (s : Scale q K L J) {i : V}
    (hi : i ∉ heavy L F f) (a : Large L F B i i) : 0 < f i := by
  by_contra! hn
  have ht := (sz_mono (show B i ∩ F i ⊆ B i from inter_subset_left))
  rw [row h.toRows] at ht
  have := h.big
  have := h.base
  have := s.cutoff
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) hn
  have := (limits h i).2.2.1
  have := light hi
  have := a.1
  omega
theorem loop_bounds (h : Bounded q K F B f) (diag : ∀ x, x ∉ F x)
    (low : ∀ i ∈ S, 0 < f i)
    (sparse : ∀ i j, i ≠ j → (added S F i ∩ added S F j).card ≤ 1) :
    Bounded q K (added S F) (missing (added S F)) (defect q (added S F)) := by
  refine ⟨build _ h.order (added_sym S h.sym) sparse,h.base,h.big,?_,?_,?_,?_⟩
  · intro i
    rw [loop_defect h diag]
    have := h.lower i
    split
    · rename_i hi
      have := low i hi
      omega
    omega
  · intro i
    rw [loop_defect h diag]
    split
    · rename_i hi
      nlinarith [low i hi,h.upper i]
    exact h.upper i
  · refine le_trans (sum_le_sum fun i _ => ?_) h.mass
    simp only [plus,loop_defect h diag]
    split <;> omega
  · refine le_trans (sum_le_sum fun i _ => ?_) h.neg
    simp only [plus,loop_defect h diag]
    split
    · rename_i hi
      have := low i hi
      omega
    omega
theorem loop_cost (h : Bounded q K F B f) (diag : ∀ x, x ∉ F x) (S : Finset V) (v : V) :
    cost (added S F) (plus (defect q (added S F))) v ≤ cost F (plus f) v + K := by
  have hs : added S F v ⊆ insert v (F v) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_insert_of_mem hi
    exact mem_insert.mpr (.inl ((on_diagonal S v i).mp hi).1)
  unfold cost
  calc
    _ ≤ ∑ i ∈ added S F v, plus f i := by
      refine sum_le_sum fun i _ => ?_
      simp only [plus,loop_defect h diag]
      split <;> omega
    _ ≤ ∑ i ∈ insert v (F v), plus f i :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => nonneg ..)
    _ ≤ _ := by
      rw [sum_insert (diag v)]
      have := (limits h v).1
      omega
theorem loop_inter (h : Bounded q K F B f) (S : Finset V) (v i : V) :
    sz (missing (added S F) i ∩ added S F v) ≤ sz (B i ∩ F v)+1 := by
  have hs : missing (added S F) i ∩ added S F v ⊆ insert v (B i ∩ F v) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    rcases mem_union.mp hb with hb|hb
    · exact mem_insert_of_mem (mem_inter.mpr ⟨old_gap h.toRows (added_sub S F) i ha,hb⟩)
    exact mem_insert.mpr (.inl ((on_diagonal S v x).mp hb).1)
  have := (card_le_card hs).trans (card_insert_le _ _)
  unfold sz
  omega
theorem loop_self (h : Bounded q K F B f) {v : V} (hv : v ∈ S) :
    sz (missing (added S F) v ∩ added S F v) = 0 := by
  have hv' : v ∈ added S F v :=
    mem_union_right _ ((on_diagonal S v v).mpr ⟨rfl,hv⟩)
  have he : missing (added S F) v ∩ added S F v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact disjoint_left.mp (mem_filter.mp ha).2.2 hv' ((added_sym S h.sym i v).mp hb)
  rw [he]; simp [sz]
theorem control (h : Bounded q K F B f) (s : Scale q K L J)
    (room : 5*J^3 ≤ L) (ex : Extremal F) (diag : ∀ x, x ∉ F x) :
    ∃ S : Finset V, (∀ i ∈ S, 0 < f i) ∧
      Bounded q K (added S F) (missing (added S F)) (defect q (added S F)) ∧
      ∀ v, cost (added S F) (plus (defect q (added S F))) v ≤ (2+5*J^3)*K := by
  have h1 := s.nonneg
  have hj : J ≤ L := by
    have h2 : J ≤ J^2 := by nlinarith
    have h3 : J^2 ≤ J^3 := by nlinarith [mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ J)]
    omega
  obtain ⟨E,he,off⟩ := exceptions h s hj ex diag
  let S := univ.filter fun i => i ∉ E ∧ i ∈ partners L F B i
  have prop (i : V) (hi : i ∈ S) : i ∉ heavy L F f ∧ Large L F B i i ∧
      ∀ x ∈ F i, ∀ y ∈ F i, y ∉ F x := by
    obtain ⟨_,hne,hp⟩ := mem_filter.mp hi
    have ha : Large L F B i i := (mem_filter.mp hp).2
    exact ⟨(off i hne).1,ha,(off i hne).2.2 ha⟩
  have low (i : V) (hi : i ∈ S) : 0 < f i :=
    loop_pos h s (prop i hi).1 (prop i hi).2.1
  have hb := loop_bounds h diag low (loop_thin h s hj prop)
  refine ⟨S,low,hb,?_⟩
  have hk := h.base
  have hl := s.cutoff
  have hcalm (v : V) (hv : v ∉ E) :
      Calm K (10*L) (added S F) (missing (added S F)) (defect q (added S F)) v := by
    refine ⟨by omega,?_,?_⟩
    · have hh := loop_cost h diag S v
      have := light (off v hv).1
      omega
    · intro i
      by_cases hbig : 9*L ≤ sz (B i ∩ F v)
      · have a := extreme h s hbig
        have hi := (off v hv).2.1 i a
        subst i
        have hs : v ∈ S :=
          mem_filter.mpr ⟨mem_univ _,hv,mem_filter.mpr ⟨mem_univ _,a⟩⟩
        rw [loop_self h hs]
        omega
      have := loop_inter h S v i
      omega
  intro v
  have hq : 10000*K*(10*L) ≤ q := by linarith only [s.small]
  have hev : sz E ≤ 10*L := by omega
  exact (uniform_cost hb hev hcalm (by omega) hq v).trans
    (mul_le_mul_of_nonneg_right (by omega) (by omega))
def limit (K : ℤ) := 20*K^2*(200000*K)^2
def ceiling (K : ℤ) := (2+5*(limit K)^3)*K
def threshold (K : ℤ) := 100000*K*(5*(limit K)^3+K)
theorem cutoff (K q : ℤ) (hk : 20 ≤ K) (hq : threshold K ≤ q) :
    ∃ L, Scale q K L (limit K) ∧ 5*(limit K)^3 ≤ L := by
  let d := 100000*K
  have hd : 0 < d := by unfold d; omega
  have hp : 1 ≤ limit K := by
    have h1 : 1 ≤ K^2 := by nlinarith
    have h2 : 1 ≤ (200000*K)^2 := by nlinarith
    unfold limit
    nlinarith [mul_le_mul h1 h2 (by omega) (by omega)]
  have h3 : 0 ≤ (limit K)^3 := pow_nonneg (by omega) _
  let L := q / d
  have hlo : 5*(limit K)^3+K ≤ L := by
    apply (Int.le_ediv_iff_mul_le hd).mpr
    rw [mul_comm]
    exact hq
  have hs : d*L ≤ q := Int.mul_ediv_self_le (by omega)
  have hlim : q ≤ (200000*K)*L := by
    have hlt : q < (L+1)*d := lt_of_not_ge (fun he => by
      have hh : L+1 ≤ L := (Int.le_ediv_iff_mul_le hd).mpr he
      omega)
    change q ≤ 200000*K*L
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) hd.le
    unfold d at hm hlt
    linarith
  refine ⟨L,⟨by omega,hs,?_,hp⟩,by omega⟩
  have h0 : 0 ≤ q := (mul_nonneg hd.le (show 0 ≤ L by omega)).trans hs
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hlim 2)
    (show 0 ≤ 20*K^2 from mul_nonneg (by decide) (sq_nonneg _))
  unfold limit
  linarith only [hm]
theorem concentration (h : Bounded q K F B f) (hq : threshold K ≤ q)
    (ex : Extremal F) (diag : ∀ x, x ∉ F x) :
    ∃ S : Finset V, (∀ i ∈ S, 0 < f i) ∧
      Bounded q K (added S F) (missing (added S F)) (defect q (added S F)) ∧
      ∀ v, cost (added S F) (plus (defect q (added S F))) v ≤ ceiling K := by
  obtain ⟨L,s,room⟩ := cutoff K q h.base hq
  exact control h s room ex diag
end MissingPairs
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/4752506b5080bfdbdd75 (via LTS Wiki)
open Finset
namespace MissingPairs
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q K : ℤ} {f : V → ℤ}
variable {a b i j : V}
def Thin (F : V → Finset V) : Prop :=
  ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 1
def Walk (F : V → Finset V) (a b : V) : Prop :=
  ∃ x ∈ F a, ∃ y ∈ F b, y ∈ F x
def grow (F : V → Finset V) (a b i : V) :=
  F i ∪ ({a,b} : Finset V).filter fun j => i=a ∧ j=b ∨ i=b ∧ j=a
omit [Fintype V] in
theorem grow_mem : j ∈ grow F a b i ↔ j ∈ F i ∨ i=a ∧ j=b ∨ i=b ∧ j=a := by
  simp only [grow,mem_union,mem_filter,mem_insert,mem_singleton]
  tauto
omit [Fintype V] in
theorem grow_sym (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (a b i j : V) :
    i ∈ grow F a b j ↔ j ∈ grow F a b i := by
  rw [grow_mem,grow_mem,sym i j]
  tauto
omit [Fintype V] in
theorem grow_block (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (da : a ∉ F a) (db : b ∉ F b) (hn : ¬Walk F a b)
    {u v x y : V} (hu : u ≠ x) (hv : v ≠ y)
    (new : v ∈ grow F a b u) (old : v ∉ F u)
    (hy : y ∈ grow F a b u) (hx : x ∈ grow F a b v) (he : y ∈ grow F a b x) : False := by
  have clean {r s : V} (hrs : s ∈ grow F a b r) (h1 : r ≠ a ∨ s ≠ b)
      (h2 : r ≠ b ∨ s ≠ a) : s ∈ F r := by
    rcases grow_mem.mp hrs with e|⟨e,k⟩|⟨e,k⟩
    · exact e
    · exact False.elim (h1.elim (fun n => n e) (fun n => n k))
    · exact False.elim (h2.elim (fun n => n e) (fun n => n k))
  rcases (grow_mem.mp new).resolve_left old with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h1 : y ∈ F u := clean hy (.inr hv.symm) (by
      by_cases e : u=v
      · exact .inr (by subst v; exact hv.symm)
      exact .inl e)
    have h2 : x ∈ F v := clean hx (by
      by_cases e : v=u
      · exact .inr (by subst v; exact hu.symm)
      exact .inl e) (.inr hu.symm)
    have h3 := clean he (.inl hu.symm) (.inl (fun e => db (e ▸ h2)))
    exact hn ⟨y,h1,x,h2,(sym y x).mp h3⟩
  · have h1 : y ∈ F u := clean hy (by
      by_cases e : u=v
      · exact .inr (by subst v; exact hv.symm)
      exact .inl e) (.inr hv.symm)
    have h2 : x ∈ F v := clean hx (.inr hu.symm) (by
      by_cases e : v=u
      · exact .inr (by subst v; exact hu.symm)
      exact .inl e)
    have h3 := clean he (.inl (fun e => da (e ▸ h2))) (.inl hu.symm)
    exact hn ⟨x,h2,y,h1,h3⟩
omit [Fintype V] in
theorem grow_thin (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (sp : Thin F)
    (da : a ∉ F a) (db : b ∉ F b) (hn : ¬Walk F a b) :
    Thin (grow F a b) := by
  intro u x hu
  apply card_le_one.mpr
  intro v h1 y h2
  by_contra hv
  obtain ⟨uv,xv⟩ := mem_inter.mp h1
  obtain ⟨uy,xy⟩ := mem_inter.mp h2
  have rev := grow_sym sym a b
  have uv' : v ∈ F u := by
    by_contra no
    exact grow_block sym da db hn hu hv uv no uy ((rev v x).mp xv) xy
  have xv' : v ∈ F x := by
    by_contra no
    exact grow_block sym da db hn hu.symm hv xv no xy ((rev v u).mp uv) uy
  have uy' : y ∈ F u := by
    by_contra no
    exact grow_block sym da db hn hu (Ne.symm hv) uy no uv ((rev y x).mp xy) xv
  have xy' : y ∈ F x := by
    by_contra no
    exact grow_block sym da db hn hu.symm (Ne.symm hv) xy no xv ((rev y u).mp uy) uv
  exact hv (card_le_one.mp (sp u x hu) v (mem_inter.mpr ⟨uv',xv'⟩)
    y (mem_inter.mpr ⟨uy',xy'⟩))
theorem saturated (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (sp : Thin F)
    (diag : ∀ i, i ∉ F i) (ex : Extremal F)
    (ne : a ≠ b) (hn : b ∉ F a) : Walk F a b := by
  by_contra no
  have di (i : V) : i ∉ grow F a b i := by
    intro hi
    rcases grow_mem.mp hi with e|⟨e,k⟩|⟨e,k⟩
    · exact diag i e
    · exact ne (e.symm.trans k)
    · exact ne (k.symm.trans e)
  have h1 := ex _ (grow_sym sym a b) di (grow_thin sym sp (diag a) (diag b) no)
  have sub (i : V) : F i ⊆ grow F a b i := subset_union_left
  have h2 : sz (F a) < sz (grow F a b a) := by
    unfold sz
    apply Int.ofNat_lt.mpr
    apply card_lt_card
    exact ⟨sub a,fun hs => hn (hs (grow_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))))⟩
  exact (not_lt_of_ge h1) (sum_lt_sum (fun i _ => sz_mono (sub i)) ⟨a,mem_univ _,h2⟩)
theorem max_loops (sym : ∀ i j, i ∈ F j ↔ j ∈ F i) (sp : Thin F)
    (hs : ∀ i j, i ≠ j → j ∉ F i → Walk F i j) :
    ∃ S : Finset V, Thin (added S F) ∧
      ∀ i j, j ∉ added S F i → Walk (added S F) i j := by
  classical
  let A := univ.filter fun S => Thin (added S F)
  have hp : A.Nonempty := by
    have he : added ∅ F = F := by funext i; simp [added,diagSet]
    exact ⟨∅,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact sp⟩⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image A Finset.card hp
  have ht := (mem_filter.mp hS).2
  refine ⟨S,ht,?_⟩
  intro i j no
  by_cases ne : i=j
  · subst j
    by_contra hw
    have hn : i ∉ S := fun e =>
      no (mem_union_right _ ((on_diagonal S i i).mpr ⟨rfl,e⟩))
    have eq : added (insert i S) F = grow (added S F) i i := by
      funext v
      ext w
      rw [grow_mem]
      simp only [added,mem_union,on_diagonal,mem_insert]
      by_cases e : v=i
      · subst v; tauto
      simp [e]
    have ht' : Thin (added (insert i S) F) := by
      rw [eq]
      exact grow_thin (added_sym S sym) ht no no hw
    have := hm _ (mem_filter.mpr ⟨mem_univ _,ht'⟩)
    rw [card_insert_of_notMem hn] at this
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := hs i j ne (fun hj => no (added_sub S F i hj))
  exact ⟨x,added_sub S F _ hx,y,added_sub S F _ hy,added_sub S F _ hxy⟩
theorem no_high (h : Rows q F B f) {D : ℤ} (hq : D+1 < q)
    (hc : ∀ x, cost F (plus f) x ≤ D) (i : V) : 0 ≤ f i := by
  by_contra! hn
  have hr := row h i
  have hp := pos (B i)
  have ht : cost F f i ≤ D :=
    (sum_le_sum (fun _ _ => le_max_left ..)).trans (hc i)
  have h0 : 0 ≤ cost F (plus f) i := sum_nonneg fun _ _ => nonneg ..
  have h1 := hc i
  have := mul_le_mul_of_nonneg_left (show f i ≤ -1 by omega) (show 0 ≤ q by omega)
  linarith
theorem small_intersections (h : Bounded q K F B f) {D : ℤ}
    (hc : ∀ i, cost F (plus f) i ≤ D)
    (hs : ∀ i j, j ∉ F i → Walk F i j) (v i : V) :
    sz (B v ∩ F i) ≤ K+2+2*D := by
  have := h.base
  have h0 : 0 ≤ D := (limits h i).2.2.2.1.trans (hc i)
  by_cases e : i ∈ F v
  · have he : B v ∩ F i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      exact share h.toRows e ((h.sym x i).mp hb) ha
    rw [he,sz,card_empty]; omega
  obtain ⟨x,hx,y,hy,he⟩ := hs v i e
  have ne : i ≠ x := fun r => e (r.symm ▸ hx)
  have hh := joint h (Ne.symm ne)
  rw [bit,if_neg (share h.toRows he hy),mul_zero] at hh
  have hv : sz (B v ∩ F i) ≤ ∑ j ∈ F x, sz (B j ∩ F i) :=
    single_le_sum (f := fun j => sz (B j ∩ F i)) (fun _ _ => pos _) ((h.sym x v).mp hx)
  have := hc x
  have := hc i
  have := pos (B x ∩ B i)
  omega
theorem further (h : Bounded q K F B f) {D : ℤ}
    (hc : ∀ i, cost F (plus f) i ≤ D) (hq : D+K+1 < q)
    (S : Finset V) (thin : Thin (added S F)) :
    let G := added S F
    let g := defect q G
    Bounded q K G (missing G) g ∧ (∀ i, 0 ≤ g i) ∧
      ∀ i, cost G (plus g) i ≤ D+K := by
  intro G g
  have r : Rows q G (missing G) g := build G h.order (added_sym S h.sym) thin
  have decrease (i : V) : g i ≤ f i := by
    have hh : sz (F i) ≤ sz (G i) := sz_mono (added_sub S F i)
    have hg := r.deg i
    have hf := h.deg i
    omega
  have smaller (i : V) : plus g i ≤ plus f i := max_le_max (decrease i) le_rfl
  have cost' (v : V) : cost G (plus g) v ≤ D+K := by
    have sub : G v ⊆ insert v (F v) := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_insert_of_mem hi
      exact mem_insert.mpr (.inl ((on_diagonal S v i).mp hi).1)
    calc
      _ ≤ ∑ i ∈ G v, plus f i := sum_le_sum fun i _ => smaller i
      _ ≤ ∑ i ∈ insert v (F v), plus f i :=
        sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonneg ..)
      _ ≤ _ := by
        have hl : (∑ i ∈ F v, plus f i) ≤ D := hc v
        by_cases hv : v ∈ F v
        · rw [insert_eq_of_mem hv]
          have := h.base
          omega
        rw [sum_insert hv]
        have := (limits h v).1
        omega
  have nn := no_high r hq cost'
  refine ⟨⟨r,h.base,h.big,?_,?_,?_,?_⟩,nn,cost'⟩
  · intro i; have := nn i; omega
  · intro i
    exact (pow_le_pow_left₀ (nn i) (decrease i) 2).trans (h.upper i)
  · exact (sum_le_sum fun i _ => smaller i).trans h.mass
  · have he (i : V) : plus (fun j => -g j) i = 0 :=
      max_eq_right (neg_nonpos.mpr (nn i))
    simp only [he,sum_const_zero]
    omega
theorem prepared (h : Bounded q K F B f) (hq : threshold K ≤ q)
    (ex : Extremal F) (diag : ∀ x, x ∉ F x) (big : ceiling K + K + 1 < q) :
    let T := K+2+2*(ceiling K+K)
    ∃ G : V → Finset V,
      (∀ i j, j ≠ i → (j ∈ G i ↔ j ∈ F i)) ∧
      Bounded q K G (missing G) (defect q G) ∧
      (∀ i, 0 ≤ defect q G i) ∧
      (∀ i, Calm K T G (missing G) (defect q G) i) := by
  intro T
  obtain ⟨S,_,hs,cost⟩ := concentration h hq ex diag
  let A := added S F
  have orig : Thin F := by
    intro i j ne
    have := thin h.toRows ne
    unfold sz at this
    omega
  have sp : Thin A := by
    intro i j ne
    have hh : sz (A i ∩ A j) ≤ 1 := thin hs.toRows ne
    unfold sz at hh
    omega
  have ext (i j : V) (ne : i ≠ j) (no : j ∉ A i) : Walk A i j := by
    obtain ⟨x,hx,y,hy,he⟩ := saturated h.sym orig diag ex ne (fun hj => no (added_sub S F i hj))
    exact ⟨x,added_sub S F i hx,y,added_sub S F j hy,added_sub S F x he⟩
  obtain ⟨U,hu,hw⟩ := max_loops hs.sym sp ext
  obtain ⟨hg,nn,dc⟩ := further hs cost big U hu
  refine ⟨added U A,?_,hg,nn,?_⟩
  · intro i j ne
    simp [A,added,on_diagonal,ne]
  · intro i
    have hk := h.base
    have hp := (limits hs i).2.2.2.1.trans (cost i)
    refine ⟨?_,?_,fun j => small_intersections hg dc hw j i⟩
    · unfold T; omega
    · exact (dc i).trans (by unfold T; omega)
variable {T : ℤ}
theorem pressure (h : Bounded q K F B f) (reg : ∀ x, Calm K T F B f x)
    (v : V) (hv : 0 < f v) :
    q*f v + sz (lows f \ B v) ≤ 2*q+7+46*K*T := by
  have hk := h.base
  have hq := h.big
  have ht := (reg v).big
  have h0 : 0 < q := by omega
  have ht0 : 0 ≤ T := by omega
  have hr (i : V) (_ : i ∈ B v) : sz (B i ∩ B v) ≤ q*plus f i + (1+T) := by
    apply (sz_mono inter_subset_left).trans
    rw [row h.toRows]
    have h1 := (limits h i).2.2.1.trans (reg i).localCost
    linarith only [h1,mul_le_mul_of_nonneg_left
      (show f i ≤ plus f i from le_max_left ..) h0.le]
  have hh := (lower_cube h (reg v) hv).trans (sum_le_sum hr)
  rw [sum_add_distrib,← mul_sum,units] at hh
  have hc : sz (B v)*(1+T) ≤ 4*K*T*q := by
    have ht1 : 1+T ≤ 2*T := by omega
    nlinarith only [mul_le_mul (missing_bounds h v).2 ht1 (by omega)
      (by have := pos (B v); have := (missing_bounds h v).2; omega)]
  have hm : q*f v ≤ (∑ i ∈ B v, plus f i)+46*K*T := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hc,hh]
  have hl := low_card f (univ \ B v)
  have eq : (univ \ B v) ∩ lows f = lows f \ B v := by ext; simp [and_comm]
  rw [eq] at hl
  have hs := h.mass
  rw [split_sum univ (B v),univ_inter] at hs
  omega
theorem at_most_two (h : Bounded q K F B f) (reg : ∀ x, Calm K T F B f x)
    (scale : 10000*K*T ≤ q) (v : V) : f v ≤ 2 := by
  by_contra! hi
  have hk := h.base
  have hq := h.big
  have ht := (reg v).big
  have h1 := pressure h reg v (by omega)
  have h2 := pos (lows f \ B v)
  nlinarith only [h1,h2,scale,show 20 ≤ q by omega,
    mul_le_mul_of_nonneg_left (show 3 ≤ f v by omega) (by omega : 0 ≤ q)]
theorem wide_double (h : Bounded q K F B f) (reg : ∀ x, Calm K T F B f x)
    (scale : 10000*K*T ≤ q) (v : V) (hv : f v = 2) :
    13*q < 10*sz (B v ∩ lows f) := by
  have hk := h.base
  have hq := h.big
  have ht := (reg v).big
  have h0 : 0 < q := by omega
  have h1 := lower_cube h (reg v) (by omega : 0 < f v)
  have h2 := outside h.bs (B v) (lows f)
  have he : sz (∅ : Finset V) ≤ T := by simp [sz]; omega
  have h3 := outside_cost h he (fun i _ => (reg i).localCost) ht v
  rw [hv] at h1
  by_contra! no
  nlinarith only [h1,h2,h3,mul_le_mul_of_nonneg_left scale h0.le,
    pow_le_pow_left₀ (show 0 ≤ 10*sz (B v ∩ lows f) by have := pos (B v ∩ lows f); omega) no 2,
    sq_pos_of_pos h0]
theorem double_inter (h : Bounded q K F B f) (reg : ∀ x, Calm K T F B f x)
    {v w : V} (ne : v ≠ w) (hv : f v = 2) :
    sz (B w ∩ lows f) ≤ (q+2)*bit (B w) v + K + 9 + 2*T + 46*K*T := by
  have hk := h.base
  have hq := h.big
  have ht := (reg v).big
  have hh := pressure h reg v (by omega)
  rw [hv] at hh
  have hu := joint h (Ne.symm ne)
  have hp : 0 ≤ ∑ i ∈ F w, sz (B i ∩ F v) := sum_nonneg (fun _ _ => pos _)
  have hs : B w ∩ lows f ⊆ (B w ∩ B v) ∪ (lows f \ B v) := by
    intro j hj
    obtain ⟨hw,hl⟩ := mem_inter.mp hj
    by_cases h : j ∈ B v
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hl,h⟩)
  have hle := (sz_mono hs).trans (union_size _ _)
  have := (reg w).localCost
  have := (reg v).localCost
  linarith
theorem defects (h : Bounded q K F B f) (reg : ∀ x, Calm K T F B f x)
    (scale : 10000*K*T ≤ q) :
    (∀ v, f v ≤ 2) ∧
    ∀ v, f v = 2 → ∀ w, w ≠ v → 0 < f w → f w = 1 ∧ w ∈ B v := by
  refine ⟨at_most_two h reg scale,?_⟩
  intro v hv w hw hpos
  have hk := h.base
  have hq := h.big
  have ht := (reg w).big
  have hkt : T ≤ K*T := by nlinarith [show 0 ≤ T by omega]
  have hs := double_inter h reg (Ne.symm hw) hv
  have hd : 9*q < 10*sz (B w ∩ lows f) :=
    dense h (reg w) hpos (show sz (∅ : Finset V) ≤ T by simp [sz]; omega)
      (fun x _ => (reg x).localCost) scale
  have hm : v ∈ B w := by
    by_contra no
    rw [bit,if_neg no,mul_zero] at hs
    linarith
  rw [bit,if_pos hm,mul_one] at hs
  refine ⟨?_,(h.bs v w).mp hm⟩
  have := at_most_two h reg scale w
  by_contra no
  have := wide_double h reg scale w (by omega)
  linarith
theorem rigid (h : Bounded q K F B f) (hq : threshold K ≤ q)
    (ex : Extremal F) (diag : ∀ x, x ∉ F x) (big : ceiling K + K + 1 < q)
    (scale : 10000*K*(K+2+2*(ceiling K+K)) ≤ q) :
    ∃ G : V → Finset V,
      (∀ i j, j ≠ i → (j ∈ G i ↔ j ∈ F i)) ∧ Thin G ∧
      (∀ i, 0 ≤ defect q G i ∧ defect q G i ≤ 2) ∧
      (∀ v, defect q G v = 2 → ∀ w, w ≠ v → 0 < defect q G w →
        defect q G w = 1 ∧ Disjoint (G v) (G w)) ∧
      ∀ v, (G v ∩ lows (defect q G)).card ≤ 2 := by
  obtain ⟨G,off,hg,nn,hc⟩ := prepared h hq ex diag big
  obtain ⟨le,crit⟩ := defects hg hc scale
  refine ⟨G,off,?_,fun i => ⟨nn i,le i⟩,?_,?_⟩
  · intro i j ne
    have := thin hg.toRows ne
    unfold sz at this
    omega
  · intro v hv w hw hp
    obtain ⟨h1,h2⟩ := crit v hv w hw hp
    exact ⟨h1,(mem_filter.mp h2).2.2⟩
  · intro v
    have hk := h.base
    have ht := (hc v).big
    have hs := two hg (E := ∅) (by simp [sz]; omega) (fun x _ => hc x) ht scale v
    simpa using hs
end MissingPairs
end

-- Source: https://wiki.lefttosolve.com/api/lemmas/e945641ba0538bd11969 (via LTS Wiki)
section
open SimpleGraph Finset OpenPaths MissingPairs
namespace Narrow
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem extremal (best : G.IsExtremal (cycleGraph 4).Free) :
    MissingPairs.Extremal (fun i => G.neighborFinset i) := by
  classical
  intro U sym diag thin
  let F : SimpleGraph V := {
    Adj := fun i j => j ∈ U i
    symm := ⟨fun i j e => (sym j i).mp e⟩
    loopless := ⟨diag⟩ }
  have free : (cycleGraph 4).Free F := by
    rintro ⟨c⟩
    have ab := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    have bc := c.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
    have cd := c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
    have da := c.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
    have ac : c 0 ≠ c 2 := c.injective.ne (by decide)
    have bd : c 1 ≠ c 3 := c.injective.ne (by decide)
    exact bd (card_le_one.mp (thin _ _ ac) (c 1) (mem_inter.mpr ⟨ab,bc.symm⟩)
      (c 3) (mem_inter.mpr ⟨da.symm,cd⟩))
  have comp := best.2 free
  have eq (v : V) : U v = F.neighborFinset v := by
    ext x
    rw [mem_neighborFinset]
  simp only [sz,eq,card_neighborFinset_eq_degree,← Nat.cast_sum,
    F.sum_degrees_eq_twice_card_edges,G.sum_degrees_eq_twice_card_edges]
  exact_mod_cast Nat.mul_le_mul_left 2 comp
theorem lower_from_power {q d : ℕ} (hq : 10^726 ≤ q)
    (h : d^15 ≤ 10^126*q^14) : 10^40*d ≤ q := by
  have u : (10^40*d)^15 ≤ q^15 := by
    calc
      _ = 10^600*d^15 := by rw [mul_pow,← pow_mul]
      _ ≤ 10^600*(10^126*q^14) := Nat.mul_le_mul_left _ h
      _ = 10^726*q^14 := by rw [← mul_assoc,← pow_add]
      _ ≤ q*q^14 := Nat.mul_le_mul_right _ hq
      _ = _ := by rw [mul_comm,← pow_succ]
  exact le_of_not_gt fun t => (Nat.pow_lt_pow_left t (by decide : 15 ≠ 0)).not_ge u
theorem large_order {q n : ℕ} (hn : 7 ≤ n) (hq : 10^n ≤ q) : 2000000 ≤ q := by
  have u := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hn
  exact le_trans (by decide : 2000000 ≤ 10^7) (le_trans u hq)
theorem graph_bound {q : ℕ} (hq : 10^726 ≤ q) (he : Even q)
    (hn : Fintype.card V = q^2+q+2) (hf : (cycleGraph 4).Free G)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) (hr : TwoRoutes G)
    (power : ∀ x, (q+1-G.degree x)^15 ≤ 10^126*q^14) (x : V) :
    q+1-G.degree x < 10^40 := by
  have big := large_order (by decide : 7 ≤ 726) hq
  obtain ⟨_,maxD,sparse,budget,paths⟩ := Merger.inputs G big he hn hf hedge hr
  rw [← card_neighborFinset_eq_degree]
  refine bounded (fun i => G.neighborFinset i) q ?_ ?_ hn maxD sparse budget ?_ paths ?_ x
  · intro i j
    simp only [mem_neighborFinset,adj_comm]
  · simp
  · intro i j ne
    rw [Merger.gaps_eq]
    exact Merger.linear G big he hn hf hedge i j ne
  · intro i
    rw [card_neighborFinset_eq_degree]
    exact lower_from_power hq (power i)
theorem controlled {q : ℕ} (hq : 10^726 ≤ q) (he : Even q)
    (hn : Fintype.card V = q^2+q+2) (hf : (cycleGraph 4).Free G)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) (hr : TwoRoutes G)
    (power : ∀ x, (q+1-G.degree x)^15 ≤ 10^126*q^14) :
    Bounded (q:ℤ) (10^80) (fun i => G.neighborFinset i) (missing (fun i => G.neighborFinset i))
      (defect q (fun i => G.neighborFinset i)) := by
  have big := large_order (by decide : 7 ≤ 726) hq
  obtain ⟨_,maxD,high,mass⟩ := CriticalDegrees.uniform G q (by omega) he hn hf hedge
  have bnd := graph_bound G hq he hn hf hedge hr power
  have cap := (Merger.inputs G big he hn hf hedge hr).2.2.1
  have deg (x : V) : defect q (fun i => G.neighborFinset i) x = (q:ℤ)+1-G.degree x := by
    simp [defect,sz]
  have order : (Fintype.card V:ℤ) = (q:ℤ)^2+q+2 := by exact_mod_cast hn
  have sym (i j : V) : i ∈ G.neighborFinset j ↔ j ∈ G.neighborFinset i := by
    simp only [mem_neighborFinset,adj_comm]
  refine ⟨MissingPairs.build _ order sym cap, by decide,?_,?_,?_,?_,?_⟩
  · have a (n : ℕ) (hn : 80 ≤ n) (b : 10^n ≤ q) : (10:ℤ)^80 ≤ q := by
      exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hn).trans b)
    exact a 726 (by decide) hq
  · intro x
    rw [deg]
    have := maxD x
    omega
  · intro x
    rw [deg]
    have a := maxD x
    have b := bnd x
    have h : |(q:ℤ)+1-G.degree x| ≤ 10^40 := abs_le.mpr (by constructor <;> omega)
    have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,← pow_mul] at sq
    exact sq
  · have eq (x : V) : plus (defect q (fun i => G.neighborFinset i)) x = ((q+1-G.degree x : ℕ):ℤ) := by
      rw [plus,deg]
      omega
    simp only [eq,← Nat.cast_sum]
    exact_mod_cast mass
  · have eq (x : V) : plus (fun i => -defect q (fun j => G.neighborFinset j) i) x =
        if q+1 < G.degree x then (1:ℤ) else 0 := by
      change max (-defect q (fun i => G.neighborFinset i) x) 0 = _
      rw [deg]
      have := maxD x
      split <;> omega
    simp only [eq,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast high
end Narrow
namespace Narrow
open Finset SimpleGraph MissingPairs OpenPaths
variable {V : Type} [Fintype V] [DecidableEq V]
theorem rows (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 10^726 ≤ q) (he : Even q) (hn : Fintype.card V = q^2+q+2)
    (best : G.IsExtremal (cycleGraph 4).Free)
    (hedge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card) (hr : TwoRoutes G)
    (power : ∀ x, (q+1-G.degree x)^15 ≤ 10^126*q^14)
    (scale : threshold (10^80) ≤ (q:ℤ))
    (big : ceiling (10^80) + (10:ℤ)^80 + 1 < (q:ℤ)) :
    let K := (10:ℤ)^80
    let T := K+2+2*(ceiling K+K)
    ∃ F : V → Finset V,
      (∀ i j, j ≠ i → (j ∈ F i ↔ G.Adj i j)) ∧
      Bounded q K F (missing F) (defect q F) ∧
      (∀ i, 0 ≤ defect q F i) ∧
      (∀ i, Calm K T F (missing F) (defect q F) i) ∧
      (∑ i, defect q F i) + sz (univ.filter fun i => i ∈ F i) ≤ 2*(q:ℤ)-4 := by
  intro K T
  have h := controlled G hq he hn best.1 hedge hr power
  have ex := extremal G best
  obtain ⟨F,off,hg,nn,calm⟩ := prepared h scale ex (by simp) big
  refine ⟨F,fun i j ne => (off i j ne).trans (G.mem_neighborFinset i j),hg,nn,calm,?_⟩
  have count (i : V) : sz (F i) = G.degree i + (if i ∈ F i then (1:ℤ) else 0) := by
    have eq : (F i).erase i = G.neighborFinset i := by
      ext j
      by_cases e : j = i
      · subst j
        simp
      simp [e,off i j e]
    rw [← G.card_neighborFinset_eq_degree,← eq]
    unfold sz
    split
    · rename_i hx
      have t := card_erase_add_one hx
      omega
    · rename_i hx
      rw [erase_eq_of_notMem hx,add_zero]
  have total (i : V) :
      defect q F i + (if i ∈ F i then (1:ℤ) else 0) + G.degree i = q+1 := by
    rw [defect,count]
    ring
  have s := sum_congr (s₁ := univ) rfl (fun i _ => total i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,hn,nsmul_eq_mul] at s
  have bound : (q:ℤ)*(q+1)^2+6 ≤ 2*(G.edgeFinset.card:ℤ) := by exact_mod_cast hedge
  unfold sz
  push_cast at s
  linarith only [bound,s]
end Narrow
end

-- Source: https://wiki.lefttosolve.com/api/lemmas/d576e9002e1a5b950722 (via LTS Wiki)
section
namespace Matched
open Matrix Finset
variable {V : Type} [Fintype V] [DecidableEq V]
theorem missing_square (A B J : Matrix V V (ZMod 3)) (bb : B*B=1)
    (aa : A*A=1+J-B) (aj : A*J=J*A) (jb : J*B=J) :
    ∃ D : Matrix V V (ZMod 3), D*D=B := by
  have comm : B*A=A*B := by
    have e : B = 1+J-A*A := by rw [aa]; abel
    rw [e,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,aj,mul_assoc]
  let U := 1+B
  let W := 1-B
  have uu : U*U=U+U := by
    unfold U
    rw [add_mul,one_mul,mul_add,mul_one,bb]
    abel
  have ww : W*W=W+W := by
    unfold W
    rw [sub_mul,one_mul,mul_sub,mul_one,bb]
    abel
  have uw : U*W=0 := by
    unfold U W
    rw [add_mul,one_mul,mul_sub,mul_one,bb]
    abel
  have wu : W*U=0 := by
    unfold U W
    rw [sub_mul,one_mul,mul_add,mul_one,bb]
    abel
  have ua : U*A=A*U := by unfold U; rw [add_mul,mul_add,one_mul,mul_one,comm]
  have wa : W*A=A*W := by unfold W; rw [sub_mul,mul_sub,one_mul,mul_one,comm]
  have aw : (A*A)*W = W+W := by
    have jw : J*W=0 := by unfold W; rw [mul_sub,mul_one,jb,sub_self]
    rw [aa,show (1+J-B) = W+J by unfold W; abel,add_mul,ww,jw,add_zero]
  have zero (M : Matrix V V (ZMod 3)) : M+M+M=0 := by
    ext i j
    simp only [Matrix.add_apply,Matrix.zero_apply]
    generalize M i j = z
    fin_cases z <;> decide
  have d1 : U*(A*W)=0 := by rw [← mul_assoc,ua,mul_assoc,uw,mul_zero]
  have d2 : A*W*U=0 := by rw [mul_assoc,wu,mul_zero]
  have d3 : A*W*(A*W)=W := by
    calc
      _ = A*(W*A)*W := by simp only [mul_assoc]
      _ = (A*A)*(W*W) := by rw [wa]; simp only [mul_assoc]
      _ = W := by rw [ww,mul_add,aw,← add_assoc,zero,zero_add]
  refine ⟨U+A*W,?_⟩
  rw [add_mul,mul_add,uu,d1,add_zero,mul_add,d2,d3,zero_add]
  have t := zero (1 : Matrix V V (ZMod 3))
  unfold U W
  calc
    _ = (1+1+1)+B := by abel
    _ = B := by rw [t,zero_add]
theorem no_root (p : Equiv.Perm V) (p2 : p^2=1) (free : ∀ x, p x ≠ x)
    (odd : Odd (Fintype.card V/2))
    (D : Matrix V V (ZMod 3)) (e : D*D=p.permMatrix (ZMod 3)) : False := by
  have no : IsEmpty (Function.fixedPoints p) := ⟨fun x => free x x.property⟩
  have sign : Equiv.Perm.sign p = -1 := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one p2,
      (show Fintype.card (Function.fixedPoints p) = 0 from Fintype.card_eq_zero),Nat.sub_zero]
    exact odd.neg_one_pow
  have a := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_permutation,sign] at a
  have h : D.det * D.det = -1 := by simpa using a
  generalize D.det = z at h
  fin_cases z <;> revert h <;> decide
end Matched
namespace Matched
open Finset Matrix MissingPairs
variable {V : Type} [Fintype V] [DecidableEq V]
    {F B : V → Finset V} {q : ℤ} {f : V → ℤ}
theorem pairing (h : Rows q F B f) (full : ∀ x, f x = 0) :
    ∃ σ : Equiv.Perm V, σ^2=1 ∧ (∀ x, σ x ≠ x) ∧ ∀ x, B x = {σ x} := by
  have single (x : V) : ∃ y, B x = {y} := by
    apply card_eq_one.mp
    have b := row h x
    simp [full,cost,sz] at b
    omega
  choose p hp using single
  have inv (x : V) : p (p x) = x := by
    have m := (h.bs (p x) x).mp (show p x ∈ B x by rw [hp]; simp)
    simpa [hp,eq_comm] using m
  have free (x : V) : p x ≠ x := by
    intro e
    exact h.diag x (by rw [hp,e]; simp)
  let σ : Equiv.Perm V := ⟨p,p,inv,inv⟩
  refine ⟨σ,?_,free,hp⟩
  ext x
  exact inv x
theorem no_full (h : Rows q F B f) (h4 : 4 ∣ q) (h3 : (q : ZMod 3) = 1)
    (full : ∀ x, f x = 0) : False := by
  obtain ⟨σ,sq,free,hs⟩ := pairing h full
  have odd : Odd (Fintype.card V/2) := by
    obtain ⟨k,hk⟩ := h4
    have eq : (Fintype.card V:ℤ) = 4*(4*k^2+k)+2 := by rw [h.order,hk]; ring
    rw [Nat.odd_iff]
    omega
  let A : Matrix V V (ZMod 3) := of fun i j => if j ∈ F i then 1 else 0
  let J : Matrix V V (ZMod 3) := of fun _ _ => 1
  let P := σ.permMatrix (ZMod 3)
  have pa (i j : V) : P i j = if j ∈ B i then 1 else 0 := by
    simp [P,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,hs,eq_comm]
  have invol : P*P=1 := by
    rw [pow_two] at sq
    unfold P
    rw [← Matrix.permMatrix_mul, sq, Matrix.permMatrix_one]
  have atx (i j : V) : A i j = A j i := by simp only [A,of_apply,h.sym i j]
  have aj : A*J=J*A := by
    ext i j
    simp only [Matrix.mul_apply,J,of_apply,one_mul,mul_one,fun k => atx k j]
    have ct (x : V) : (∑ z, A x z) = (q : ZMod 3)+1 := by
      have d := congrArg (fun u : ℤ => (u:ZMod 3)) (h.deg x)
      simp only [full,sub_zero,sz,Int.cast_natCast,Int.cast_add,Int.cast_one] at d
      simp [A,d]
    rw [ct,ct]
  have jp : J*P=J := by
    ext i j
    simp only [Matrix.mul_apply,J,of_apply,one_mul,pa,fun k => h.bs j k]
    simp [hs]
  have aa : A*A=1+J-P := by
    ext i j
    have ent (k : V) : A i k*A k j = if k ∈ F i ∩ F j then 1 else 0 := by
      rw [atx k j]
      by_cases e : k ∈ F i <;> by_cases u : k ∈ F j <;> simp [A,e,u]
    have g := congrArg (fun u : ℤ => (u:ZMod 3)) (h.gram i j)
    simp only [full,sub_zero,sz,bit] at g
    push_cast at g
    rw [Matrix.mul_apply]
    simp only [ent,← Finset.sum_filter]
    rw [show univ.filter (fun k => k ∈ F i ∩ F j) = F i ∩ F j by ext; simp]
    rw [sum_const,nsmul_eq_mul,mul_one,Matrix.sub_apply,Matrix.add_apply,pa]
    simp only [J,of_apply,Matrix.one_apply]
    by_cases t : i = j <;> by_cases b : j ∈ B i <;> simpa [t,b,h3,add_comm] using g
  obtain ⟨D,e⟩ := missing_square A P J invol aa aj jp
  exact no_root σ sq free odd D e
end Matched
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/de7666d698a9431bfdeb (via LTS Wiki)
open Finset
namespace CycleTrace
variable {s : ℕ} [NeZero s]
abbrev Block (s : ℕ) := ZMod s → ZMod s → ℤ
def Binary (D : Block s) : Prop := ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1
def Commutes (D : Block s) : Prop :=
  ∀ i j, D (i - 1) j + D (i + 1) j = D i (j - 1) + D i (j + 1)
def edge (D : Block s) (i : ZMod s) : ℤ := D i (i + 1)
def Mixed (D : Block s) : Prop := ∃ i j, edge D i ≠ edge D j
def offset (D : Block s) (k : ℕ) (i : ZMod s) : ℤ :=
  D i (i + 2 * (k : ZMod s) + 1)
def row (D : Block s) : ℤ := ∑ j, D 0 j
def altRow (D : Block s) : ℤ :=
  if Even s then ∑ j, D 0 j * (-1 : ℤ) ^ j.val else 0
def transitions (D : Block s) : ℤ :=
  ∑ i, if edge D (i - 1) = edge D i then (0 : ℤ) else 1
private lemma shift_sum (f : ZMod s → ℤ) :
    ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod s)) f
private lemma unshift_sum (f : ZMod s → ℤ) :
    ∑ i, f (i - 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod s)) f
private lemma shift_constant (f : ZMod s → ℤ)
    (h : ∀ i, f (i + 1) = f i) (i : ZMod s) : f i = f 0 := by
  have aux : ∀ k : ℕ, f (k : ZMod s) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h, ih]
  simpa only [ZMod.natCast_zmod_val] using aux i.val
omit [NeZero s] in
lemma offset_step {D : Block s} (hc : Commutes D) (k : ℕ) (i : ZMod s) :
    offset D (k+1) i + offset D k (i+2) =
      offset D k (i+1) + offset D (k+1) (i+1) := by
  unfold offset
  convert hc (i+1) (i + 2 * (k : ZMod s) + 3) using 3 <;> push_cast <;> ring
theorem odd_offsets {D : Block s} (hb : Binary D) (hc : Commutes D) (hm : Mixed D)
    (k : ℕ) (i : ZMod s) : offset D k i = edge D (i + k) := by
  induction k generalizing i with
  | zero => simp [offset, edge]
  | succ k ih =>
    let t : ZMod s := (k : ZMod s) + 1
    let f (j : ZMod s) := offset D (k+1) j - edge D (j + t)
    have h : ∀ j, f (j+1) = f j := by
      intro j
      have hh := offset_step hc k j
      rw [ih, ih, show j + 2 + (k : ZMod s) = j + 1 + t by dsimp [t]; ring,
        show j + 1 + (k : ZMod s) = j + t by dsimp [t]; ring] at hh
      dsimp only [f]
      omega
    have bound : ∀ j, 0 ≤ edge D j + f 0 ∧ edge D j + f 0 ≤ 1 := by
      intro j
      rw [← shift_constant f h (j-t)]
      dsimp only [f]
      rw [sub_add_cancel, add_sub_cancel]
      exact hb _ _
    obtain ⟨x, y, hxy⟩ := hm
    have fx := bound x
    have fy := bound y
    have hx : 0 ≤ edge D x ∧ edge D x ≤ 1 := hb _ _
    have hy : 0 ≤ edge D y ∧ edge D y ≤ 1 := hb _ _
    have hz : f 0 = 0 := by omega
    have hi := (shift_constant f h i).trans hz
    rw [Nat.cast_succ]
    exact sub_eq_zero.mp hi
private lemma cycle_sum (f : ZMod s → ℤ) :
    ∑ j, f j = ∑ j ∈ range s, f j := by
  refine sum_bij' (fun (i : ZMod s) _ => i.val) (fun (j : ℕ) _ => (j : ZMod s)) ?_ ?_ ?_ ?_ ?_
  · exact fun i _ => mem_range.mpr (ZMod.val_lt i)
  · exact fun _ _ => mem_univ _
  · exact fun i _ => ZMod.natCast_zmod_val i
  · exact fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h)
  · exact fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm
omit [NeZero s] in
private lemma sign_cast (hs : Even s) (k : ℕ) :
    (-1 : ℤ) ^ (k : ZMod s).val = (-1 : ℤ) ^ k := by
  rw [ZMod.val_natCast]
  calc
    _ = (-1 : ℤ) ^ (k % s + s * (k / s)) := by
      rw [pow_add, pow_mul, hs.neg_one_pow, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]
private lemma pair_sum (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range (2*k), f i = ∑ i ∈ range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring
private lemma alternating_sum (f : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range (2*k), f i) - (∑ i ∈ range (2*k), f i * (-1 : ℤ)^i) =
      2 * ∑ i ∈ range k, f (2*i+1) := by
  rw [pair_sum, pair_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ, pow_mul]
  norm_num
  ring
theorem offset_sum_even (D : Block s) (hs : Even s) :
    ∑ j, D 0 (2*j+1) = row D - altRow D := by
  obtain ⟨k, hk⟩ : ∃ k, s = 2*k := by
    obtain ⟨k, hk⟩ := hs
    exact ⟨k, by omega⟩
  have cycle : 2 * (k : ZMod s) = 0 := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← hk, ZMod.natCast_self]
  unfold row altRow
  rw [if_pos hs, cycle_sum, cycle_sum, cycle_sum]
  simp_rw [sign_cast hs]
  let f (j : ℕ) := D 0 (j : ZMod s)
  have mass : (∑ j ∈ range s, f j) - (∑ j ∈ range s, f j * (-1 : ℤ)^j) =
      2 * ∑ i ∈ range k, f (2*i+1) := by
    rw [hk]
    exact alternating_sum f k
  rw [mass, show range s = range (k+k) by rw [hk, two_mul], sum_range_add, two_mul]
  dsimp only [f]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, cycle,
    zero_add]
theorem offset_sum_odd (D : Block s) (hs : ¬ Even s) :
    ∑ j, D 0 (2*j+1) = row D := by
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hs
  let t : ZMod s := (k : ZMod s) + 1
  have ht : 2*t = 1 := by
    have hh : ((2*k+1 : ℕ) : ZMod s) = 0 := by rw [← hk, ZMod.natCast_self]
    push_cast at hh
    dsimp [t]
    calc
      _ = (2 * (k : ZMod s) + 1) + 1 := by ring
      _ = 1 := by rw [hh, zero_add]
  unfold row
  refine sum_bij' (fun i _ => 2*i+1) (fun j _ => t*(j-1)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => mem_univ _
  · intro i _
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm t, ht, one_mul]
  · intro j _
    rw [← mul_assoc, ht, one_mul, sub_add_cancel]
  · exact fun _ _ => rfl
theorem offset_sum (D : Block s) :
    ∑ j, D 0 (2*j+1) = row D - altRow D := by
  by_cases hs : Even s
  · exact offset_sum_even D hs
  · rw [offset_sum_odd D hs, altRow, if_neg hs, sub_zero]
theorem edge_sum {D : Block s} (hb : Binary D) (hc : Commutes D) (hm : Mixed D) :
    ∑ i, edge D i = row D - altRow D := by
  rw [← offset_sum]
  apply sum_congr rfl
  intro i _
  simpa only [offset, ZMod.natCast_zmod_val, zero_add] using
    (odd_offsets hb hc hm i.val 0).symm
theorem transition_bound {D : Block s} (hb : Binary D) (hc : Commutes D) :
    transitions D ≤ 2 * (row D - altRow D) := by
  unfold transitions
  by_cases hm : Mixed D
  · rw [← edge_sum hb hc hm]
    calc
      _ ≤ ∑ i, (edge D (i-1) + edge D i) := by
        apply sum_le_sum
        intro i _
        have hp : 0 ≤ edge D (i-1) := (hb _ _).1
        have hi : 0 ≤ edge D i := (hb _ _).1
        split <;> omega
      _ = _ := by rw [sum_add_distrib, unshift_sum, two_mul]
  · have h : ∀ i, edge D (i-1) = edge D i := fun i =>
      by_contra fun hi => hm ⟨i-1,i,hi⟩
    simp only [h, if_true, sum_const_zero]
    rw [← offset_sum]
    exact mul_nonneg (by decide) (sum_nonneg (fun _ _ => (hb _ _).1))
lemma harmonic_constant (f : ZMod s → ℤ)
    (h : ∀ i, f (i-1) + f (i+1) = 2 * f i) (i : ZMod s) : f i = f 0 := by
  let δ (j : ZMod s) := f (j+1) - f j
  have hd : ∀ j, δ (j+1) = δ j := by
    intro j
    have hj := h (j+1)
    rw [add_sub_cancel_right] at hj
    dsimp only [δ]
    omega
  have hz : (s : ℤ) * δ 0 = 0 := by
    calc
      _ = ∑ _i : ZMod s, δ 0 := by simp [ZMod.card]
      _ = ∑ j, δ j := sum_congr rfl (fun j _ => (shift_constant δ hd j).symm)
      _ = 0 := by
        unfold δ
        rw [sum_sub_distrib, shift_sum, sub_self]
  have hzero : δ 0 = 0 :=
    (mul_eq_zero.mp hz).resolve_left (Int.ofNat_ne_zero.mpr (NeZero.ne s))
  exact shift_constant f (fun j =>
    sub_eq_zero.mp ((shift_constant δ hd j).trans hzero)) i
section Modes
def mode (t : ℤ) (i : ZMod s) : ℤ := if t^s = 1 then t^i.val else 0
omit [NeZero s] in
@[simp] lemma mode_one (i : ZMod s) : mode 1 i = 1 := by simp [mode]
omit [NeZero s] in
lemma mode_even (h : Even s) (i : ZMod s) : mode (-1) i = (-1 : ℤ)^i.val := by
  simp only [mode, h.neg_one_pow, if_true]
omit [NeZero s] in
lemma mode_odd (h : ¬ Even s) (i : ZMod s) : mode (-1) i = 0 := by
  have hp : (-1 : ℤ)^s = -1 := (Nat.not_even_iff_odd.mp h).neg_one_pow
  simp [mode, hp]
lemma mode_next (t : ℤ) (i : ZMod s) : mode t (i+1) = t * mode t i := by
  by_cases ht : t^s = 1
  · have h : ∀ k : ℕ, mode t (k : ZMod s) = t^k := by
      intro k
      rw [mode, if_pos ht, ZMod.val_natCast]
      calc
        _ = t^(k%s + s*(k/s)) := by rw [pow_add, pow_mul, ht, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add_one, h, h, pow_succ, mul_comm]
  · simp [mode, ht]
lemma mode_prev {t : ℤ} (ht : t=1 ∨ t = -1) (i : ZMod s) :
    mode t (i-1) = t * mode t i := by
  have h := mode_next t (i-1)
  rw [sub_add_cancel] at h
  rcases ht with rfl | rfl <;> omega
lemma mode_sum : (∑ i : ZMod s, mode (-1) i) = 0 := by
  have h := shift_sum (s := s) (mode (-1))
  simp only [mode_next, neg_one_mul, sum_neg_distrib] at h
  omega
private lemma signed_harmonic (g : ZMod s → ℤ) {t : ℤ} (ht : t=1 ∨ t = -1)
    (hg : ∀ i, g (i-1) + g (i+1) = 2*(t*g i)) (j : ZMod s) :
    g j = mode t j * g 0 := by
  have step : ∀ i, g (i-2) + g (i+2) = 2 * g i := by
    intro i
    have h0 := hg i
    have hm := hg (i-1)
    have hp := hg (i+1)
    rw [sub_add_cancel, show i-1-1=i-2 by ring] at hm
    rw [add_sub_cancel_right, show i+1+1=i+2 by ring] at hp
    rcases ht with rfl | rfl <;> omega
  have first : ∀ i, g (i+1) = t*g i := by
    intro i
    have h : ∀ k, g (i+2*(k-1)) + g (i+2*(k+1)) = 2*g (i+2*k) := by
      intro k
      convert step (i+2*k) using 3 <;> ring
    have h2 := harmonic_constant (fun k => g (i+2*k)) h 1
    simp only [mul_one, mul_zero, add_zero] at h2
    have hp := hg (i+1)
    rw [add_sub_cancel_right, show i+1+1=i+2 by ring, h2] at hp
    rcases ht with rfl | rfl <;> omega
  have aux : ∀ k : ℕ, g (k : ZMod s) = t^k * g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, first, ih, pow_succ]
      ring
  have base := aux j.val
  rw [ZMod.natCast_zmod_val] at base
  rw [base, mode]
  split
  · rfl
  · rename_i hn
    have h := aux s
    rw [ZMod.natCast_self] at h
    have h0 : g 0 = 0 := by
      by_contra hne
      exact hn (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))
    rw [h0, mul_zero, mul_zero]
end Modes
lemma weighted_rows {r : ℕ} [NeZero r] (A : ZMod s → ZMod r → ℤ)
    (hc : ∀ x y, A (x-1) y + A (x+1) y = A x (y-1) + A x (y+1))
    {t : ℤ} (ht : t=1 ∨ t = -1) (i : ZMod s) :
    (∑ j, A i j * mode t j) = mode t i * ∑ j, A 0 j * mode t j := by
  apply signed_harmonic (fun x => ∑ j, A x j * mode t j) ht _ i
  intro x
  have left : ∑ k, A x (k-1) * mode t k = t * ∑ j, A x j * mode t j := by
    rw [← shift_sum (fun k => A x (k-1) * mode t k), mul_sum]
    apply sum_congr rfl
    intro k _
    rw [add_sub_cancel_right, mode_next]
    ring
  have right : ∑ k, A x (k+1) * mode t k = t * ∑ j, A x j * mode t j := by
    rw [← unshift_sum (fun k => A x (k+1) * mode t k), mul_sum]
    apply sum_congr rfl
    intro k _
    rw [sub_add_cancel, mode_prev ht]
    ring
  rw [two_mul, ← congrArg₂ (· + ·) left right]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← add_mul, hc, add_mul]
theorem row_constant {D : Block s} (hc : Commutes D) (i : ZMod s) :
    ∑ j, D i j = row D := by
  simpa [row] using weighted_rows D hc (t := 1) (Or.inl rfl) i
theorem alternating_eigenvector {D : Block s} (hc : Commutes D)
    (hs : Even s) (i : ZMod s) :
    ∑ j, D i j * (-1 : ℤ)^j.val = (-1 : ℤ)^i.val * altRow D := by
  simpa [altRow, hs, mode_even hs] using weighted_rows D hc (t := -1) (Or.inr rfl) i
section Matrix
variable {V : Type*}
lemma symmetric_sum_parity (f : V → V → ℤ) (hs : ∀ x y, f x y = f y x) (T : Finset V) :
    (∑ i ∈ T, ∑ j ∈ T, f i j) % 2 = (∑ i ∈ T, f i i) % 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    simp only [sum_insert hx, sum_add_distrib]
    have same : ∑ i ∈ T, f i x = ∑ i ∈ T, f x i :=
      sum_congr rfl (fun i _ => hs i x)
    rw [same]
    omega
variable [Fintype V]
def square (C : V → V → ℤ) (x y : V) := ∑ z, C x z * C z y
def cube (C : V → V → ℤ) (x y : V) := ∑ z, C x z * square C z y
def loopMass (C : V → V → ℤ) (x : V) := ∑ z, C x z * C z z
private lemma square_flip {W : Type*} [Fintype W] {B : W → W → ℤ}
    (hs : ∀ x y, B x y = B y x) (x y : W) : square B x y = square B y x := by
  apply sum_congr rfl
  intro z _
  rw [hs x z, hs z y, mul_comm]
lemma cube_symmetric (C : V → V → ℤ) (hs : ∀ x y, C x y = C y x) (x y : V) :
    cube C x y = cube C y x := by
  unfold cube square
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hs x j, hs j i, hs i y]
  ring
lemma cube_parity (C : V → V → ℤ)
    (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1) (hs : ∀ x y, C x y = C y x) (x : V) :
    cube C x x % 2 = loopMass C x % 2 := by
  let f (i j : V) := C x i * (C i j * C j x)
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    dsimp only [f]
    rw [hs x i, hs i j, hs j x]
    ring
  have hd : ∀ i, f i i = C x i * C i i := by
    intro i
    dsimp only [f]
    rw [hs i x]
    have h : C x i = 0 ∨ C x i = 1 := by have := hb x i; omega
    rcases h with h | h <;> simp [h]
  unfold cube square loopMass
  simp only [mul_sum]
  simpa only [hd] using symmetric_sum_parity f hf univ
lemma total_loop_mass (C : V → V → ℤ) (d : ℤ)
    (hs : ∀ x y, C x y = C y x) (hr : ∀ x, ∑ y, C x y = d) :
    ∑ x, loopMass C x = d * ∑ x, C x x := by
  unfold loopMass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul, ← hr y]
  exact congrArg (fun a => a * C y y) (sum_congr rfl (fun x _ => hs x y))
end Matrix
end CycleTrace
-- Source: https://wiki.lefttosolve.com/api/lemmas/9a99ae40c5130dd2d0cc (via LTS Wiki)
namespace CycleTrace
section Cycles
variable {ι : Type*} {n : ι → ℕ}
abbrev Vertex (n : ι → ℕ) := Σ i, ZMod (n i)
def prev (v : Vertex n) : Vertex n := ⟨v.1, v.2 - 1⟩
def next (v : Vertex n) : Vertex n := ⟨v.1, v.2 + 1⟩
def block (C : Vertex n → Vertex n → ℤ) (i : ι) : Block (n i) :=
  fun x y => C ⟨i,x⟩ ⟨i,y⟩
variable [Fintype ι] [∀ i, NeZero (n i)]
theorem total_transitions (D : ∀ i, Block (n i)) (q : ℤ)
    (hb : ∀ i, Binary (D i)) (hc : ∀ i, Commutes (D i))
    (hr : ∑ i, row (D i) = q + 1) (ha : ∑ i, altRow (D i) = 0) :
    ∑ i, transitions (D i) ≤ 2 * (q+1) := by
  calc
    _ ≤ ∑ i, 2 * (row (D i) - altRow (D i)) :=
      sum_le_sum (fun i _ => transition_bound (hb i) (hc i))
    _ = 2 * (q+1) := by rw [← mul_sum, sum_sub_distrib, hr, ha, sub_zero]
variable [DecidableEq ι]
def Residual (C : Vertex n → Vertex n → ℤ) (q : ℤ) : Prop :=
  ∀ x y, square C x y = (if x = y then q else 0) + 1 -
    ((if x = prev y then 1 else 0) + (if x = next y then 1 else 0))
variable {C : Vertex n → Vertex n → ℤ} {q : ℤ}
lemma cube_formula (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (x y : Vertex n) :
    cube C x y = q * C x y + (q+1) - (C x (prev y) + C x (next y)) := by
  unfold cube
  unfold Residual at hres
  simp only [hres, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_add_distrib]
  simp [hr, mul_comm]
private lemma entry_commutes (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (x y : Vertex n) :
    C (prev x) y + C (next x) y = C x (prev y) + C x (next y) := by
  have h := cube_symmetric C hs x y
  rw [cube_formula hres hr, cube_formula hres hr, hs y x, hs y (prev x), hs y (next x)] at h
  omega
lemma block_commutes (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (i : ι) : Commutes (block C i) :=
  fun j k => entry_commutes hres hr hs ⟨i,j⟩ ⟨i,k⟩
lemma vertex_cover (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (hq : Even q) (x : Vertex n) :
    1 ≤ loopMass C x + (if C (prev x) x = C x (next x) then (0 : ℤ) else 1) := by
  have hp : 0 ≤ loopMass C x :=
    sum_nonneg (fun i _ => mul_nonneg (hb _ _).1 (hb _ _).1)
  split
  · rename_i he
    have h := cube_parity C hb hs x
    rw [cube_formula hres hr, hs x (prev x), he] at h
    obtain ⟨k, hk⟩ := hq
    rw [hk, add_mul] at h
    omega
  · omega
theorem residual_count (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1) (hq : Even q)
    (ht : ∑ i, row (block C i) = q+1) (ha : ∑ i, altRow (block C i) = 0) :
    (Fintype.card (Vertex n) : ℤ) ≤ (q+1) * ((∑ x, C x x) + 2) := by
  let changes (x : Vertex n) : ℤ := if C (prev x) x = C x (next x) then 0 else 1
  have ht' : (∑ x, changes x) = ∑ i, transitions (block C i) := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [changes, prev, next, edge, block, sub_add_cancel]
    split
    · exact if_pos (by assumption)
    · exact if_neg (by assumption)
  have bound := total_transitions (block C) q (fun _ _ _ => hb _ _)
    (block_commutes hres hr hs) ht ha
  calc
    _ = ∑ _x : Vertex n, (1 : ℤ) := by simp
    _ ≤ ∑ x, (loopMass C x + changes x) :=
      sum_le_sum (fun x _ => vertex_cover hres hr hs hb hq x)
    _ = (q+1) * (∑ x, C x x) + ∑ i, transitions (block C i) := by
      rw [sum_add_distrib, ht', total_loop_mass C _ hs hr]
    _ ≤ _ := by rw [mul_add (q+1), mul_comm (q+1) 2]; exact add_le_add_right bound _
end Cycles
theorem trace_lower_bound {q ℓ : ℤ} (hq : 0 ≤ q)
    (h : q^2 + q + 3 ≤ (q+1) * (ℓ+2)) : q-1 ≤ ℓ := by
  by_contra! ht
  have hh : ℓ+2 ≤ q := by omega
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ q+1 by omega)
  linarith
theorem excess_bound {q a ℓ : ℤ} (hq : 0 ≤ q)
    (h : q^2 + q + 3 ≤ (q+1) * (ℓ+2)) (hl : ℓ = q+3-2*a) : a ≤ 2 := by
  have := trace_lower_bound hq h
  omega
theorem residual_excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} [∀ i, NeZero (n i)] {C : Vertex n → Vertex n → ℤ}
    {q a : ℤ} (hq : 0 ≤ q) (he : Even q)
    (horder : (Fintype.card (Vertex n) : ℤ) = q^2 + q + 3)
    (hloops : ∑ x, C x x = q+3-2*a)
    (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (ht : ∑ i, row (block C i) = q+1) (ha : ∑ i, altRow (block C i) = 0) :
    a ≤ 2 := by
  have h := residual_count hres hr hs hb he ht ha
  rw [horder] at h
  exact excess_bound hq h hloops
section Quotients
variable {ι : Type*} {n : ι → ℕ} [Fintype ι] [∀ i, NeZero (n i)]
def slice (C : Vertex n → Vertex n → ℤ) (t : ℤ) (j : ι) (x : Vertex n) : ℤ :=
  ∑ k, C x ⟨j,k⟩ * mode t k
def quotient (C : Vertex n → Vertex n → ℤ) (t : ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => slice C t j ⟨i,0⟩
variable {C : Vertex n → Vertex n → ℤ} {q : ℤ}
lemma quotient_one_trace : (quotient C 1).trace = ∑ i, row (block C i) := by
  simp [Matrix.trace, Matrix.diag, quotient, slice, row, block]
lemma quotient_neg_trace : (quotient C (-1)).trace = ∑ i, altRow (block C i) := by
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  by_cases h : Even (n i)
  · simp [Matrix.diag, quotient, slice, altRow, block, mode_even h, h]
  · simp [Matrix.diag, quotient, slice, altRow, mode_odd h, h]
variable [DecidableEq ι]
lemma slice_value (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) {t : ℤ} (ht : t=1 ∨ t = -1)
    (i j : ι) (a : ZMod (n i)) :
    slice C t j ⟨i,a⟩ = mode t a * quotient C t i j := by
  exact weighted_rows (fun x y => C ⟨i,x⟩ ⟨j,y⟩)
    (fun x y => entry_commutes hres hr hs ⟨i,x⟩ ⟨j,y⟩) ht a
lemma quotient_mul (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) {t : ℤ} (ht : t=1 ∨ t = -1) (i j : ι) :
    (quotient C t * quotient C t) i j =
      ∑ k, square C ⟨i,0⟩ ⟨j,k⟩ * mode t k := by
  calc
    _ = ∑ v, C ⟨i,0⟩ v * slice C t j v := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      apply sum_congr rfl
      intro l _
      change slice C t l ⟨i,0⟩ * quotient C t l j = _
      unfold slice
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_assoc]
      exact congrArg (C ⟨i,0⟩ ⟨l,k⟩ * ·) (slice_value hres hr hs ht l j k).symm
    _ = _ := by
      unfold slice square
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
lemma quotient_diag (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) {t : ℤ} (ht : t=1 ∨ t = -1) (i : ι) :
    (quotient C t * quotient C t) i i =
      (q-2*t) * mode t (0 : ZMod (n i)) + ∑ k : ZMod (n i), mode t k := by
  rw [quotient_mul hres hr hs ht]
  have he : ∀ k : ZMod (n i), square C ⟨i,0⟩ ⟨i,k⟩ =
      (if k = 0 then q else 0) + 1 -
      ((if k = 0-1 then 1 else 0) + (if k = 0+1 then 1 else 0)) := by
    intro k
    rw [square_flip hs]
    simpa [prev, next] using hres ⟨i,k⟩ ⟨i,0⟩
  simp only [he, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [mode_prev ht, mode_next]
  ring
lemma quotient_offdiag (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) {t : ℤ} (ht : t=1 ∨ t = -1) {i j : ι} (hij : i ≠ j) :
    (quotient C t * quotient C t) i j = ∑ k : ZMod (n j), mode t k := by
  rw [quotient_mul hres hr hs ht]
  apply sum_congr rfl
  intro k _
  have h0 : ∀ b : ZMod (n j), (⟨i,0⟩ : Vertex n) ≠ ⟨j,b⟩ :=
    fun _ h => hij (congrArg Sigma.fst h)
  unfold Residual at hres
  simp only [hres, prev, next, h0, if_false, zero_add, sub_zero, one_mul]
def weights (n : ι → ℕ) : Matrix ι ι ℤ := Matrix.of fun _ j => (n j : ℤ)
omit [DecidableEq ι] in
lemma weights_trace : (weights n).trace = Fintype.card (Vertex n) := by
  simp [Matrix.trace, Matrix.diag, weights, Vertex, Fintype.card_sigma, ZMod.card]
lemma quotient_pos_square (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) :
    quotient C 1 * quotient C 1 = (q-2) • (1 : Matrix ι ι ℤ) + weights n := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases he : i=j
  · subst j
    rw [quotient_diag hres hr hs (Or.inl rfl)]
    simp [weights, ZMod.card]
  · rw [quotient_offdiag hres hr hs (Or.inl rfl) he]
    simp [weights, ZMod.card, he]
omit [DecidableEq ι] in
lemma quotient_pos_weights (hr : ∀ x, ∑ y, C x y = q+1) :
    quotient C 1 * weights n = (q+1) • weights n := by
  have hrow : ∀ i, ∑ j, quotient C 1 i j = q+1 := by
    intro i
    have h := hr ⟨i,0⟩
    rw [Fintype.sum_sigma] at h
    simpa [quotient, slice] using h
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [weights, Matrix.of_apply, ← sum_mul, hrow]
lemma quotient_neg_cube (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) :
    quotient C (-1)^3 = (q+2) • quotient C (-1) := by
  rw [pow_succ', pow_two]
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sum_eq_single j]
  · by_cases he : Even (n j)
    · rw [quotient_diag hres hr hs (Or.inr rfl), mode_sum]
      simp [mode_even he, mul_comm]
    · have hz : quotient C (-1) i j = 0 := by
        simp [quotient, slice, mode_odd he]
      rw [hz, zero_mul, mul_zero]
  · intro k _ hkj
    rw [quotient_offdiag hres hr hs (Or.inr rfl) hkj, mode_sum, mul_zero]
  · simp
end Quotients
lemma nonsquare_two_mod_four {d : ℤ} (hd : d % 4 = 2) (z : ℚ) : z^2 ≠ d := by
  intro h
  have hs : IsSquare (d : ℚ) := ⟨z, by rw [← pow_two, h]⟩
  obtain ⟨a, ha⟩ := Rat.isSquare_intCast_iff.mp hs
  rw [ha, Int.mul_emod] at hd
  have hu : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases hu with h | h | h | h <;> rw [h] at hd <;> norm_num at hd
end CycleTrace
namespace CycleTrace
open Polynomial
private theorem sum_multiples {K : Type*} [Field K] (x : K) (s : Multiset K)
    (h : ∀ y ∈ s, ∃ k : ℤ, y = (k : K) * x) : ∃ k : ℤ, s.sum = (k : K) * x := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons y s ih =>
    obtain ⟨a, ha⟩ := h y (Multiset.mem_cons_self _ _)
    obtain ⟨b, hb⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    exact ⟨a + b, by rw [Multiset.sum_cons, ha, hb, Int.cast_add, add_mul]⟩
private theorem trace_multiple {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [IsAlgClosed K] (M : Matrix ι ι K) (x : K)
    (hM : M ^ 3 = x ^ 2 • M) : ∃ k : ℤ, M.trace = (k : K) * x := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, by simp⟩
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply sum_multiples
  intro y hy
  have hspec : y ∈ spectrum K M :=
    Matrix.mem_spectrum_of_isRoot_charpoly ((mem_roots M.charpoly_monic.ne_zero).mp hy)
  let p : K[X] := X ^ 3 - C (x ^ 2) * X
  have hz : aeval M p = 0 := by
    simp only [p, map_sub, map_pow, map_mul, aeval_X, aeval_C, Algebra.smul_def, hM, sub_self]
  have hmem : eval y p ∈ spectrum K (aeval M p) :=
    spectrum.subset_polynomial_aeval M p ⟨y, hspec, rfl⟩
  rw [hz, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
  have hf : y * (y ^ 2 - x ^ 2) = 0 := by
    rw [← hmem]
    simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    ring
  rcases mul_eq_zero.mp hf with hzero | hs
  · exact ⟨0, by simp [hzero]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hs) with hp | hn
  · exact ⟨1, by simp [hp]⟩
  · exact ⟨-1, by simp [hn]⟩
theorem trace_nonsquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {d : ℤ} (_hd : 0 < d)
    (hn : ∀ z : ℚ, z ^ 2 ≠ d) (hA : A ^ 3 = d • A) : A.trace = 0 := by
  let K := AlgebraicClosure ℚ
  let f := Int.castRingHom K
  let M := f.mapMatrix A
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d : K) zero_lt_two
  have hM : M ^ 3 = x ^ 2 • M := by
    rw [hx, Int.cast_smul_eq_zsmul]
    exact (map_pow f.mapMatrix A 3).symm.trans
      ((congrArg f.mapMatrix hA).trans (map_zsmul f.mapMatrix d A))
  obtain ⟨k, hk⟩ := trace_multiple M x hM
  have htr : (A.trace : K) = (k : K) * x := (AddMonoidHom.map_trace f A).trans hk
  by_cases h0 : k = 0
  · apply (Int.cast_injective (α := K))
    simp [htr, h0]
  exfalso
  apply hn ((A.trace : ℚ) / (k : ℚ))
  apply (Rat.cast_injective (α := K))
  have hk0 : (k : K) ≠ 0 := Int.cast_ne_zero.mpr h0
  rw [Rat.cast_pow, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_intCast,
    htr, mul_div_cancel_left₀ _ hk0, hx]
theorem trace_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A R : Matrix ι ι ℤ) {r d L : ℤ}
    (hA : A * A = d • (1 : Matrix ι ι ℤ) + R)
    (hAR : A * R = r • R) (htr : R.trace = L) (hL : L = r ^ 2 - d)
    (hpos : 0 < L) (hd : 0 < d) (hn : ∀ z : ℚ, z ^ 2 ≠ d) : A.trace = r := by
  have hRA : R * A = r • R := by
    have hcomm : (d • (1 : Matrix ι ι ℤ) + R) * A = A * (d • (1 : Matrix ι ι ℤ) + R) :=
      by rw [← hA, mul_assoc]
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAR] at hcomm
    exact add_left_cancel hcomm
  have hRR : R * R = L • R := by
    have h := congrArg (fun M => M * R) hA
    rw [mul_assoc, hAR, mul_smul_comm, hAR, smul_smul, add_mul, smul_mul_assoc, one_mul] at h
    rw [hL, sq, sub_smul, h, add_sub_cancel_left]
  let B := L • A - r • R
  have hRB : R * B = 0 := by
    dsimp only [B]
    rw [mul_sub, mul_smul_comm, mul_smul_comm, hRA, hRR, smul_smul,
      smul_smul, mul_comm L r, sub_self]
  have hB (X : Matrix ι ι ℤ) (hX : R * X = 0) : B * X = L • (A * X) := by
    dsimp only [B]
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hX, smul_zero, sub_zero]
  have hRAB : R * (A * B) = 0 := by
    rw [← mul_assoc, hRA, smul_mul_assoc, hRB, smul_zero]
  have hcube : B ^ 3 = (L ^ 2 * d) • B := by
    rw [show B ^ 3 = B * (B * B) by rw [pow_succ', sq],
      hB B hRB, mul_smul_comm, hB _ hRAB, ← mul_assoc, hA, add_mul,
      smul_mul_assoc, one_mul, hRB, add_zero, smul_smul, smul_smul, sq]
  have hns (z : ℚ) : z ^ 2 ≠ ((L ^ 2 * d : ℤ) : ℚ) := by
    intro hz
    apply hn (z / (L : ℚ))
    have h0 : (L : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpos.ne'
    rw [div_pow, hz, Int.cast_mul, Int.cast_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  have ht := trace_nonsquare B (mul_pos (pow_pos hpos 2) hd) hns hcube
  dsimp only [B] at ht
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr, smul_eq_mul, smul_eq_mul,
    mul_comm r L, ← mul_sub] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hpos.ne')
end CycleTrace
namespace CycleTrace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]
variable {C : Vertex n → Vertex n → ℤ} {q : ℤ}
theorem row_trace (hq : 4 ≤ q) (hd : 4 ∣ q)
    (horder : (Fintype.card (Vertex n) : ℤ) = q^2 + q + 3)
    (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) :
    ∑ i, row (block C i) = q+1 := by
  rw [← quotient_one_trace]
  have hw : (weights n).trace = q^2 + q + 3 := weights_trace.trans horder
  exact trace_rank_one _ _ (quotient_pos_square hres hr hs) (quotient_pos_weights hr)
    hw (by ring) (by nlinarith) (by omega) (nonsquare_two_mod_four (by omega))
theorem alternating_trace (hq : 4 ≤ q) (hd : 4 ∣ q)
    (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) :
    ∑ i, altRow (block C i) = 0 := by
  rw [← quotient_neg_trace]
  exact trace_nonsquare _ (d := q+2) (by omega) (nonsquare_two_mod_four (by omega))
    (quotient_neg_cube hres hr hs)
theorem cycle_obstruction {a : ℤ} (hq : 4 ≤ q) (hd : 4 ∣ q)
    (horder : (Fintype.card (Vertex n) : ℤ) = q^2 + q + 3)
    (hloops : ∑ x, C x x = q+3-2*a)
    (hres : Residual C q) (hr : ∀ x, ∑ y, C x y = q+1)
    (hs : ∀ x y, C x y = C y x) (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1) :
    a ≤ 2 := by
  exact residual_excess (by omega) (Int.even_iff.mpr (by omega)) horder hloops
    hres hr hs hb (row_trace hq hd horder hres hr hs) (alternating_trace hq hd hres hr hs)
end CycleTrace
-- Source: https://wiki.lefttosolve.com/api/lemmas/9537bb49fdd877f8cf35 (via LTS Wiki)
namespace CycleTrace
private theorem pair_neighbours {V : Type*} {E : V → V → Prop}
    (hd : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, E x y ↔ y = a ∨ y = b)
    {x a b : V} (ha : E x a) (hb : E x b) (hne : a ≠ b) :
    ∀ y, E x y ↔ y = a ∨ y = b := by
  obtain ⟨u, v, _, h⟩ := hd x
  have h₁ := (h a).mp ha
  have h₂ := (h b).mp hb
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · contradiction
  · exact h
  · intro y
    rw [h, or_comm]
  · contradiction
private theorem walk_exists {V : Type*} (E : V → V → Prop)
    (hd : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, E x y ↔ y = a ∨ y = b) (x : V) :
    ∃ w : ℕ → V, w 0 = x ∧ (∀ i, E (w i) (w (i+1))) ∧ ∀ i, w i ≠ w (i+2) := by
  classical
  let u (y : V) := (hd y).choose
  let v (y : V) := (hd y).choose_spec.choose
  have hu (y : V) : u y ≠ v y := (hd y).choose_spec.choose_spec.1
  have huv (y z : V) : E y z ↔ z = u y ∨ z = v y := (hd y).choose_spec.choose_spec.2 z
  let step (a b : V) := if a = u b then v b else u b
  have good (a b : V) : E b (step a b) ∧ a ≠ step a b := by
    rw [huv]
    unfold step
    split
    · rename_i h
      exact ⟨Or.inr rfl, h ▸ hu b⟩
    · rename_i h
      exact ⟨Or.inl rfl, h⟩
  let p : ℕ → V × V := Nat.rec (x, u x) (fun _ t => (t.2, step t.1 t.2))
  refine ⟨fun i => (p i).1, rfl, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact (huv x (u x)).mpr (Or.inl rfl)
    | succ i => exact (good (p i).1 (p i).2).1
  · intro i
    exact (good (p i).1 (p i).2).2
private theorem walk_first_repeat {V : Type*} [Fintype V] {E : V → V → Prop}
    (hs : ∀ x y, E x y → E y x) (hi : ∀ x, ¬ E x x)
    (hd : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, E x y ↔ y = a ∨ y = b)
    (w : ℕ → V) (hw : ∀ i, E (w i) (w (i+1))) (hn : ∀ i, w i ≠ w (i+2)) :
    ∃ s : ℕ, 2 < s ∧ w 0 = w s ∧
      ∀ i j, i < s → j < s → w i = w j → i = j := by
  classical
  have hex : ∃ j : ℕ, ∃ i < j, w i = w j := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite w
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨j, i, h, e⟩
    · exact ⟨i, j, h, e.symm⟩
  let s := Nat.find hex
  obtain ⟨i, his, he⟩ : ∃ i < s, w i = w s := Nat.find_spec hex
  have unique (a b : ℕ) (ha : a < s) (hb : b < s) (hab : w a = w b) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (Nat.find_min hex hb ⟨a, h, hab⟩)
    · exact h
    · exact False.elim (Nat.find_min hex ha ⟨b, h, hab.symm⟩)
  have h1 : i+1 ≠ s := by
    intro e
    have h := hw i
    rw [e, ← he] at h
    exact hi _ h
  have h2 : i+2 ≠ s := by
    intro e
    exact hn i (he.trans (congrArg w e.symm))
  have hgap : i+2 < s := by omega
  refine ⟨s, by omega, ?_, unique⟩
  cases i with
  | zero => exact he
  | succ j =>
    have hprev : E (w (j+1)) (w (s-1)) := by
      rw [he]
      have h := hw (s-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
      exact hs _ _ h
    have exhaust := pair_neighbours hd (hs _ _ (hw j)) (hw (j+1)) (hn j)
    rcases (exhaust _).mp hprev with heq | heq
    · have := unique (s-1) j (by omega) (by omega) heq
      omega
    · have := unique (s-1) (j+2) (by omega) (by omega) heq
      omega
theorem cycle_component {V : Type*} [Fintype V] (E : V → V → Prop)
    (hs : ∀ x y, E x y → E y x) (hi : ∀ x, ¬ E x x)
    (hd : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, E x y ↔ y = a ∨ y = b) (x : V) :
    ∃ s : ℕ, 0 < s ∧ ∃ f : ZMod s → V, Function.Injective f ∧ x ∈ Set.range f ∧
      ∀ i y, E (f i) y ↔ y = f (i-1) ∨ y = f (i+1) := by
  obtain ⟨w, hx, hw, hn⟩ := walk_exists E hd x
  obtain ⟨s, hs2, he, hu⟩ := walk_first_repeat hs hi hd w hw hn
  have : NeZero s := ⟨by omega⟩
  let f (i : ZMod s) := w i.val
  have hf : Function.Injective f := by
    intro i j hij
    have hv := hu i.val j.val (ZMod.val_lt i) (ZMod.val_lt j) hij
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, hv]
  have hcast (i : ℕ) (h : i ≤ s) : f (i : ZMod s) = w i := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact congrArg w (ZMod.val_natCast_of_lt hlt)
    · simp [f, he]
  have hadj (i : ZMod s) : E (f i) (f (i+1)) := by
    have ht := ZMod.val_lt i
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_succ, hcast _ ht.le, hcast _ ht]
    exact hw _
  refine ⟨s, by omega, f, hf, ⟨0, by simpa [f] using hx⟩, ?_⟩
  intro i
  have hp := hadj (i-1)
  rw [sub_add_cancel] at hp
  apply pair_neighbours hd (hs _ _ hp) (hadj i)
  intro h
  have e := sub_eq_iff_eq_add.mp (hf h)
  have hzero : (0 : ZMod s) = (2 : ℕ) := by
    apply add_left_cancel (a := i)
    rw [add_zero, Nat.cast_two, ← one_add_one_eq_two, ← add_assoc]
    exact e
  have hv := congrArg ZMod.val hzero
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt hs2] at hv
  omega
end CycleTrace
namespace CycleTrace
section Charts
variable {V : Type*} {E : V → V → Prop}
private lemma propagate {s : ℕ} [NeZero s] {f : ZMod s → V}
    (step : ∀ i, E (f i) (f (i+1))) {S : Set V}
    (closed : ∀ x y, x ∈ S → E x y → y ∈ S)
    {x : V} (hx : x ∈ Set.range f) (hS : x ∈ S) : Set.range f ⊆ S := by
  obtain ⟨i, rfl⟩ := hx
  have aux : ∀ k : ℕ, f (i + k) ∈ S := by
    intro k
    induction k with
    | zero => simpa using hS
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact closed _ _ ih (step _)
  rintro _ ⟨j, rfl⟩
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using aux (j-i).val
theorem assemble_cycles [Fintype V]
    (charts : ∀ x, ∃ s : ℕ, 0 < s ∧ ∃ f : ZMod s → V, Function.Injective f ∧
      x ∈ Set.range f ∧ ∀ i y, E (f i) y ↔ y = f (i-1) ∨ y = f (i+1)) :
    ∃ (I : Set (Set V)), I.Finite ∧ ∃ (n : I → ℕ), (∀ i, 0 < n i) ∧
      ∃ e : Vertex n ≃ V, ∀ v y, E (e v) y ↔ y = e (prev v) ∨ y = e (next v) := by
  classical
  choose s hp hf using charts
  choose f hinj hself hchart using hf
  let S (x : V) := Set.range (f x)
  have closed : ∀ x a b, a ∈ S x → E a b → b ∈ S x := by
    rintro x _ b ⟨i, rfl⟩ he
    rcases (hchart x i b).mp he with h | h
    · exact ⟨i-1, h.symm⟩
    · exact ⟨i+1, h.symm⟩
  have step : ∀ x i, E (f x i) (f x (i+1)) :=
    fun x i => (hchart x i _).mpr (Or.inr rfl)
  have nz : ∀ x, NeZero (s x) := fun x => ⟨Nat.ne_of_gt (hp x)⟩
  have eq : ∀ x a, a ∈ S x → S a = S x := by
    intro x a ha
    exact Set.Subset.antisymm (propagate (step a) (closed x) (hself a) ha)
      (propagate (step x) (closed a) ha (hself a))
  let I := Set.range S
  let rep (i : I) := Classical.choose i.property
  have hrep (i : I) : S (rep i) = i.val := Classical.choose_spec i.property
  let n (i : I) := s (rep i)
  let g (v : Vertex n) := f (rep v.1) v.2
  have key : ∀ v, S (g v) = v.1.val := fun v =>
    (eq (rep v.1) (g v) ⟨v.2, rfl⟩).trans (hrep v.1)
  have inj : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi : i = i' := Subtype.ext ((key ⟨i,j⟩).symm.trans
      ((congrArg S h).trans (key ⟨i',j'⟩)))
    subst i'
    exact congrArg (Sigma.mk i) (hinj _ h)
  have sur : Function.Surjective g := by
    intro x
    let i : I := ⟨S x, x, rfl⟩
    have hx : x ∈ S (rep i) := by rw [hrep]; exact hself x
    obtain ⟨j,hj⟩ := hx
    exact ⟨⟨i,j⟩, hj⟩
  exact ⟨I, Set.finite_range S, n, fun i => hp (rep i),
    Equiv.ofBijective g ⟨inj, sur⟩, fun v y => hchart (rep v.1) v.2 y⟩
end Charts
section Missing
variable {V : Type*} [Fintype V] {C : V → V → ℤ} {q : ℤ}
def missing (C : V → V → ℤ) (x y : V) : Prop := x ≠ y ∧ square C x y = 0
lemma missing_symmetric (hs : ∀ x y, C x y = C y x) (x y : V)
    (h : missing C x y) : missing C y x := by
  exact ⟨h.1.symm, (square_flip hs _ _).trans h.2⟩
open scoped Classical in
lemma square_entries (hr : ∀ x, ∑ y, C x y = q+1) (hs : ∀ x y, C x y = C y x)
    (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (hc : ∀ x y, x ≠ y → square C x y ≤ 1) (x y : V) :
    square C x y = (if x = y then q else 0) + 1 -
      (if missing C x y then 1 else 0) := by
  classical
  by_cases h : x = y
  · subst y
    have hd : square C x x = q+1 := by
      rw [← hr x]
      apply sum_congr rfl
      intro z _
      rw [hs z x]
      have hd : C x z = 0 ∨ C x z = 1 := by have := hb x z; omega
      rcases hd with h | h <;> simp [h]
    simp [hd, missing]
  · have hpos : 0 ≤ square C x y :=
      sum_nonneg (fun z _ => mul_nonneg (hb _ _).1 (hb _ _).1)
    have hup := hc x y h
    simp only [missing, h, ne_eq, not_false_eq_true, true_and, if_false, zero_add]
    split <;> omega
theorem two_missing (horder : (Fintype.card V : ℤ) = q^2+q+3)
    (hr : ∀ x, ∑ y, C x y = q+1) (hs : ∀ x y, C x y = C y x)
    (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (hc : ∀ x y, x ≠ y → square C x y ≤ 1) (x : V) :
    ∃ a b, a ≠ b ∧ ∀ y, missing C x y ↔ y = a ∨ y = b := by
  classical
  have h : (∑ y, square C x y) = (q+1)*(q+1) := by
    unfold square
    rw [sum_comm]
    simp only [← mul_sum, hr, ← sum_mul]
  simp_rw [square_entries hr hs hb hc x] at h
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_boole] at h
  simp only [mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, horder] at h
  have deg : (univ.filter (missing C x)).card = 2 := by
    have hz : ((univ.filter (missing C x)).card : ℤ) = 2 := by linarith
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp deg
  refine ⟨a,b,hab,fun y => ?_⟩
  have hy : y ∈ univ.filter (missing C x) ↔ y ∈ ({a,b} : Finset V) := by rw [he]
  simpa using hy
theorem trace_bound_of_charts (hq : 4 ≤ q) (hd : 4 ∣ q)
    (horder : (Fintype.card V : ℤ) = q^2+q+3)
    (hr : ∀ x, ∑ y, C x y = q+1) (hs : ∀ x y, C x y = C y x)
    (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (hc : ∀ x y, x ≠ y → square C x y ≤ 1)
    (charts : ∀ x, ∃ s : ℕ, 0 < s ∧ ∃ f : ZMod s → V, Function.Injective f ∧
      x ∈ Set.range f ∧ ∀ i y, missing C (f i) y ↔ y = f (i-1) ∨ y = f (i+1)) :
    q-1 ≤ ∑ x, C x x := by
  classical
  obtain ⟨I,hI,n,hn,e,he⟩ := assemble_cycles charts
  let _ : Fintype I := hI.fintype
  let _ : ∀ i, NeZero (n i) := fun i => ⟨Nat.ne_of_gt (hn i)⟩
  let M (x y : Vertex n) := C (e x) (e y)
  have hsize : (Fintype.card (Vertex n) : ℤ) = q^2+q+3 := by
    rw [Fintype.card_congr e, horder]
  have hrow : ∀ x, ∑ y, M x y = q+1 := fun x =>
    (Equiv.sum_comp e (C (e x))).trans (hr _)
  have hsym : ∀ x y, M x y = M y x := fun x y => hs _ _
  have hbin : ∀ x y, 0 ≤ M x y ∧ M x y ≤ 1 := fun x y => hb _ _
  have hsq : ∀ x y, square M x y = square C (e x) (e y) :=
    fun x y => Equiv.sum_comp e (fun z => C (e x) z * C z (e y))
  have distinct : ∀ y : Vertex n, prev y ≠ next y := by
    intro y h
    obtain ⟨a,b,hab,hpair⟩ := two_missing horder hr hs hb hc (e y)
    have unique : ∀ z, missing C (e y) z → z = e (next y) := by
      intro z hz
      rw [he y z, h, or_self] at hz
      exact hz
    exact hab ((unique a ((hpair a).mpr (Or.inl rfl))).trans
      (unique b ((hpair b).mpr (Or.inr rfl))).symm)
  have hmiss : ∀ x y, missing C (e x) (e y) ↔ x = prev y ∨ x = next y := by
    intro x y
    have hswap : missing C (e x) (e y) ↔ missing C (e y) (e x) :=
      ⟨missing_symmetric hs _ _, missing_symmetric hs _ _⟩
    rw [hswap, he, e.injective.eq_iff, e.injective.eq_iff]
  have hres : Residual M q := by
    intro x y
    rw [hsq, square_entries hr hs hb hc]
    simp only [hmiss, e.injective.eq_iff]
    by_cases hp : x = prev y
    · rw [hp]
      simp [distinct y]
    · simp [hp]
  have ht := row_trace hq hd hsize hres hrow hsym
  have ha := alternating_trace hq hd hres hrow hsym
  have h := residual_count hres hrow hsym hbin (Int.even_iff.mpr (by omega)) ht ha
  have trace : ∑ x, M x x = ∑ x, C x x := Equiv.sum_comp e (fun x => C x x)
  rw [hsize, trace] at h
  exact trace_lower_bound (by omega) h
theorem matrix_trace_bound (hq : 4 ≤ q) (hd : 4 ∣ q)
    (horder : (Fintype.card V : ℤ) = q^2+q+3)
    (hr : ∀ x, ∑ y, C x y = q+1) (hs : ∀ x y, C x y = C y x)
    (hb : ∀ x y, 0 ≤ C x y ∧ C x y ≤ 1)
    (hc : ∀ x y, x ≠ y → square C x y ≤ 1) :
    q-1 ≤ ∑ x, C x x := by
  apply trace_bound_of_charts hq hd horder hr hs hb hc
  exact cycle_component (missing C) (missing_symmetric hs)
    (fun _ h => h.1 rfl) (two_missing horder hr hs hb hc)
end Missing
end CycleTrace
end

section
open Finset SimpleGraph MissingPairs OpenPaths CriticalOrders
namespace Narrow
theorem choose_order (n m : ℕ) (u v w z : ℤ) :
    ∃ k : ℕ, 0 < k ∧ n ≤ size (4^k) ∧ m ≤ 4^k ∧
      u ≤ ((4^k : ℕ):ℤ) ∧ v < ((4^k : ℕ):ℤ) ∧
      w ≤ ((4^k : ℕ):ℤ) ∧ z ≤ ((4^k : ℕ):ℤ) := by
  let k := n + m + u.toNat + v.toNat + w.toNat + z.toNat + 1
  have h : k < 4^k := Nat.lt_pow_self (by decide : 1 < (4:ℕ))
  unfold size
  refine ⟨k,?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold k at * <;> omega
theorem residual
    (n : ℕ) (assm : ∀ m ≥ n, TwoCopies m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (q K T : ℤ) (F B : V → Finset V) (f : V → ℤ),
    Bounded q K F B f ∧ (∀ i, Calm K T F B f i) ∧
    (∀ i, 0 ≤ f i) ∧
    (∑ i, f i) + sz (univ.filter fun i => i ∈ F i) ≤ 2*q-4 ∧
    10000*(100+46*K*T)^2 ≤ q ∧ 10000*K*T ≤ q ∧ 4 ∣ q ∧
    (lows f).Nonempty := by
  classical
  let K := (10:ℤ)^80
  let T := K+2+2*(ceiling K+K)
  obtain ⟨k,hk,hn,hq,sc,big,bl,scale⟩ := choose_order n (10^726)
    (threshold K) (ceiling K+K+1) (10000*(100+46*K*T)^2) (10000*K*T)
  have all := assm _ hn
  let q : ℕ := 4^k
  have he : Even q := (by decide : Even (4:ℕ)).pow_of_ne_zero hk.ne'
  have four : 4 ∣ (q:ℤ) := by
    exact_mod_cast (dvd_pow_self 4 hk.ne' : 4 ∣ q)
  have three : ((q:ℤ):ZMod 3) = 1 := by
    unfold q
    push_cast
    rw [show (4:ZMod 3) = 1 by decide,one_pow]
  let V := Fin (size q)
  have nontriv : C ≠ ⊥ := by
    intro e
    have a : C.Adj 0 1 := by decide
    rw [e] at a
    exact a
  obtain ⟨G,inst,best⟩ := exists_isExtremal_free (V := V) nontriv
  have maxG := card_edgeFinset_of_isExtremal_free best
  rw [show Fintype.card V = size q from Fintype.card_fin _] at maxG
  have edge : q*(q+1)^2+6 ≤ 2*G.edgeFinset.card := by
    have e : cap q + 3 ≤ extremalNumber (size q) C := excess hk all
    obtain ⟨z,hz⟩ := he.mul_right ((q+1)^2)
    unfold cap at e
    omega
  obtain ⟨F,_,r,nn,reg,mass⟩ := rows G hq he (Fintype.card_fin _) best edge
    (routes all best.1 maxG) (Merger.extremal_power hk all G best.1 maxG) sc big
  refine ⟨V,inferInstance,inferInstance,(q:ℤ),K,T,F,missing F,defect q F,
    r,reg,nn,mass,bl,scale,four,?_⟩
  by_contra no
  apply Matched.no_full r.toRows four three
  intro x
  exact le_antisymm (le_of_not_gt fun h => no ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (nn x)
theorem final_step
    (finish : ∀ {V : Type} [Fintype V] [DecidableEq V]
      {q K T : ℤ} {F B : V → Finset V} {f : V → ℤ},
    Bounded q K F B f → (∀ i, Calm K T F B f i) → (∀ i, 0 ≤ f i) →
    (∑ i, f i) + sz (univ.filter fun i => i ∈ F i) ≤ 2*q-4 →
    10000*(100+46*K*T)^2 ≤ q → 10000*K*T ≤ q → 4 ∣ q →
    (lows f).Nonempty → False) :
    ¬ (type_of% @Erdos60.erdos_60.variants.two_copies) := by
  intro target
  obtain ⟨n,h⟩ := Filter.eventually_atTop.1 target
  obtain ⟨V,t,e,q,K,T,F,B,f,b,r,nn,m,large,scale,four,live⟩ := residual n h
  exact finish b r nn m large scale four live
end Narrow
end

section
-- Source: https://wiki.lefttosolve.com/api/lemmas/e10d98f6247dda317892 (via LTS Wiki)
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
def single (f : V → ℤ) := univ.filter fun v => f v = 1
def double (f : V → ℤ) := univ.filter fun v => f v = 2
def loopSet (F : V → Finset V) := univ.filter fun i => i ∈ F i
structure Data (q C : ℤ) (F B : V → Finset V) (f : V → ℤ) : Prop
    extends Rows q F B f where
  lower : 100 ≤ C
  large : 10000*C^2 ≤ q
  nn : ∀ i, 0 ≤ f i
  cap : ∀ i, f i ≤ 2
  atMost : sz (double f) ≤ 1
  mass : (∑ i, f i) + sz (loopSet F) ≤ 2*q-4
  localBound : ∀ i, cost F f i ≤ 4
  supply : ∀ i, 0 < f i → q*f i - C ≤ sz (B i ∩ single f)
  isolated : ∀ i ∈ double f, ∀ j ∈ single f, j ∈ B i
structure Pack (B : V → Finset V) (f : V → ℤ) (P : Finset V) : Prop where
  unit : ∀ i ∈ P, f i = 1
  sep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → j ∈ B i
def MaxPack (B : V → Finset V) (f : V → ℤ) (P : Finset V) : Prop :=
  Pack B f P ∧ ∀ v ∈ single f, v ∉ P → ∃ w ∈ P, v ∉ B w
omit [DecidableEq V] in
lemma unit_iff : v ∈ single f ↔ f v = 1 := by simp [single]
omit [DecidableEq V] in
lemma two_iff : v ∈ double f ↔ f v = 2 := by simp [double]
namespace Data
variable (h : Data q C F B f)
include h
lemma scale : 10000*C ≤ q ∧ 1000000 ≤ q ∧ 100 ≤ C := by
  have hc := h.lower
  have ht := h.large
  have := mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ C-1 by omega)
  constructor
  · linarith
  constructor
  · linarith
  exact hc
lemma pop : (∑ i, f i) = sz (single f) + 2 * sz (double f) := by
  have he (v : V) : f v = bit (single f) v + 2 * bit (double f) v := by
    have := h.cap v
    have := h.nn v
    simp only [bit, unit_iff,two_iff]
    split_ifs <;> omega
  calc
    _ = ∑ i, (bit (single f) i + 2 * bit (double f) i) := sum_congr rfl fun v _ => he v
    _ = _ := by rw [sum_add_distrib,← mul_sum,MissingPairs.inner,MissingPairs.inner,univ_inter,univ_inter]
lemma budget : sz (single f) + 2*sz (double f) ≤ 2*q-4 := by
  have a := h.mass
  rw [h.pop] at a
  have := pos (loopSet F)
  omega
lemma miss (v : V) : sz (B v) ≤ q*f v+5 := by
  rw [row h.toRows]
  have := h.localBound v
  omega
lemma unit_miss (hv : v ∈ single f) : sz (B v) ≤ q+5 := by
  simpa only [unit_iff.mp hv,mul_one] using h.miss v
lemma demand (hv : v ∈ single f) : q-C ≤ sz (B v ∩ single f) := by
  have h1 := unit_iff.mp hv
  simpa only [h1,mul_one] using h.supply v (by omega)
lemma joint_units (hv : v ∈ single f) (hw : w ∈ single f) (hne : v ≠ w)
    (meet : w ∉ B v) : sz (B v ∩ B w) ≤ 10 := by
  have a := expand h.toRows hne
  rw [unit_iff.mp hv,unit_iff.mp hw,bit,if_neg meet,mul_zero] at a
  have p : 0 ≤ ∑ i ∈ F v, sz (B i ∩ F w) := sum_nonneg fun _ _ => pos _
  have s : 0 ≤ ∑ i ∈ F v ∩ F w, f i := sum_nonneg fun i _ => h.nn i
  have := h.localBound v
  have := h.localBound w
  omega
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
variable {K T : ℤ}
-- Adapted from MissingPairs.pressure.
-- Source: Wiki lemma 4752506b5080bfdbdd75 (via LTS Wiki)
lemma supply_weight (h : Bounded q K F B f) (reg : ∀ i, Calm K T F B f i)
    (v : V) (hv : 0 < f v) :
    q*f v ≤ (∑ i ∈ B v, plus f i)+46*K*T := by
  have hk := h.base
  have hq := h.big
  have ht := (reg v).big
  have h0 : 0 < q := by omega
  have ht0 : 0 ≤ T := by omega
  have hr (i : V) (_ : i ∈ B v) : sz (B i ∩ B v) ≤ q*plus f i + (1+T) := by
    apply (sz_mono inter_subset_left).trans
    rw [row h.toRows]
    have h1 := (limits h i).2.2.1.trans (reg i).localCost
    linarith only [h1,mul_le_mul_of_nonneg_left
      (show f i ≤ plus f i from le_max_left ..) h0.le]
  have hh := (lower_cube h (reg v) hv).trans (sum_le_sum hr)
  rw [sum_add_distrib,← mul_sum,units] at hh
  have hc : sz (B v)*(1+T) ≤ 4*K*T*q := by
    have ht1 : 1+T ≤ 2*T := by omega
    nlinarith only [mul_le_mul (missing_bounds h v).2 ht1 (by omega)
      (by have := pos (B v); have := (missing_bounds h v).2; omega)]
  have hm : q*f v ≤ (∑ i ∈ B v, plus f i)+46*K*T := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hc,hh]
  exact hm
lemma prepare_data (h : Bounded q K F B f) (reg : ∀ i, Calm K T F B f i)
    (nn : ∀ i, 0 ≤ f i) (mass : (∑ i, f i) + sz (loopSet F) ≤ 2*q-4)
    (big : 10000*(100+46*K*T)^2 ≤ q) (scale : 10000*K*T ≤ q) :
    Data q (100+46*K*T) F B f := by
  obtain ⟨le,crit⟩ := defects h reg scale
  have hk := h.base
  have qpos := h.big
  have ht : K ≤ T := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp
      (show 0 < Fintype.card V by have := h.order; nlinarith [sq_nonneg q])
    exact (reg i).big
  have one : sz (double f) ≤ 1 := by
    have d : (double f).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      rw [two_iff] at hi hj
      by_contra ne
      have := (crit i hi j (Ne.symm ne) (by omega)).1
      omega
    unfold sz
    omega
  refine ⟨h.toRows,?_,big,nn,le,one,mass,?_,?_,?_⟩
  · have := mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ T by omega)
    linarith
  · intro i
    have small : sz (F i ∩ lows f) ≤ 2 := by
      have hu := two h (E := ∅) (by simp [sz]; omega) (fun j _ => reg j) ht scale i
      rw [sdiff_empty] at hu
      unfold sz
      omega
    have lim : cost F f i ≤ ∑ j ∈ F i, 2 * bit (lows f) j := by
      refine sum_le_sum fun j _ => ?_
      have := le j
      simp only [bit,lows,mem_filter,mem_univ,true_and]
      split <;> omega
    rw [← mul_sum,MissingPairs.inner] at lim
    omega
  · intro i hi
    have low := supply_weight h reg i hi
    have ge : (∑ v ∈ B i, plus f v) ≤
        ∑ v ∈ B i, (bit (single f) v + 2 * bit (double f) v) := by
      refine sum_le_sum fun v _ => ?_
      have := le v
      have := nn v
      simp only [plus,bit,unit_iff,two_iff]
      split_ifs <;> omega
    rw [sum_add_distrib,← mul_sum,MissingPairs.inner,MissingPairs.inner] at ge
    have := (sz_mono (show B i ∩ double f ⊆ double f from inter_subset_right)).trans one
    linarith
  · intro i hi j hj
    rw [two_iff] at hi
    rw [unit_iff] at hj
    have ne : j ≠ i := by rintro rfl; omega
    exact (crit i hi j ne (by omega)).2
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
def holes (F : V → Finset V) (P : Finset V) :=
  univ.filter fun v => sz (F v ∩ P) = 0
def fall (a : ℤ) := a*(a-1)
omit [Fintype V] in
lemma erase_count {S : Finset V} (hv : v ∈ S) : sz (S.erase v) = sz S - 1 := by
  have := card_erase_add_one hv
  unfold sz
  omega
omit [Fintype V] in
lemma portion (S T : Finset V) : sz (S ∩ T) + sz (S \ T) = sz S := by
  have := card_inter_add_card_sdiff S T
  unfold sz
  omega
omit [DecidableEq V] in
lemma pack_units (p : Pack B f P) : P ⊆ single f := by
  intro i hi
  exact unit_iff.mpr (p.unit i hi)
namespace Data
variable (h : Data q C F B f)
include h
lemma size : sz (univ : Finset V) = q^2+q+2 := by rw [sz,card_univ,h.order]
lemma misses_pack (p : Pack B f P) (hv : v ∈ P) : B v ∩ P = P.erase v := by
  ext w
  rw [mem_inter,mem_erase]
  exact ⟨fun ⟨hw,hw'⟩ => ⟨fun e => h.diag v (e ▸ hw),hw'⟩,
    fun ⟨ne,hw⟩ => ⟨p.sep v hv w hw ne.symm,hw⟩⟩
lemma once (p : Pack B f P) (v : V) : sz (F v ∩ P) ≤ 1 := by
  have ha : (F v ∩ P).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨vx,px⟩ := mem_inter.mp hx
    obtain ⟨vy,py⟩ := mem_inter.mp hy
    by_contra ne
    exact share h.toRows ((h.sym x v).mp vx) ((h.sym y v).mp vy) (p.sep x px y py ne)
  unfold sz
  omega
lemma indicator (p : Pack B f P) (v : V) :
    sz (F v ∩ P) = 1 - bit (holes F P) v := by
  have hi := h.once p v
  have := pos (F v ∩ P)
  simp only [holes,bit,mem_filter,mem_univ,true_and]
  split <;> omega
lemma hole_size (p : Pack B f P) : sz (holes F P) = (q+1-sz P)*q+2 := by
  have hh := cross h.sym P (fun _ => 1)
  simp only [units,mul_one] at hh
  have he (v : V) (hv : v ∈ P) : sz (F v) = q := by rw [h.deg,p.unit _ hv]; ring
  rw [sum_congr rfl he,units] at hh
  simp_rw [h.indicator p] at hh
  rw [sum_sub_distrib,units,h.size,MissingPairs.inner,univ_inter] at hh
  linarith
lemma pack_size (p : Pack B f P) : sz P ≤ q+1 := by
  have a := pos (holes F P)
  rw [h.hole_size p] at a
  by_contra! no
  have := mul_le_mul_of_nonneg_right (show q+1-sz P ≤ -1 by omega)
    (show 0 ≤ q by have := h.scale; omega)
  linarith [h.scale.2.1]
lemma marked_sum (v : V) (P : Finset V) :
    (∑ i ∈ F v, sz (F i ∩ P)) = ∑ i ∈ P, sz (F v ∩ F i) := by
  have eq := pair_product h.sym {v} P
  simp only [sum_singleton] at eq
  have hh (i : V) : sz (F i ∩ {v}) = bit (F v) i := by
    rw [inter_comm,← MissingPairs.inner,sum_singleton,flip h.sym]
  simp_rw [hh] at eq
  rw [MissingPairs.restrict,univ_inter] at eq
  exact eq
lemma hole_count (p : Pack B f P) (v : V) :
    sz (F v ∩ holes F P) = q+1-sz P-f v+sz (B v ∩ P) - bit P v*(q-f v) := by
  have e := h.marked_sum v P
  simp_rw [h.indicator p] at e
  rw [sum_sub_distrib,units,MissingPairs.inner,h.deg,sum_common h.toRows,
    inter_comm P (B v)] at e
  linarith
lemma off_holes (p : Pack B f P) (hv : v ∉ P) :
    sz (F v ∩ holes F P) = q+1-sz P-f v+sz (B v ∩ P) := by
  rw [h.hole_count p,bit,if_neg hv,zero_mul,sub_zero]
lemma on_holes (p : Pack B f P) (hv : v ∈ P) : sz (F v ∩ holes F P) = 0 := by
  rw [h.hole_count p,bit,if_pos hv,h.misses_pack p hv,erase_count hv]
  ring
lemma pairs (U : Finset V) :
    (∑ v, fall (sz (F v ∩ U))) = fall (sz U) - ∑ i ∈ U, sz (B i ∩ U) := by
  have t := cross h.sym U (fun _ => 1)
  simp only [units,mul_one] at t
  simp_rw [h.deg] at t
  rw [sum_sub_distrib,units] at t
  have eq (a : ℤ) : fall a = a^2-a := by unfold fall; ring
  simp_rw [eq]
  rw [sum_sub_distrib,second h.sym,block h.toRows,inter_self]
  linarith
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
def spill (B : V → Finset V) (P : Finset V) (i : V) :=
  if i ∈ P then (0 : ℤ) else sz (B i ∩ P)
omit [Fintype V] in
lemma spill_pos (B : V → Finset V) (P : Finset V) (v : V) : 0 ≤ spill B P v := by
  unfold spill
  split
  · exact le_rfl
  · exact pos _
namespace Data
variable (h : Data q C F B f)
include h
lemma outer (p : MaxPack B f P) (hv : v ∈ single f) (out : v ∉ P) :
    sz (B v ∩ P) ≤ 10 := by
  obtain ⟨w,hw,meet⟩ := p.2 v hv out
  have ne : v ≠ w := fun e => out (e.symm ▸ hw)
  have no := mt (h.bs w v).mp meet
  have sub : B v ∩ P ⊆ B v ∩ B w := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hx1,p.1.sep w hw x hx2 (fun e => no (e.symm ▸ hx1))⟩
  exact (sz_mono sub).trans
    (h.joint_units hv (pack_units p.1 hw) ne no)
lemma spill_total (P : Finset V) :
    (∑ i, spill B P i) = ∑ i ∈ P, sz (B i \ P) := by
  have e : (∑ i, spill B P i) = ∑ i ∈ univ \ P, sz (B i ∩ P) := by
    have hu : univ \ P = univ.filter (fun i => i ∉ P) := by ext; simp
    rw [hu,sum_filter]
    simp only [spill,ite_not]
  rw [e,flip_sum h.bs]
  exact sum_congr rfl fun i _ => congrArg sz (by ext; simp)
lemma spill_bound (p : Pack B f P) (hk : k = q+1-sz P) :
    (∑ i, spill B P i) ≤ sz P * (k+5) := by
  rw [h.spill_total,← units]
  refine sum_le_sum fun i hi => ?_
  have hi' := h.unit_miss (pack_units p hi)
  have he := portion (B i) P
  rw [h.misses_pack p hi,erase_count hi] at he
  omega
lemma ordinary (p : MaxPack B f P) (out : v ∉ P) (hd : v ∉ double f) :
    sz (B v ∩ P) ≤ 10 := by
  by_cases hv : v ∈ single f
  · exact h.outer p hv out
  have hv' : f v = 0 := by
    rw [unit_iff] at hv
    rw [two_iff] at hd
    have := h.cap v
    have := h.nn v
    omega
  have t := h.miss v
  rw [hv',mul_zero] at t
  exact (sz_mono inter_subset_left).trans (by omega)
lemma pointwise (p : MaxPack B f P) (hk : k = q+1-sz P)
    (lo : 1 ≤ k) (hi : k ≤ 4*C) (v : V) :
    fall (sz (F v ∩ holes F P)) ≤
      fall k + (8*C+10) * spill B P v + q^2 * bit (double f) v := by
  have hz : 0 ≤ fall k := mul_nonneg (by omega) (by omega)
  have tx : 0 ≤ (8*C+10)*spill B P v := mul_nonneg (by omega) (spill_pos ..)
  have ty : 0 ≤ q^2 * bit (double f) v := by
    refine mul_nonneg (sq_nonneg _) ?_
    unfold bit
    split <;> omega
  have ha := pos (F v ∩ holes F P)
  by_cases hv : v ∈ P
  · rw [h.on_holes p.1 hv,show fall 0 = 0 by norm_num [fall]]
    omega
  by_cases hd : v ∈ double f
  · have hb := sz_mono (show F v ∩ holes F P ⊆ F v from inter_subset_left)
    rw [h.deg,two_iff.mp hd] at hb
    have hh := pow_le_pow_left₀ ha (show sz (F v ∩ holes F P) ≤ q by omega) 2
    rw [bit,if_pos hd,mul_one]
    unfold fall at hz ⊢
    linarith
  have hm := h.ordinary p hv hd
  have hc := h.off_holes p.1 hv
  have := h.nn v
  have hg : sz (F v ∩ holes F P) ≤ k + spill B P v := by
    rw [spill,if_neg hv]
    omega
  have bound : sz (F v ∩ holes F P) + k - 1 ≤ 8*C+10 := by omega
  have h1 := mul_le_mul_of_nonneg_right
    (show sz (F v ∩ holes F P) - k ≤ spill B P v by omega)
    (show 0 ≤ sz (F v ∩ holes F P) + k - 1 by omega)
  have h2 := mul_le_mul_of_nonneg_left bound (spill_pos B P v)
  unfold fall
  linarith only [h1,h2,ty]
lemma upper_pairs (p : MaxPack B f P) (hk : k = q+1-sz P)
    (lo : 1 ≤ k) (hi : k ≤ 4*C) :
    (∑ v, fall (sz (F v ∩ holes F P))) ≤
      (q^2+q+2)*fall k + (8*C+10)*(sz P*(k+5)) + q^2*sz (double f) := by
  apply (sum_le_sum (s := univ) (fun v _ => h.pointwise p hk lo hi v)).trans
  rw [sum_add_distrib,sum_add_distrib,units,h.size,← mul_sum,← mul_sum,
    MissingPairs.inner,univ_inter]
  have := mul_le_mul_of_nonneg_left (h.spill_bound p.1 hk) (show 0 ≤ 8*C+10 by omega)
  omega
lemma internal_bound (U : Finset V) :
    (∑ i ∈ U, sz (B i ∩ U)) ≤ q*(∑ i, f i) + 5*sz U := by
  have hs : (∑ i ∈ U, sz (B i ∩ U)) ≤ ∑ i ∈ U, (q*f i+5) :=
    sum_le_sum fun i _ => (sz_mono inter_subset_left).trans (h.miss i)
  rw [sum_add_distrib,← mul_sum,units] at hs
  have ht := mul_le_mul_of_nonneg_left (sub_sum U f h.nn)
    (show 0 ≤ q by have := h.scale; omega)
  linarith
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
lemma gap_arith {p b d : ℤ} (hc : 100 ≤ C) (hq : 10000*C^2 ≤ q)
    (lo : 1 ≤ k) (hi : k ≤ 4*C) (hp : p ≤ q+1)
    (obs : fall (k*q+2) - (q*(b*q+1)+5*(k*q+2)) ≤
      (q^2+q+2)*fall k + (8*C+10)*(p*(k+5)) + q^2*d) :
    k ≤ b+d := by
  have cc : C ≤ C^2 := by nlinarith
  have hq0 : 100 ≤ q := by omega
  have a : (q+2)*fall k ≤ (2*q)*(4*C)^2 := by
    refine mul_le_mul (by omega) ?_ (mul_nonneg (by omega) (by omega)) (by omega)
    unfold fall
    nlinarith only [lo,pow_le_pow_left₀ (show 0 ≤ k by omega) hi 2]
  have z : (8*C+10)*(p*(k+5)) ≤ (9*C)*((2*q)*(5*C)) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show p ≤ 2*q by omega) (show 0 ≤ k+5 by omega))
      (show 0 ≤ 8*C+10 by omega))
    exact mul_le_mul (by omega) (mul_le_mul_of_nonneg_left (by omega) (by omega))
      (mul_nonneg (by omega) (by omega)) (by omega)
  by_contra! h
  have big := mul_le_mul_of_nonneg_right hq (show 0 ≤ q by omega)
  have lim := mul_le_mul_of_nonneg_right (show k ≤ 4*C^2 by omega) (show 0 ≤ q by omega)
  have err := mul_le_mul_of_nonneg_right (show 1 ≤ C^2 by omega) (show 0 ≤ q by omega)
  have gap := mul_le_mul_of_nonneg_right (show b+d+1 ≤ k by omega) (sq_nonneg q)
  unfold fall at a obs
  linarith only [a,z,obs,big,lim,err,gap,hq0]
namespace Data
variable (h : Data q C F B f)
include h
lemma gap (p : MaxPack B f P) (near : q+1-sz P ≤ 4*C)
    (b : ℤ) (hb : 0 ≤ b) (mass : (∑ i, f i) ≤ b*q+1) :
    q+1-sz P ≤ b+sz (double f) := by
  let k := q+1-sz P
  by_cases lo : 1 ≤ k
  · have u := h.upper_pairs p rfl lo near
    rw [h.pairs] at u
    have r := h.internal_bound (holes F P)
    have m := mul_le_mul_of_nonneg_left mass (show 0 ≤ q by have := h.scale; omega)
    rw [h.hole_size p.1] at r u
    refine gap_arith h.lower h.large lo near (h.pack_size p.1) ?_
    exact le_trans (sub_le_sub_left (le_trans r (add_le_add_left m _)) _) u
  · have := pos (double f)
    unfold k at lo
    omega
end Data
end ResidualPacking
end
end

section
-- uses note #2475226
-- Source: https://wiki.lefttosolve.com/api/lemmas/57924083c1dc4528632c (via LTS Wiki)
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
open scoped Classical
def contacts (B : V → Finset V) (f : V → ℤ) (v : V) :=
  (single f \ B v).erase v
omit [Fintype V] in
lemma shared_size (A B S : Finset V) :
    sz (A ∩ S) + sz (B ∩ S) ≤ sz S + sz (A ∩ B) := by
  have ha := sz_mono (show (A ∩ S) ∪ (B ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  have hb := sz_mono (show (A ∩ S) ∩ (B ∩ S) ⊆ A ∩ B from
    inter_subset_inter inter_subset_left inter_subset_left)
  have := card_union_add_card_inter (A ∩ S) (B ∩ S)
  unfold sz at *
  omega
omit [Fintype V] in
lemma away_size (A S P : Finset V) (hp : P ⊆ S) :
    sz (A ∩ S) = sz (A ∩ P) + sz (A ∩ (S \ P)) := by
  rw [← portion (A ∩ S) P]
  have e : (A ∩ S) ∩ P = A ∩ P := by rw [inter_assoc,inter_eq_right.mpr hp]
  have d : (A ∩ S) \ P = A ∩ (S \ P) := by ext; simp [and_assoc]
  rw [e,d]
namespace Data
variable (h : Data q C F B f)
include h
lemma separation (hv : v ∈ single f) (hw : w ∈ single f)
    (ne : v ≠ w) (meet : w ∉ B v) :
    2*q-2*C-10 ≤ sz (single f) := by
  have := shared_size (B v) (B w) (single f)
  have := h.joint_units hv hw ne meet
  have := h.demand hv
  have := h.demand hw
  omega
lemma contact_pack (hv : v ∈ single f) : Pack B f (contacts B f v) := by
  have aux (w : V) (hw : w ∈ contacts B f v) : v ≠ w ∧ w ∈ single f ∧ w ∉ B v := by
    obtain ⟨n,t⟩ := mem_erase.mp hw
    exact ⟨n.symm,mem_sdiff.mp t⟩
  refine ⟨fun i hi => unit_iff.mp (aux i hi).2.1,?_⟩
  intro x hx y hy ne
  obtain ⟨vx,hx',mx⟩ := aux x hx
  obtain ⟨vy,hy',my⟩ := aux y hy
  by_contra miss
  have := three_sets (B v) (B x) (B y) (single f)
  have := h.joint_units hv hx' vx mx
  have := h.joint_units hv hy' vy my
  have := h.joint_units hx' hy' ne miss
  have := h.demand hv
  have := h.demand hx'
  have := h.demand hy'
  have := h.budget
  have := pos (double f)
  have := h.scale
  omega
lemma contact_size (hv : v ∈ single f) :
    sz (single f) - q - 6 ≤ sz (contacts B f v) := by
  have hm := h.unit_miss hv
  have hi := sz_mono (show single f ∩ B v ⊆ B v from inter_subset_right)
  have := portion (single f) (B v)
  rw [contacts, erase_count (mem_sdiff.mpr ⟨hv,h.diag v⟩)]
  omega
lemma extend (p : Pack B f P) : ∃ R : Finset V, P ⊆ R ∧ MaxPack B f R := by
  let choices := (single f).powerset.filter fun R => P ⊆ R ∧ Pack B f R
  have init : P ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (pack_units p),Subset.rfl,p⟩
  obtain ⟨R,hr,large⟩ := exists_max_image choices (fun R => R.card) ⟨P,init⟩
  obtain ⟨_,sub,r⟩ := mem_filter.mp hr
  refine ⟨R,sub,r,?_⟩
  intro x hx ho
  by_contra! no
  have good : Pack B f (insert x R) := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with rfl|a
      · exact unit_iff.mp hx
      · exact r.unit _ a
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact False.elim (ne rfl)
      · exact (h.bs _ _).mpr (no j b)
      · exact no i a
      · exact r.sep _ a _ b ne
  have inSet : insert x R ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (pack_units good),
      Subset.trans sub (subset_insert _ _),good⟩
  have t : (insert x R).card ≤ R.card := large _ inSet
  rw [card_insert_of_notMem ho] at t
  omega
lemma outside_pack (p : MaxPack B f P) (near : q+1-sz P ≤ 4*C) :
    Pack B f (single f \ P) := by
  let R := single f \ P
  have a (i : V) (hi : i ∈ R) : q-C-10 ≤ sz (B i ∩ R) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    have := h.outer p h1 h2
    have d := h.demand h1
    rw [away_size _ _ P (pack_units p.1)] at d
    unfold R
    omega
  have pop : sz P + sz R = sz (single f) := by
    have u := portion (single f) P
    rw [inter_eq_right.mpr (pack_units p.1)] at u
    exact u
  refine ⟨fun i hi => unit_iff.mp (mem_sdiff.mp hi).1,?_⟩
  intro x hx y hy ne
  by_contra meet
  have := h.joint_units (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne meet
  have := shared_size (B x) (B y) R
  have := a _ hx
  have := a _ hy
  have := h.budget
  have := pos (double f)
  have := h.scale
  omega
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
namespace Data
variable (h : Data q C F B f)
include h
lemma outside_maximal (p : MaxPack B f P) (near : q+1-sz P ≤ 4*C)
    (many : 2*q-2*C-10 ≤ sz (single f)) :
    MaxPack B f (single f \ P) := by
  refine ⟨h.outside_pack p near,?_⟩
  intro v hv out
  have hp : v ∈ P := by
    by_contra no
    exact out (mem_sdiff.mpr ⟨hv,no⟩)
  by_contra! no
  have sub : (single f).erase v ⊆ B v := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    by_cases inP : w ∈ P
    · exact p.1.sep v hp w inP ne.symm
    · exact (h.bs w v).mpr (no w (mem_sdiff.mpr ⟨hw,inP⟩))
  have a := (sz_mono sub).trans (h.unit_miss hv)
  rw [erase_count hv] at a
  have := h.scale
  omega
theorem one_pack : Pack B f (single f) := by
  refine ⟨fun _ hi => unit_iff.mp hi,?_⟩
  intro v hv w hw ne
  by_contra meet
  have big := h.separation hv hw ne meet
  obtain ⟨P,sub,p⟩ := h.extend (h.contact_pack hv)
  have := h.scale
  have size := (h.contact_size hv).trans (sz_mono sub)
  have near : q+1-sz P ≤ 4*C := by omega
  have pr := h.outside_maximal p near big
  have parts := portion (single f) P
  rw [inter_eq_right.mpr (pack_units p.1)] at parts
  have cap := h.pack_size p.1
  have near' : q+1-sz (single f \ P) ≤ 4*C := by omega
  have sum : (∑ i, f i) ≤ 2*q+1 := by
    rw [h.pop]
    have := h.budget
    omega
  have := h.gap p near 2 (by decide) sum
  have := h.gap pr near' 2 (by decide) sum
  have := h.budget
  omega
theorem no_double : double f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have he := two_iff.mp hi
  have t := h.supply i (by omega)
  rw [he] at t
  have := (sz_mono (show B i ∩ single f ⊆ single f from inter_subset_right)).trans
    (h.pack_size h.one_pack)
  have := h.scale
  omega
theorem binary (v : V) : f v = 0 ∨ f v = 1 := by
  have no : v ∉ double f := by rw [h.no_double]; simp
  rw [two_iff] at no
  have := h.nn v
  have := h.cap v
  omega
theorem weight (v : V) : f v = bit (single f) v := by
  simp only [bit,unit_iff]
  rcases h.binary v with e|e <;> simp [e]
theorem load (v : V) : cost F f v = sz (F v ∩ single f) := by
  unfold cost
  rw [← MissingPairs.inner]
  exact sum_congr rfl fun i _ => h.weight i
theorem total : (∑ i, f i) = sz (single f) := by
  rw [h.pop,h.no_double]
  simp [sz]
theorem positions (hx : (single f).Nonempty) :
    sz (single f) = q ∨ sz (single f) = q+1 := by
  obtain ⟨v,hv⟩ := hx
  have p := h.one_pack
  have m : MaxPack B f (single f) := ⟨p,fun _ hi no => False.elim (no hi)⟩
  have t := h.demand hv
  rw [h.misses_pack p hv,erase_count hv] at t
  have := h.scale
  have lt := h.pack_size p
  have sum : (∑ i, f i) ≤ 1*q+1 := by rw [h.total,one_mul]; exact lt
  have lim := h.gap m (by omega) 1 (by decide) sum
  rw [h.no_double,show sz (∅ : Finset V) = 0 by simp [sz]] at lim
  omega
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
lemma fall_nonneg (m : ℤ) : 0 ≤ fall m := by
  by_cases h : 0 < m
  · exact mul_nonneg (by omega) (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
lemma fall_mono {m n : ℤ} (hm : 0 ≤ m) (he : m ≤ n) : fall m ≤ fall n := by
  rcases eq_or_lt_of_le he with rfl|h
  · exact le_rfl
  unfold fall
  nlinarith only [mul_nonneg (show 0 ≤ n-m by omega) (show 0 ≤ n+m-1 by omega)]
namespace Data
variable (h : Data q C F B f)
include h
lemma full (hv : v ∉ single f) : f v = 0 := by
  rw [h.weight,bit,if_neg hv]
lemma tiny (hv : v ∉ single f) : sz (B v) ≤ 2 := by
  rw [row h.toRows,h.full hv,mul_zero,h.load]
  have := h.once h.one_pack v
  omega
lemma used : (∑ i ∈ single f, cost F f i) =
    sz (single f \ holes F (single f)) := by
  simp_rw [h.load,h.indicator h.one_pack]
  rw [sum_sub_distrib,units,MissingPairs.inner]
  have := portion (single f) (holes F (single f))
  omega
lemma spill_exact (hp : sz (single f) = q) :
    (∑ i, spill B (single f) i) = 2*q + sz (single f \ holes F (single f)) := by
  have he (v : V) (hv : v ∈ single f) :
      sz (B v \ single f) = 2 + cost F f v := by
    have := portion (B v) (single f)
    rw [h.misses_pack h.one_pack hv,erase_count hv,hp,row h.toRows,unit_iff.mp hv,mul_one] at this
    omega
  rw [h.spill_total,sum_congr rfl he,sum_add_distrib,units,hp,h.used]
  ring
lemma spill_point (hp : sz (single f) = q) (v : V) :
    let a := sz (F v ∩ holes F (single f))
    let t := spill B (single f) v
    0 ≤ t ∧ t ≤ 2 ∧ fall a = 2*t+fall t ∧
      t ≤ sz (F v ∩ (holes F (single f) \ single f)) := by
  dsimp only
  have ht := spill_pos B (single f) v
  by_cases hv : v ∈ single f
  · rw [h.on_holes h.one_pack hv,spill,if_pos hv]
    exact ⟨le_rfl,by omega,by norm_num [fall],pos _⟩
  have a := h.off_holes h.one_pack hv
  rw [hp,h.full hv] at a
  have s := (sz_mono (show B v ∩ single f ⊆ B v from inter_subset_left)).trans (h.tiny hv)
  have he := portion (F v ∩ holes F (single f)) (single f)
  have eq : (F v ∩ holes F (single f)) \ single f =
      F v ∩ (holes F (single f) \ single f) := by ext; simp [and_assoc]
  rw [eq] at he
  have := (sz_mono (show (F v ∩ holes F (single f)) ∩ single f ⊆ F v ∩ single f from
    inter_subset_inter inter_subset_left Subset.rfl)).trans (h.once h.one_pack v)
  refine ⟨ht,?_,?_,?_⟩ <;> rw [spill,if_neg hv]
  · exact s
  · rw [a]; unfold fall; ring
  · omega
lemma upper_endpoint (hp : sz (single f) = q) :
    let S := single f
    let U := holes F S
    let e := sz (S \ U)
    (∑ v, fall (sz (F v ∩ U))) ≤ 3*(2*q+e) ∧
    (∑ v, fall (sz (F v ∩ U))) ≤ 2*(2*q+e) + fall (sz (U \ S)) := by
  intro S U e
  have a (v : V) (_ : v ∈ univ) : fall (sz (F v ∩ U)) ≤ 3*spill B S v := by
    obtain ⟨t,b,x,_⟩ := h.spill_point hp v
    change fall (sz (F v ∩ U)) = 2*spill B S v + fall (spill B S v) at x
    rw [x]
    unfold fall
    change 0 ≤ spill B S v at t
    change spill B S v ≤ 2 at b
    nlinarith only [mul_nonneg t (sub_nonneg.mpr b)]
  have b (v : V) (_ : v ∈ univ) : fall (sz (F v ∩ U)) ≤
      2*spill B S v + fall (sz (F v ∩ (U \ S))) := by
    obtain ⟨t,_,x,y⟩ := h.spill_point hp v
    change fall (sz (F v ∩ U)) = 2*spill B S v + fall (spill B S v) at x
    rw [x]
    exact add_le_add_right (fall_mono t y) _
  have se : (∑ i, spill B S i) = 2*q+e := h.spill_exact hp
  have ra := sum_le_sum a
  have rb := sum_le_sum b
  rw [← mul_sum,se] at ra
  rw [sum_add_distrib,← mul_sum,se,h.pairs (U \ S)] at rb
  have z : 0 ≤ ∑ i ∈ U \ S, sz (B i ∩ (U \ S)) := sum_nonneg fun _ _ => pos _
  exact ⟨ra,by linarith⟩
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
lemma force_zero {e q : ℤ} (hq : 100 ≤ q) (he : 0 ≤ e) (lep : e ≤ q)
    (a : fall (q+2) - ((q-e)^2 + 4*(e+2)) ≤ 3*(2*q+e))
    (b : fall (q+2) - ((q-e)^2 + 4*(e+2)) ≤ 2*(2*q+e)+fall (e+2)) :
    e = 0 := by
  unfold fall at a b
  have sm : e ≤ 1 := by
    by_contra! h
    have m := mul_nonneg (show 0 ≤ e-2 by omega) (show 0 ≤ q-e by omega)
    have m' := mul_nonneg (show 0 ≤ q-100 by omega) (show 0 ≤ e-1 by omega)
    linarith
  by_contra no
  have eq : e = 1 := by omega
  rw [eq] at b
  linarith
namespace Data
variable (h : Data q C F B f)
include h
theorem uncovered (hp : sz (single f) = q) : single f ⊆ holes F (single f) := by
  let S := single f
  let U := holes F S
  let e := sz (S \ U)
  have sizeS : sz S = q := hp
  have sizeU : sz U = q+2 := by
    dsimp [U,S]
    rw [h.hole_size h.one_pack,hp]
    ring
  have left : sz (U ∩ S) = q-e := by
    rw [inter_comm]
    have := portion S U
    unfold e
    omega
  have right : sz (U \ S) = e+2 := by
    have := portion U S
    omega
  have loss : (∑ i ∈ U, sz (B i ∩ U)) ≤ (q-e)^2+4*(e+2) := by
    have small : (∑ i ∈ U \ S, sz (B i)) ≤ ∑ _i ∈ U \ S, (2:ℤ) :=
      sum_le_sum fun _ hi => h.tiny (mem_sdiff.mp hi).2
    rw [units,right] at small
    have t := outside h.bs U S
    rw [left] at t
    linarith
  have lower : fall (q+2) - ((q-e)^2+4*(e+2)) ≤ ∑ v, fall (sz (F v ∩ U)) := by
    rw [h.pairs,sizeU]
    exact sub_le_sub_left loss _
  obtain ⟨a,b⟩ := h.upper_endpoint hp
  change _ ≤ 3*(2*q+e) at a
  change _ ≤ 2*(2*q+e) + fall (sz (U \ S)) at b
  rw [right] at b
  have le : e ≤ q := (sz_mono (show S \ U ⊆ S from sdiff_subset)).trans sizeS.le
  have zero := force_zero (by have := h.scale; omega) (pos _) le
    (lower.trans a) (lower.trans b)
  have empty : S \ U = ∅ := by
    apply card_eq_zero.mp
    unfold e sz at zero
    omega
  exact sdiff_eq_empty_iff_subset.mp empty
lemma clear (hp : sz (single f) = q) (v : V) (hv : v ∈ single f) :
    sz (F v ∩ single f) = 0 := (mem_filter.mp (h.uncovered hp hv)).2
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
open CycleTrace
def pad (F : V → Finset V) (P : Finset V) (k : ℤ) : Option V → Option V → ℤ
  | none, none => k
  | none, some v => bit P v
  | some v, none => bit P v
  | some v, some w => bit (F v) w
omit [Fintype V] in
lemma pad_binary (F : V → Finset V) (P : Finset V) (hk : k = 0 ∨ k = 1) :
    ∀ x y, 0 ≤ pad F P k x y ∧ pad F P k x y ≤ 1 := by
  rintro (_|x) (_|y)
  · simp only [pad]; omega
  all_goals simp only [pad,bit]; split <;> omega
lemma pad_trace (F : V → Finset V) (P : Finset V) (k : ℤ) :
    ∑ i, pad F P k i i = k + sz (loopSet F) := by
  rw [Fintype.sum_option]
  simp only [pad]
  have he (v : V) : bit (F v) v = bit (loopSet F) v := by simp [bit,loopSet]
  simp_rw [he]
  rw [MissingPairs.inner,univ_inter]
namespace Data
variable (h : Data q C F B f)
include h
lemma pad_symm (P : Finset V) (k : ℤ) : ∀ i j, pad F P k i j = pad F P k j i := by
  rintro (_|i) (_|j) <;> try rfl
  exact flip h.sym _ _
lemma pad_regular (hk : k+sz (single f) = q+1) :
    ∀ v, ∑ w, pad F (single f) k v w = q+1 := by
  rintro (_|v)
  · rw [Fintype.sum_option]
    simp only [pad,MissingPairs.inner,univ_inter,hk]
  · rw [Fintype.sum_option]
    simp only [pad,MissingPairs.inner,univ_inter,h.deg]
    rw [← h.weight v]
    ring
lemma pad_new (hk : k+sz (single f) = q+1) (v : V) :
    square (pad F (single f) k) none (some v) ≤ 1 := by
  unfold square
  rw [Fintype.sum_option]
  simp only [pad]
  have hs (x : V) : bit (F x) v = bit (F v) x := flip h.sym v x
  simp_rw [hs]
  rw [MissingPairs.restrict,univ_inter,MissingPairs.inner,inter_comm]
  have a := h.once h.one_pack v
  by_cases hv : v ∈ single f
  · rw [bit,if_pos hv,mul_one]
    by_cases h0 : k = 0
    · omega
    have := h.positions ⟨v,hv⟩
    rw [h.clear (by omega) v hv]
    omega
  · rw [bit,if_neg hv,mul_zero]
    omega
lemma pad_old (ne : v ≠ w) (k : ℤ) :
    square (pad F (single f) k) (some v) (some w) ≤ 1 := by
  unfold square
  rw [Fintype.sum_option]
  simp only [pad]
  have hs (x : V) : bit (F x) w = bit (F w) x := flip h.sym w x
  simp_rw [hs]
  rw [MissingPairs.restrict,univ_inter,MissingPairs.inner]
  have ht := thin h.toRows ne
  by_cases hv : v ∈ single f
  · by_cases hw : w ∈ single f
    · rw [h.gram,if_neg ne]
      simp [bit,hv,hw,h.one_pack.sep _ hv _ hw ne]
    · simpa [bit,hw] using ht
  · simpa [bit,hv] using ht
theorem pad_obstruction (hd : 4 ∣ q) (hx : (single f).Nonempty) : False := by
  let k := q+1-sz (single f)
  have opts := h.positions hx
  have hk : k+sz (single f) = q+1 := by unfold k; omega
  let A := pad F (single f) k
  have hs : ∀ i j, A i j = A j i := h.pad_symm _ _
  have fit : ∀ i j, i ≠ j → square A i j ≤ 1 := by
    rintro (_|i) (_|j) ne
    · exact False.elim (ne rfl)
    · exact h.pad_new hk j
    · have eq : square A (some i) none = square A none (some i) := by
        unfold square
        exact sum_congr rfl fun v _ => by rw [hs (some i) v,hs v none,mul_comm]
      rw [eq]
      exact h.pad_new hk i
    · exact h.pad_old (fun e => ne (by rw [e])) k
  have order : (Fintype.card (Option V) : ℤ) = q^2+q+3 := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,h.order]
    ring
  have tr := matrix_trace_bound (by have := h.scale; omega : 4 ≤ q) hd order
    (h.pad_regular hk) hs (pad_binary _ _ (by omega)) fit
  rw [pad_trace] at tr
  have a := h.mass
  rw [h.total] at a
  omega
end Data
end ResidualPacking
end
section
open Finset MissingPairs
namespace ResidualPacking
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F B : V → Finset V} {q C : ℤ} {f : V → ℤ}
variable {P R U : Finset V} {v w : V} {k : ℤ}
theorem regular {K T : ℤ} (h : Bounded q K F B f) (reg : ∀ i, Calm K T F B f i)
    (nn : ∀ i, 0 ≤ f i) (mass : (∑ i, f i) + sz (loopSet F) ≤ 2*q-4)
    (big : 10000*(100+46*K*T)^2 ≤ q) (scale : 10000*K*T ≤ q)
    (hd : 4 ∣ q) : ∀ i, f i = 0 := by
  have r := prepare_data h reg nn mass big scale
  intro i
  exact r.full (fun hi => r.pad_obstruction hd ⟨i,hi⟩)
end ResidualPacking
end
end

theorem OMA.disproof : ¬ (type_of% @Erdos60.erdos_60.variants.two_copies) := by
  apply Narrow.final_step
  intro V t e q K T F B f h reg nn mass big scale hd live
  have zero := ResidualPacking.regular h reg nn mass big scale hd
  obtain ⟨i,hi⟩ := live
  exact (ne_of_lt (Finset.mem_filter.mp hi).2) (zero i).symm
