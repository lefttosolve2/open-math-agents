import OMAStatements.S_mo_452066
import Mathlib

open OMA.S_mo_452066

namespace OMA.P_mo_452066

open Finset

lemma fold_sum (l : List ℕ) (f : ℕ → ℚ) (a : ℚ) :
    l.foldl (fun b j => b + f j) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => simp [ih, add_assoc]

lemma range_sum (f : ℕ → ℚ) (n : ℕ) :
    (List.range n).foldl (fun b j => b + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [fold_sum, zero_add] at ih ⊢
    simpa [List.range_succ, Finset.sum_range_succ, ih]

@[simp] lemma qi_zero (q : ℚ) : qInt q 0 = 0 := rfl

lemma qi_succ (q : ℚ) (n : ℕ) : qInt q (n + 1) = qInt q n + q^n := by
  simp only [qInt, range_sum, Finset.sum_range_succ]

@[simp] lemma qi_one (q : ℚ) : qInt q 1 = 1 := by simp [qi_succ]
@[simp] lemma qi_two (q : ℚ) : qInt q 2 = 1 + q := by simp [show 2 = 1 + 1 by rfl, qi_succ]

lemma qi_add (q : ℚ) (m n : ℕ) : qInt q (m+n) = qInt q m + q^m * qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, qi_succ, qi_succ q n, ih, pow_add]; ring

lemma qi_geom (q : ℚ) (n : ℕ) : (q - 1) * qInt q n = q^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [qi_succ, mul_add, ih, pow_succ]; ring

lemma qi_even (k : ℕ) : qInt (-1) (2*k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+2 by omega, qi_add, ih]; norm_num

lemma qi_nonneg {q : ℚ} (hq : 0 < q) (n : ℕ) : 0 ≤ qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qi_succ]; positivity

lemma qi_pos (q : ℚ) (n : ℕ) (hq : 0 < q) (hn : 1 ≤ n) : 0 < qInt q n := by
  cases n with
  | zero => omega
  | succ n => rw [qi_succ]; exact add_pos_of_nonneg_of_pos (qi_nonneg hq n) (pow_pos hq n)

lemma pm_sum (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f g k = ∑ i ∈ range (k+1), f i * g (k-i) := range_sum _ _

lemma leibniz (q : ℚ) (f g : ℕ → ℚ) (k : ℕ) :
    qDeriv q (polyMul f g) k =
      polyAdd (polyMul (qDeriv q f) g) (polyMul (qDilate q f) (qDeriv q g)) k := by
  let A := fun i => qInt q i * f i * g (k+1-i)
  let B := fun i => q^i * f i * (qInt q (k+1-i) * g (k+1-i))
  have ha : (∑ i ∈ range (k+1+1), A i) = polyMul (qDeriv q f) g k := by
    rw [Finset.sum_range_succ', pm_sum]
    simp [A, qDeriv, Nat.add_sub_add_right]
  have hb : (∑ i ∈ range (k+1+1), B i) = polyMul (qDilate q f) (qDeriv q g) k := by
    rw [Finset.sum_range_succ, pm_sum]
    simp only [B, Nat.sub_self, qi_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [qDilate, qDeriv, show k+1-i = k-i+1 by omega]
  rw [polyAdd, ← ha, ← hb, ← Finset.sum_add_distrib, qDeriv, pm_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show qInt q (k+1) = qInt q i + q^i*qInt q (k+1-i) by
    conv_lhs => rw [show k+1 = i+(k+1-i) by omega, qi_add]]
  dsimp [A, B]
  ring

lemma mon_mul_at (n k : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    polyMul (polyMonom n a) f k = if n ≤ k then a * f (k-n) else 0 := by
  rw [pm_sum]
  by_cases h : n ≤ k
  · rw [if_pos h, Finset.sum_eq_single n]
    · simp [polyMonom]
    · intro b _ hb
      simp [polyMonom, hb]
    · simp [Finset.mem_range, Nat.lt_succ_iff.mpr h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [polyMonom, show i ≠ n by omega]

@[simp] lemma mon_mul (n m : ℕ) (a b : ℚ) :
    polyMul (polyMonom n a) (polyMonom m b) = polyMonom (n+m) (a*b) := by
  funext k
  rw [mon_mul_at]
  by_cases h : n ≤ k
  · simp [polyMonom, h, show k-n = m ↔ k = n+m by omega]
  · simp [polyMonom, h, show k ≠ n+m by omega]

@[simp] lemma mon_zero (n : ℕ) : polyMonom n 0 = polyMonom 0 0 := by
  funext k
  simp [polyMonom]

@[simp] lemma mon_add (n : ℕ) (a b : ℚ) :
    polyAdd (polyMonom n a) (polyMonom n b) = polyMonom n (a+b) := by
  funext k
  by_cases h : k = n <;> simp [polyAdd, polyMonom, h]

@[simp] lemma zero_add_poly (f : ℕ → ℚ) :
    polyAdd (polyMonom 0 0) f = f := by
  funext k
  simp [polyAdd, polyMonom]

@[simp] lemma add_zero_poly (f : ℕ → ℚ) :
    polyAdd f (polyMonom 0 0) = f := by
  funext k
  simp [polyAdd, polyMonom]

@[simp] lemma deriv_const (q a : ℚ) :
    qDeriv q (polyMonom 0 a) = polyMonom 0 0 := by
  funext k
  simp [qDeriv, polyMonom]

@[simp] lemma deriv_mon (q a : ℚ) (n : ℕ) :
    qDeriv q (polyMonom (n+1) a) = polyMonom n (qInt q (n+1)*a) := by
  funext k
  by_cases h : k = n <;> simp [qDeriv, polyMonom, h]

@[simp] lemma dilate_mon (q a : ℚ) (n : ℕ) :
    qDilate q (polyMonom n a) = polyMonom n (q^n*a) := by
  funext k
  by_cases h : k = n <;> simp [qDilate, polyMonom, h]

lemma iter (q : ℚ) (d : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    qDerivIter q d f k = qDerivIter q d (fun _ => 1) k * f (k+d) := by
  induction d generalizing k with
  | zero => simp [qDerivIter]
  | succ d ih =>
    simp only [qDerivIter, qDeriv]
    nth_rw 1 [ih]
    rw [show k+1+d = k+(d+1) by omega, mul_assoc]

lemma iter_one (q : ℚ) (d : ℕ) :
    qDerivIter q d (fun _ => 1) 0 = qFact q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h (m : ℕ) (f : ℕ → ℚ) (k : ℕ) :
        qDerivIter q (m+1) f k = qDerivIter q m (qDeriv q f) k := by
      induction m generalizing k with
      | zero => rfl
      | succ m hm =>
        change qInt q (k+1) * qDerivIter q (m+1) f (k+1) =
          qInt q (k+1) * qDerivIter q m (qDeriv q f) (k+1)
        rw [hm]
    rw [h, iter, ih, qFact]
    simp [qDeriv, mul_comm]

end OMA.P_mo_452066

open OMA.P_mo_452066

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_452066.main := by
  refine ⟨⟨qi_geom, ?_, qi_even, qi_pos, ?_, leibniz⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih => simp [qi_succ, ih]
  · intro q n k
    simp
  · intro q
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      rcases j with _ | _ | j <;>
        simp [qOpMul, qOpScale, qOpLeftD, qOpAdd, List.getD]
    · intro f k
      simp [qOpApply, polyAdd, mon_mul_at, qDeriv, polyMonom, qDilate]
      cases k with
      | zero => simp
      | succ k =>
        simp
        calc
          _ = (1 + (q-1)*qInt q (k+1)) * f (k+1) := by ring
          _ = _ := by rw [qi_geom]; ring
    · intro j k
      rcases j with _ | _ | j <;>
        simp [qOpMul, qOpScale, qOpLeftD, qOpAdd, List.getD, mul_comm]
    · intro j k
      rcases j with _ | _ | _ | j <;>
        simp [qOpMul, qOpScale, qOpLeftD, qOpAdd, List.getD, mul_comm]
  · rintro ⟨x, d, h⟩
    ring_nf at h
    norm_num at h
  · intro q hq
    have h : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    refine ⟨1, (1-q)⁻¹, ?_, ?_⟩ <;> field_simp <;> ring
  · intro q hq
    have hp (d : ℕ) : 0 < qFact q d := by
      induction d with
      | zero => norm_num [qFact]
      | succ d ih => exact mul_pos (qi_pos q (d+1) hq (by omega)) ih
    refine ⟨hp, ?_⟩
    intro d f hf hz
    refine ⟨?_, mul_ne_zero (ne_of_gt (hp d)) hf⟩
    intro k
    rw [iter]
    cases k with
    | zero => simp [iter_one, polyMonom]
    | succ k => simp [polyMonom, hz _ (by omega : d < k+1+d)]
  · intro j k
    rcases j with _ | _ | j <;>
      norm_num [qOpMul, qOpScale, qOpLeftD, qOpAdd, List.getD]
  · intro j k
    rcases j with _ | _ | _ | j <;>
      norm_num [qOpMul, qOpScale, qOpLeftD, qOpAdd, List.getD]
  · intro f k
    simp only [qDerivIter, qDeriv]
    by_cases h : k % 2 = 0
    · rw [show k+1+1 = 2*(k/2+1) by omega, qi_even]
      ring
    · rw [show k+1 = 2*(k/2+1) by omega, qi_even]
      ring
  · intro k f hz
    constructor <;> intro i hi
    · rw [mon_mul_at]
      split
      · simp [hz _ (by omega : i-1 < 2*k)]
      · rfl
    · unfold qDeriv
      by_cases h : i+1 < 2*k
      · simp [hz _ h]
      · rw [show i+1 = 2*k by omega, qi_even, zero_mul]
