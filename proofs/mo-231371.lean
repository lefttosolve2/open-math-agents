import OMAStatements.S_mo_231371
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_mo_231371
open Finset intervalIntegral

namespace OMA.P_mo_231371

lemma splitSum (f : ℕ → ℂ) (u n : ℕ) (h : ∀ i > n, f i = 0) :
    (∑ i ∈ Icc 1 u, f i) + (∑ i ∈ Icc (u+1) n, f i) = ∑ i ∈ Icc 1 n, f i := by
  have h1 : (∑ i ∈ (Icc 1 n).filter (· ≤ u), f i) = ∑ i ∈ Icc 1 u, f i := by
    apply sum_subset
    · intro i hi; simp only [mem_filter, mem_Icc] at hi ⊢; omega
    · intro i hi hn
      simp only [mem_filter, mem_Icc] at hi hn
      apply h; omega
  have h2 : (Icc 1 n).filter (fun i => ¬ i ≤ u) = Icc (u+1) n := by
    ext i; simp only [mem_filter, mem_Icc]; omega
  rw [← h1, ← h2, sum_filter_add_sum_filter_not]

lemma row (a b : ℕ → ℂ) (n i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    (∑ j ∈ Icc 1 n, if i*j ∣ n then a i * b j else 0) =
      if i ∣ n then a i * (∑ j ∈ Icc 1 (n/i), if j ∣ n/i then b j else 0) else 0 := by
  by_cases hd : i ∣ n
  · rw [if_pos hd, mul_sum]
    simp_rw [← Nat.dvd_div_iff_mul_dvd hd, mul_ite, mul_zero]
    symm
    apply sum_subset
    · intro j hj; simp only [mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans (Nat.div_le_self ..)⟩
    · intro j hj hj'
      have hp : 0 < n/i := Nat.div_pos (Nat.le_of_dvd hn hd) hi
      have hnd : ¬ j ∣ n/i := by
        intro h; have := Nat.le_of_dvd hp h
        simp only [mem_Icc] at hj hj'; omega
      simp [hnd]
  · rw [if_neg hd]
    apply sum_eq_zero
    intro j hj
    exact if_neg (fun h => hd (dvd_trans (dvd_mul_right i j) h))

set_option maxHeartbeats 1000000 in
lemma vaughan (A M L : ℕ → ℂ) (U V n : ℕ)
    (hM : ∀ m, 1 ≤ m → (∑ d ∈ Icc 1 m, if d ∣ m then M d else 0) = if m = 1 then 1 else 0)
    (hL : ∀ m, 1 ≤ m → (∑ d ∈ Icc 1 m, if d ∣ m then A d else 0) = L m)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : V < n) :
    A n = (∑ d ∈ Icc 1 U, if d ∣ n then M d * L (n/d) else 0) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, if d*l ∣ n then M d * A l else 0) +
      (∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc (V+1) n, if d*l ∣ n then M d * A l else 0) := by
  let K := fun d l : ℕ => if d*l ∣ n then M d * A l else 0
  have np : 0 < n := by omega
  have kzero : ∀ d l, (0 < d ∧ 0 < l) → (n < d ∨ n < l) → K d l = 0 := by
    intro d l h h'
    apply if_neg
    intro hd
    have := Nat.le_of_dvd np hd
    rcases h' with h' | h' <;> nlinarith
  have r : ∀ d, 0 < d → (∑ l ∈ Icc 1 n, K d l) =
      if d ∣ n then M d * L (n/d) else 0 := by
    intro d hd
    rw [show (∑ l ∈ Icc 1 n, K d l) = _ from row M A n d np hd]
    split_ifs with h
    · rw [hL _ (Nat.div_pos (Nat.le_of_dvd np h) hd)]
    · rfl
  have c : ∀ l, 0 < l → (∑ d ∈ Icc 1 n, K d l) = if l = n then A l else 0 := by
    intro l hl
    simp only [K, mul_comm _ l, mul_comm (M _)]
    rw [row A M n l np hl]
    by_cases h : l ∣ n
    · rw [if_pos h, hM _ (Nat.div_pos (Nat.le_of_dvd np h) hl)]
      have he : n/l = 1 ↔ l = n := by
        constructor
        · intro e; have := Nat.div_mul_cancel h; rw [e, one_mul] at this; exact this
        · intro e; subst l; exact Nat.div_self np
      simp [mul_ite, he]
    · have hne : l ≠ n := fun e => h (e ▸ dvd_rfl)
      simp [h, hne]
  have total : (∑ d ∈ Icc 1 n, ∑ l ∈ Icc 1 n, K d l) = A n := by
    rw [sum_comm]
    calc
      _ = ∑ l ∈ Icc 1 n, if l = n then A l else 0 := sum_congr rfl fun l hl => c l (mem_Icc.mp hl).1
      _ = A n := by simp [Nat.ne_of_gt np]
  have small : (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 n, K d l) =
      ∑ d ∈ Icc 1 U, if d ∣ n then M d * L (n/d) else 0 :=
    sum_congr rfl fun d hd => r d (mem_Icc.mp hd).1
  have col : (∑ d ∈ Icc 1 n, ∑ l ∈ Icc 1 V, K d l) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    rw [c l (mem_Icc.mp hl).1, if_neg (by have := (mem_Icc.mp hl).2; omega)]
  have h1 := splitSum (fun d => ∑ l ∈ Icc 1 n, K d l) U n
    (fun d hd => sum_eq_zero fun l hl => kzero d l ⟨by omega, (mem_Icc.mp hl).1⟩ (Or.inl hd))
  have h2 := splitSum (fun d => ∑ l ∈ Icc 1 V, K d l) U n
    (fun d hd => sum_eq_zero fun l hl => kzero d l ⟨by omega, (mem_Icc.mp hl).1⟩ (Or.inl hd))
  have h3 : (∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc 1 V, K d l) +
      (∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc (V+1) n, K d l) =
      ∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc 1 n, K d l := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d hd => splitSum (K d) V n
      (fun l hl => kzero d l ⟨by have := (mem_Icc.mp hd).1; omega, by omega⟩ (Or.inr hl))
  rw [total, small] at h1
  rw [col] at h2
  change A n = _ - (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, K d l) + _
  linear_combination -h1 + h2 - h3

lemma ecadd (x y : ℝ) : eChar (x+y) = eChar x * eChar y := by
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma ecnorm (x : ℝ) : ‖eChar x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ecconj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj]; simp
  have ht : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
  rw [ht] <;> congr 1 <;> ring

lemma eccont : Continuous eChar := by unfold eChar; fun_prop

lemma ecint (k : ℤ) : (∫ x in (0:ℝ)..1, eChar ((k:ℝ)*x)) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h, eChar]
  · have hp : (2 * (Real.pi:ℂ) * k * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast h)) Complex.I_ne_zero
    have hh : (fun x : ℝ => eChar ((k:ℝ)*x)) =
        fun x : ℝ => Complex.exp ((2 * (Real.pi:ℂ) * k * Complex.I) * (x:ℂ)) := by
      funext x; unfold eChar; congr 1; push_cast; ring
    rw [hh, integral_exp_mul_complex hp]
    have he : Complex.exp (2 * (Real.pi:ℂ) * k * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> ring
    simp [h, he]

set_option maxHeartbeats 1000000 in
lemma pairint (s t : Finset ℕ) (a b : ℕ → ℂ) (w : ℕ) :
    (∫ x in (0:ℝ)..1, (∑ i ∈ s, a i * eChar ((i:ℝ)*x)) *
       starRingEnd ℂ (∑ j ∈ t, b j * eChar ((j:ℝ)*x)) * eChar ((w:ℝ)*x)) =
      ∑ i ∈ s, if i+w ∈ t then a i * starRingEnd ℂ (b (i+w)) else 0 := by
  have hh : ∀ x : ℝ, (∑ i ∈ s, a i * eChar ((i:ℝ)*x)) *
       starRingEnd ℂ (∑ j ∈ t, b j * eChar ((j:ℝ)*x)) * eChar ((w:ℝ)*x) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * starRingEnd ℂ (b j)) * eChar (((i:ℝ)+w-j)*x) := by
    intro x
    simp only [map_sum, map_mul, ecconj, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro j hj
    rw [show ((i:ℝ)+w-j)*x = (i:ℝ)*x + -((j:ℝ)*x) + (w:ℝ)*x by ring, ecadd, ecadd]
    ring
  simp_rw [hh]
  rw [integral_finsetSum]
  · apply sum_congr rfl; intro i hi
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      have hfun : ∀ j : ℕ, (∫ x in (0:ℝ)..1, eChar (((i:ℝ)+w-j)*x)) =
          if i+w = j then 1 else 0 := by
        intro j
        have he : ((i:ℤ)+w-j = 0) ↔ i+w = j := by omega
        calc
          _ = ∫ x in (0:ℝ)..1, eChar (((((i:ℤ)+w-j):ℤ):ℝ)*x) := by push_cast; rfl
          _ = _ := by simpa only [he] using ecint ((i:ℤ)+w-j)
      simp_rw [hfun, mul_ite, mul_one, mul_zero]
      simp
    · intro j hj; apply Continuous.intervalIntegrable; exact continuous_const.mul (eccont.comp (by fun_prop))
  · intro i hi; apply Continuous.intervalIntegrable
    exact continuous_finset_sum _ fun j hj => continuous_const.mul (eccont.comp (by fun_prop))

lemma geometric (N : ℕ) (α : ℝ) (h : Real.sin (Real.pi*α) ≠ 0) :
    ‖∑ n ∈ Icc 1 N, eChar ((n:ℝ)*α)‖ ≤ min (N:ℝ) (1/|Real.sin (Real.pi*α)|) := by
  apply le_min
  · simpa using norm_sum_le (Icc 1 N) (fun n => eChar ((n:ℝ)*α))
  · let z := eChar α
    have hz : ‖z‖ = 1 := ecnorm _
    have hd : ‖z-1‖ = 2 * |Real.sin (Real.pi*α)| := by
      unfold z eChar
      rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      congr 2; ring
    have hne : z ≠ 1 := by
      intro e; rw [e, sub_self, norm_zero] at hd
      exact h (by simpa using hd.symm)
    have hp (n : ℕ) : eChar ((n:ℝ)*α) = z^n := by
      unfold z eChar; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hp]
    rw [← show Ico 1 (N+1) = Icc 1 N by ext i; simp only [mem_Ico, mem_Icc]; omega,
      geom_sum_Ico hne (by omega), norm_div, hd]
    apply (div_le_iff₀ (by positivity : 0 < 2 * |Real.sin (Real.pi*α)|)).2
    have hnum := norm_sub_le (z^(N+1)) (z^1)
    rw [norm_pow, norm_pow, hz, one_pow, one_pow] at hnum
    have hcancel : 1 / |Real.sin (Real.pi*α)| * (2 * |Real.sin (Real.pi*α)|) = 2 := by
      field_simp [abs_ne_zero.mpr h]
    rw [hcancel]
    norm_num at hnum
    simpa only [pow_one] using hnum

end OMA.P_mo_231371

open OMA.P_mo_231371

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_231371.main := by
  refine ⟨vaughan, ?_, geometric, ?_⟩
  · intro A w X α
    let a := fun i : ℕ => (A i:ℂ) * eChar ((i:ℝ)*α)
    have hS (x : ℝ) : expSumS A X (α+x) = ∑ i ∈ Icc 1 X, a i * eChar ((i:ℝ)*x) := by
      unfold expSumS
      apply sum_congr rfl; intro i hi
      rw [mul_add, ecadd, mul_assoc]
    simp_rw [hS, expSumS]
    rw [pairint]
    unfold expSumT
    apply sum_congr rfl; intro i hi
    have hm : i+w ∈ Icc 1 (X+w) := by simp only [mem_Icc] at hi ⊢; omega
    simp [hm, a, Complex.ofReal_mul]; ring
  · intro A w X α
    constructor
    · unfold expSumT
      have h := norm_sum_le (Icc 1 X) (fun i => ((A i*A (i+w):ℝ):ℂ) * eChar ((i:ℝ)*α))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ecnorm, mul_one, abs_mul] at h
      have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun i => |A i|) (fun i => |A (i+w)|)
      simp only [sq_abs] at hc
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc
    · let a := fun i : ℕ => ((A i*A (i+w):ℝ):ℂ)
      have he (x : ℝ) : ((‖expSumT A w X x‖ ^ 2 : ℝ):ℂ) =
          expSumT A w X x * starRingEnd ℂ (expSumT A w X x) * eChar (0*x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [eChar]
      apply Complex.ofReal_injective
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [he]
      change (∫ x in (0:ℝ)..1, (∑ i ∈ Icc 1 X, a i * eChar ((i:ℝ)*x)) *
        starRingEnd ℂ (∑ j ∈ Icc 1 X, a j * eChar ((j:ℝ)*x)) * eChar (0*x)) = _
      have hp := pairint (Icc 1 X) (Icc 1 X) a a 0
      simp only [Nat.cast_zero, add_zero] at hp
      rw [hp, Complex.ofReal_sum]
      apply sum_congr rfl; intro i hi
      simp [hi, a, pow_two, Complex.ofReal_mul]
