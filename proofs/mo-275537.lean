import OMAStatements.S_mo_275537
import Mathlib

namespace M27

open MeasureTheory Finset Real OMA.S_mo_275537
abbrev rS := @rademacherSign
open scoped ENNReal NNReal

lemma rSms {n : ℕ} (ε : Fin n → Bool) (k : Fin n) :
    rS ε k * rS ε k = 1 := by
  unfold rS rademacherSign
  cases ε k <;> norm_num

def fFn {n : ℕ} (j : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  Function.update ε j (!ε j)

def fEq {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := fFn j
  invFun := fFn j
  left_inv ε := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [fFn]
    · simp [fFn, Function.update_of_ne hk]
  right_inv ε := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [fFn]
    · simp [fFn, Function.update_of_ne hk]

lemma rSfs {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    rS (fEq j ε) j = -rS ε j := by
  change rS (fFn j ε) j = -rS ε j
  unfold rS rademacherSign fFn
  simp only [Function.update_self]
  cases ε j <;> norm_num

lemma rSfn {n : ℕ} {j k : Fin n} (hk : k ≠ j) (ε : Fin n → Bool) :
    rS (fEq j ε) k = rS ε k := by
  change rS (fFn j ε) k = rS ε k
  unfold rS rademacherSign fFn
  simp [Function.update_of_ne hk]

lemma cfb (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp

lemma asm {n : ℕ} (i j : Fin n) :
    (∑ ε : Fin n → Bool,
        rS ε i * rS ε j) / (2 : ℝ) ^ n =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    simp_rw [rSms, sum_const, card_univ, nsmul_eq_mul, mul_one,
      cfb]
    exact div_self (by positivity)
  · rw [if_neg hij]
    have hsum :
        ∑ ε : Fin n → Bool,
          rS ε i * rS ε j = 0 := by
      have h1 :
          ∑ ε : Fin n → Bool,
            rS ε i * rS ε j =
          ∑ ε : Fin n → Bool,
            -(rS ε i * rS ε j) := by
        conv_lhs => rw [← Equiv.sum_comp (fEq i)]
        refine sum_congr rfl fun ε _ => ?_
        rw [rSfs, rSfn (Ne.symm hij)]
        ring
      rw [sum_neg_distrib] at h1
      linarith
    rw [hsum, zero_div]

lemma ssm4z {n : ℕ} {i j k l m : Fin n}
    (hneg : ∀ ε : Fin n → Bool,
      rS (fEq m ε) i *
        rS (fEq m ε) j *
        rS (fEq m ε) k *
        rS (fEq m ε) l =
      -(rS ε i *
        rS ε j *
        rS ε k *
        rS ε l)) :
    ∑ ε : Fin n → Bool,
      rS ε i *
        rS ε j *
        rS ε k *
        rS ε l = 0 := by
  have h1 :
      ∑ ε : Fin n → Bool,
        rS ε i *
          rS ε j *
          rS ε k *
          rS ε l =
      ∑ ε : Fin n → Bool,
        -(rS ε i *
          rS ε j *
          rS ε k *
          rS ε l) := by
    conv_lhs => rw [← Equiv.sum_comp (fEq m)]
    exact sum_congr rfl fun ε _ => hneg ε
  rw [sum_neg_distrib] at h1
  linarith

lemma asm4 {n : ℕ} (i j k l : Fin n) :
    (∑ ε : Fin n → Bool,
        rS ε i *
          rS ε j *
          rS ε k *
          rS ε l) / (2 : ℝ) ^ n =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  by_cases h : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · rw [if_pos h]
    have hprod : ∀ ε : Fin n → Bool,
        rS ε i *
          rS ε j *
          rS ε k *
          rS ε l = 1 := by
      intro ε
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [rSms, one_mul, rSms]
      · calc
          rS ε i * rS ε j *
              rS ε i * rS ε j
            = (rS ε i * rS ε i) *
              (rS ε j * rS ε j) := by ring
          _ = 1 := by rw [rSms, rSms, mul_one]
      · calc
          rS ε i * rS ε j *
              rS ε j * rS ε i
            = (rS ε i * rS ε i) *
              (rS ε j * rS ε j) := by ring
          _ = 1 := by rw [rSms, rSms, mul_one]
    simp_rw [hprod, sum_const, card_univ, nsmul_eq_mul, mul_one, cfb]
    exact div_self (by positivity)
  · rw [if_neg h]
    suffices hsum :
        ∑ ε : Fin n → Bool,
          rS ε i *
            rS ε j *
            rS ε k *
            rS ε l = 0 by
      rw [hsum, zero_div]
    by_cases hij : i = j
    · subst hij
      have hkl : k ≠ l := fun hkl => h (Or.inl ⟨rfl, hkl⟩)
      by_cases hki : k = i
      · subst hki
        refine ssm4z (m := l) fun ε => ?_
        rw [rSfn hkl, rSfs]
        ring
      · refine ssm4z (m := k) fun ε => ?_
        rw [rSfn (Ne.symm hki), rSfs,
          rSfn (Ne.symm hkl)]
        ring
    · by_cases hik : i = k
      · subst hik
        have hjl : j ≠ l := fun hjl => h (Or.inr (Or.inl ⟨rfl, hjl⟩))
        by_cases hli : l = i
        · subst hli
          refine ssm4z (m := j) fun ε => ?_
          rw [rSfn hij, rSfs]
          ring
        · refine ssm4z (m := l) fun ε => ?_
          rw [rSfn (Ne.symm hli), rSfn hjl,
            rSfs]
          ring
      · by_cases hil : i = l
        · subst hil
          have hjk : j ≠ k := fun hjk => h (Or.inr (Or.inr ⟨rfl, hjk⟩))
          by_cases hki : k = i
          · subst hki
            refine ssm4z (m := j) fun ε => ?_
            rw [rSfn hij, rSfs]
            ring
          · refine ssm4z (m := k) fun ε => ?_
            rw [rSfn (Ne.symm hki), rSfn hjk,
              rSfs]
            ring
        · refine ssm4z (m := i) fun ε => ?_
          rw [rSfs, rSfn (Ne.symm hij),
            rSfn (Ne.symm hik), rSfn (Ne.symm hil)]
          ring

lemma arsq {n : ℕ} (a : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, (∑ k : Fin n, rS ε k * a k) ^ 2) /
        (2 : ℝ) ^ n =
      ∑ k : Fin n, a k ^ 2 := by
  have hsq : ∀ ε : Fin n → Bool,
      (∑ k : Fin n, rS ε k * a k) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (a i * a j) * (rS ε i * rS ε j) := by
    intro ε
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hsq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  have hinner :
      ∑ j : Fin n,
        (∑ ε : Fin n → Bool,
          a i * a j * (rS ε i * rS ε j)) /
          (2 : ℝ) ^ n =
      ∑ j : Fin n, if i = j then a i * a j else 0 := by
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, mul_div_assoc, asm]
    split_ifs <;> ring
  rw [hinner]
  simp [sq]

lemma if4e {n : ℕ} (i j k l : Fin n) :
    (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) =
      (if i = j ∧ k = l then 1 else 0) +
      (if i = k ∧ j = l then 1 else 0) +
      (if i = l ∧ j = k then 1 else 0) -
      2 * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> by_cases h3 : i = k <;>
    by_cases h4 : j = l <;> by_cases h5 : i = l <;> by_cases h6 : j = k <;>
    (simp_all; try grind)

lemma arsms {n : ℕ} (u v : Fin n → ℝ) :
    (∑ ε : Fin n → Bool,
        (∑ i : Fin n, rS ε i * u i) ^ 2 *
        (∑ k : Fin n, rS ε k * v k) ^ 2) / (2 : ℝ) ^ n ≤
      3 * (∑ i : Fin n, u i ^ 2) * (∑ k : Fin n, v k ^ 2) := by
  have hexp : ∀ ε : Fin n → Bool,
      (∑ i : Fin n, rS ε i * u i) ^ 2 *
        (∑ k : Fin n, rS ε k * v k) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (u i * u j * v k * v l) *
          (rS ε i * rS ε j *
           rS ε k * rS ε l) := by
    intro ε
    rw [sq, sq]
    have hA : (∑ i : Fin n, rS ε i * u i) *
        (∑ j : Fin n, rS ε j * u j) =
        ∑ i : Fin n, ∑ j : Fin n,
          (rS ε i * u i) *
          (rS ε j * u j) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    have hB : (∑ k : Fin n, rS ε k * v k) *
        (∑ l : Fin n, rS ε l * v l) =
        ∑ k : Fin n, ∑ l : Fin n,
          (rS ε k * v k) *
          (rS ε l * v l) := by
      rw [sum_mul]
      exact sum_congr rfl fun k _ => mul_sum _ _ _
    rw [hA, hB, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  have havg :
      (∑ ε : Fin n → Bool,
          (∑ i : Fin n, rS ε i * u i) ^ 2 *
          (∑ k : Fin n, rS ε k * v k) ^ 2) / (2 : ℝ) ^ n =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (u i * u j * v k * v l) *
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) := by
    simp_rw [hexp]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, mul_div_assoc, asm4]
  rw [havg]
  simp_rw [if4e, mul_sub, mul_add]
  simp_rw [sum_sub_distrib, sum_add_distrib]
  have hT1 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        u i * u j * v k * v l * (if i = j ∧ k = l then (1 : ℝ) else 0) =
      (∑ i : Fin n, u i ^ 2) * (∑ k : Fin n, v k ^ 2) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have h1 : ∀ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          u i * u j * v k * v l * (if i = j ∧ k = l then (1 : ℝ) else 0)) =
        if i = j then ∑ k : Fin n, u i ^ 2 * v k ^ 2 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine sum_congr rfl fun k _ => ?_
        simp [sq, mul_assoc]
      · rw [if_neg hij]
        simp [hij]
    simp_rw [h1]
    simp
  have hT2 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        u i * u j * v k * v l * (if i = k ∧ j = l then (1 : ℝ) else 0) =
      (∑ i : Fin n, u i * v i) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 : ∀ k : Fin n,
        (∑ l : Fin n, u i * u j * v k * v l * (if i = k ∧ j = l then (1 : ℝ) else 0)) =
        if i = k then (u i * v i) * (u j * v j) else 0 := by
      intro k
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl]
        simp only [true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
          ↓reduceIte]
        ring
      · rw [if_neg hik]
        simp [hik]
    simp_rw [h1]
    simp
  have hT3 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        u i * u j * v k * v l * (if i = l ∧ j = k then (1 : ℝ) else 0) =
      (∑ i : Fin n, u i * v i) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 : ∀ k : Fin n,
        (∑ l : Fin n, u i * u j * v k * v l * (if i = l ∧ j = k then (1 : ℝ) else 0)) =
        if j = k then (u i * v i) * (u j * v j) else 0 := by
      intro k
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl]
        simp only [and_true, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
          ↓reduceIte]
        ring
      · rw [if_neg hjk]
        simp [hjk]
    simp_rw [h1]
    simp
  have hT4 :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        u i * u j * v k * v l * (2 * (if i = j ∧ j = k ∧ k = l then (1 : ℝ) else 0)) := by
    refine sum_nonneg fun i _ =>
      sum_nonneg fun j _ =>
      sum_nonneg fun k _ =>
      sum_nonneg fun l _ => ?_
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩
      have hsq : u i * u i * v i * v i * (2 * 1) = 2 * (u i * v i) ^ 2 := by ring
      rw [hsq]
      positivity
    · simp
  rw [hT1, hT2, hT3]
  have hcs : (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ u v
  linarith

lemma acsq {n : ℕ} (z : Fin n → ℂ) :
    (∑ ε : Fin n → Bool, ‖∑ k : Fin n, rS ε k • z k‖ ^ 2) /
        (2 : ℝ) ^ n =
      ∑ k : Fin n, ‖z k‖ ^ 2 := by
  have hnorm : ∀ ε : Fin n → Bool,
      ‖∑ k : Fin n, rS ε k • z k‖ ^ 2 =
        (∑ k : Fin n, rS ε k * (z k).re) ^ 2 +
        (∑ k : Fin n, rS ε k * (z k).im) ^ 2 := by
    intro ε
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.re_sum, Complex.im_sum, sq]
  simp_rw [hnorm, sum_add_distrib, add_div, arsq, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

lemma acp4 {n : ℕ} (z : Fin n → ℂ) :
    (∑ ε : Fin n → Bool, ‖∑ k : Fin n, rS ε k • z k‖ ^ 4) /
        (2 : ℝ) ^ n ≤
      3 * (∑ k : Fin n, ‖z k‖ ^ 2) ^ 2 := by
  let a : Fin n → ℝ := fun k => (z k).re
  let b : Fin n → ℝ := fun k => (z k).im
  have h4 : ∀ ε : Fin n → Bool,
      ‖∑ k : Fin n, rS ε k • z k‖ ^ 4 =
        (∑ k : Fin n, rS ε k * a k) ^ 2 *
          (∑ k : Fin n, rS ε k * a k) ^ 2 +
        2 * ((∑ k : Fin n, rS ε k * a k) ^ 2 *
          (∑ k : Fin n, rS ε k * b k) ^ 2) +
        (∑ k : Fin n, rS ε k * b k) ^ 2 *
          (∑ k : Fin n, rS ε k * b k) ^ 2 := by
    intro ε
    have h2 : ‖∑ k : Fin n, rS ε k • z k‖ ^ 2 =
        (∑ k : Fin n, rS ε k * a k) ^ 2 +
        (∑ k : Fin n, rS ε k * b k) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [a, b, Complex.re_sum, Complex.im_sum, sq]
    calc
      ‖∑ k : Fin n, rS ε k • z k‖ ^ 4
        = (‖∑ k : Fin n, rS ε k • z k‖ ^ 2) ^ 2 := by ring
      _ = ((∑ k : Fin n, rS ε k * a k) ^ 2 +
            (∑ k : Fin n, rS ε k * b k) ^ 2) ^ 2 := by rw [h2]
      _ = _ := by ring
  simp_rw [h4, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  have hAA := arsms a a
  have hAB := arsms a b
  have hBB := arsms b b
  have hS : ∑ k : Fin n, ‖z k‖ ^ 2 = (∑ k : Fin n, a k ^ 2) + (∑ k : Fin n, b k ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hS]
  nlinarith

lemma kCx {n : ℕ} (z : Fin n → ℂ) :
    sqrt (∑ k : Fin n, ‖z k‖ ^ 2) ≤
      sqrt 3 *
        ((∑ ε : Fin n → Bool, ‖∑ k : Fin n, rS ε k • z k‖) /
          (2 : ℝ) ^ n) := by
  let R : (Fin n → Bool) → ℝ := fun ε => ‖∑ k : Fin n, rS ε k • z k‖
  have hR : ∀ ε, 0 ≤ R ε := fun ε => norm_nonneg _
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by positivity
  let E1 : ℝ := (∑ ε : Fin n → Bool, R ε) / N
  let E2 : ℝ := (∑ ε : Fin n → Bool, R ε ^ 2) / N
  let E3 : ℝ := (∑ ε : Fin n → Bool, R ε ^ 3) / N
  let E4 : ℝ := (∑ ε : Fin n → Bool, R ε ^ 4) / N
  have hE1_nn : 0 ≤ E1 := div_nonneg (sum_nonneg fun ε _ => hR ε) hN.le
  have hE2_eq : E2 = ∑ k : Fin n, ‖z k‖ ^ 2 := acsq z
  have hE2_nn : 0 ≤ E2 := div_nonneg (sum_nonneg fun ε _ => sq_nonneg (R ε)) hN.le
  have hE4_le : E4 ≤ 3 * E2 ^ 2 := by
    rw [hE2_eq]
    exact acp4 z
  have hcs1_sum :
      (∑ ε : Fin n → Bool, R ε ^ 2) ^ 2 ≤
        (∑ ε : Fin n → Bool, R ε) * (∑ ε : Fin n → Bool, R ε ^ 3) := by
    have h := sum_mul_sq_le_sq_mul_sq univ
      (fun ε => sqrt (R ε)) (fun ε => R ε * sqrt (R ε))
    have hL : (∑ ε : Fin n → Bool, sqrt (R ε) * (R ε * sqrt (R ε))) =
        ∑ ε : Fin n → Bool, R ε ^ 2 := by
      refine sum_congr rfl fun ε _ => ?_
      have hsq : sqrt (R ε) * sqrt (R ε) = R ε := mul_self_sqrt (hR ε)
      nlinarith
    have hR1 : (∑ ε : Fin n → Bool, sqrt (R ε) ^ 2) = ∑ ε : Fin n → Bool, R ε := by
      refine sum_congr rfl fun ε _ => sq_sqrt (hR ε)
    have hR2 : (∑ ε : Fin n → Bool, (R ε * sqrt (R ε)) ^ 2) = ∑ ε : Fin n → Bool, R ε ^ 3 := by
      refine sum_congr rfl fun ε _ => ?_
      rw [mul_pow, sq_sqrt (hR ε)]
      ring
    rwa [hL, hR1, hR2] at h
  have hcs2_sum :
      (∑ ε : Fin n → Bool, R ε ^ 3) ^ 2 ≤
        (∑ ε : Fin n → Bool, R ε ^ 2) * (∑ ε : Fin n → Bool, R ε ^ 4) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun ε => R ε) (fun ε => R ε ^ 2)
    have hL : (∑ ε : Fin n → Bool, R ε * R ε ^ 2) = ∑ ε : Fin n → Bool, R ε ^ 3 := by
      refine sum_congr rfl fun ε _ => by ring
    have hR2 : (∑ ε : Fin n → Bool, (R ε ^ 2) ^ 2) = ∑ ε : Fin n → Bool, R ε ^ 4 := by
      refine sum_congr rfl fun ε _ => by ring
    rwa [hL, hR2] at h
  have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
    dsimp only [E1, E2, E3]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs1_sum (sq_nonneg N)
  have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
    dsimp only [E2, E3, E4]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs2_sum (sq_nonneg N)
  have hE2_le : E2 ≤ 3 * E1 ^ 2 := by
    rcases eq_or_lt_of_le hE2_nn with hzero | hpos
    · rw [← hzero]
      positivity
    · have h4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
        calc
          E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
          _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg E2) hcs1 2
          _ = E1 ^ 2 * E3 ^ 2 := by ring
          _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg E1)
      have h4' : E2 ^ 4 ≤ 3 * E1 ^ 2 * E2 ^ 3 := by
        calc
          E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := h4
          _ ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE4_le hE2_nn) (sq_nonneg E1)
          _ = 3 * E1 ^ 2 * E2 ^ 3 := by ring
      have hE2_3 : 0 < E2 ^ 3 := pow_pos hpos 3
      nlinarith
  rw [← hE2_eq]
  calc
    sqrt E2 ≤ sqrt (3 * E1 ^ 2) := sqrt_le_sqrt hE2_le
    _ = sqrt 3 * sqrt (E1 ^ 2) := sqrt_mul (by norm_num) (E1 ^ 2)
    _ = sqrt 3 * E1 := by rw [sqrt_sq hE1_nn]

lemma cmwdr {K : Type*} [MeasurableSpace K]
    {n : ℕ} (μ : Fin n → ComplexMeasure K) :
    ∃ (ν : Measure K) (f : Fin n → K → ℂ),
      IsFiniteMeasure ν ∧
      (∀ k : Fin n, Integrable (f k) ν) ∧
      (∀ k : Fin n, ν.withDensityᵥ (f k) = μ k) := by
  let ν : Measure K :=
    ∑ k : Fin n, ((μ k).re.totalVariation + (μ k).im.totalVariation)
  have hfin : IsFiniteMeasure ν := inferInstance
  let f : Fin n → K → ℂ := fun k x =>
    ((μ k).re.rnDeriv ν x : ℂ) + Complex.I * ((μ k).im.rnDeriv ν x : ℂ)
  have hf_int : ∀ k : Fin n, Integrable (f k) ν := by
    intro k
    have hre : Integrable ((μ k).re.rnDeriv ν) ν := SignedMeasure.integrable_rnDeriv _ _
    have him : Integrable ((μ k).im.rnDeriv ν) ν := SignedMeasure.integrable_rnDeriv _ _
    exact (Complex.ofRealCLM.integrable_comp hre).add
      ((Complex.ofRealCLM.integrable_comp him).const_mul Complex.I)
  refine ⟨ν, f, hfin, hf_int, fun k => ?_⟩
  have hle_re : (μ k).re.totalVariation ≤ ν := by
    refine Measure.le_iff.mpr fun s _ => ?_
    calc
      (μ k).re.totalVariation s
        ≤ ((μ k).re.totalVariation + (μ k).im.totalVariation) s := by
          simp only [Measure.add_apply]
          exact le_self_add
      _ ≤ ν s := by
          simpa [ν] using single_le_sum (f := fun j =>
            ((μ j).re.totalVariation + (μ j).im.totalVariation) s)
            (fun _ _ => zero_le) (mem_univ k)
  have hle_im : (μ k).im.totalVariation ≤ ν := by
    refine Measure.le_iff.mpr fun s _ => ?_
    calc
      (μ k).im.totalVariation s
        ≤ ((μ k).re.totalVariation + (μ k).im.totalVariation) s := by
          simp only [Measure.add_apply]
          exact le_add_self
      _ ≤ ν s := by
          simpa [ν] using single_le_sum (f := fun j =>
            ((μ j).re.totalVariation + (μ j).im.totalVariation) s)
            (fun _ _ => zero_le) (mem_univ k)
  have hνeq : ν.toENNRealVectorMeasure.ennrealToMeasure = ν :=
    VectorMeasure.equivMeasure.right_inv ν
  have hac_re : (μ k).re ≪ᵥ ν.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, hνeq]
    exact Measure.absolutelyContinuous_of_le hle_re
  have hac_im : (μ k).im ≪ᵥ ν.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, hνeq]
    exact Measure.absolutelyContinuous_of_le hle_im
  have hrn_re : ν.withDensityᵥ ((μ k).re.rnDeriv ν) = (μ k).re :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hac_re
  have hrn_im : ν.withDensityᵥ ((μ k).im.rnDeriv ν) = (μ k).im :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hac_im
  ext s hs
  rw [withDensityᵥ_apply (hf_int k) hs]
  apply Complex.ext
  · have hcomp := Complex.reCLM.integral_comp_comm ((hf_int k).integrableOn (s := s))
    change Complex.reCLM (∫ x in s, f k x ∂ν) = (μ k s).re
    rw [← hcomp]
    have hre_f : ∀ x, Complex.reCLM (f k x) = (μ k).re.rnDeriv ν x := fun x => by
      simp [f]
    simp_rw [hre_f]
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs, hrn_re]
    rfl
  · have hcomp := Complex.imCLM.integral_comp_comm ((hf_int k).integrableOn (s := s))
    change Complex.imCLM (∫ x in s, f k x ∂ν) = (μ k s).im
    rw [← hcomp]
    have him_f : ∀ x, Complex.imCLM (f k x) = (μ k).im.rnDeriv ν x := fun x => by
      simp [f]
    simp_rw [him_f]
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs, hrn_im]
    rfl

lemma wdfs {K : Type*} [MeasurableSpace K]
    {ν : Measure K} {ι : Type*} (s : Finset ι) {g : ι → K → ℂ}
    (hg : ∀ i ∈ s, Integrable (g i) ν) :
    ν.withDensityᵥ (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, ν.withDensityᵥ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact withDensityᵥ_zero
  | @insert a t hat ih =>
    have ha : Integrable (g a) ν := hg a (mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (g i) ν := fun i hi => hg i (mem_insert_of_mem hi)
    have ht_sum : Integrable (fun x => ∑ i ∈ t, g i x) ν :=
      integrable_finsetSum t ht
    have hfun : (fun x => ∑ i ∈ insert a t, g i x) =
        g a + (fun x => ∑ i ∈ t, g i x) := by
      funext x
      simp [sum_insert hat]
    rw [hfun, withDensityᵥ_add ha ht_sum, ih ht, sum_insert hat]

lemma tvwd {K : Type*} [MeasurableSpace K]
    {ν : Measure K} {g : K → ℂ} (hg : Integrable g ν) :
    tvNorm (ν.withDensityᵥ g) = ∫ x, ‖g x‖ ∂ν := by
  unfold tvNorm
  rw [Measure.variation_withDensityᵥ hg, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
    hg.norm.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  exact (ofReal_norm (g x)).symm

lemma alsas {n : ℕ} (A : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, A ε) / (2 : ℝ) ^ n ≤
      sqrt ((∑ ε : Fin n → Bool, A ε ^ 2) / (2 : ℝ) ^ n) := by
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by positivity
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n → Bool => (1 : ℝ)) A
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    cfb] at hcs
  have hsq : ((∑ ε : Fin n → Bool, A ε) / N) ^ 2 ≤ (∑ ε : Fin n → Bool, A ε ^ 2) / N := by
    rw [div_pow]
    rw [div_le_div_iff₀ (pow_pos hN 2) hN]
    have hcs' : (∑ ε : Fin n → Bool, A ε) ^ 2 ≤ N * ∑ ε : Fin n → Bool, A ε ^ 2 := hcs
    nlinarith
  calc
    (∑ ε : Fin n → Bool, A ε) / N ≤ sqrt (((∑ ε : Fin n → Bool, A ε) / N) ^ 2) :=
      le_sqrt_of_sq_le le_rfl
    _ ≤ sqrt ((∑ ε : Fin n → Bool, A ε ^ 2) / N) := sqrt_le_sqrt hsq

lemma c2cm {K : Type*} [MeasurableSpace K]
    (n : ℕ) (μ : Fin n → ComplexMeasure K) :
    sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) ≤
      sqrt 3 * sqrt
        ((∑ ε : Fin n → Bool,
          tvNorm (∑ k : Fin n, rS ε k • μ k) ^ 2) /
          (2 : ℝ) ^ n) := by
  obtain ⟨ν, f, _, hf_int, hf_eq⟩ := cmwdr μ
  have htv : ∀ k : Fin n, tvNorm (μ k) = ∫ x, ‖f k x‖ ∂ν := by
    intro k
    rw [← hf_eq k, tvwd (hf_int k)]
  have hsmul_int : ∀ (ε : Fin n → Bool) (k : Fin n),
      Integrable (fun x => rS ε k • f k x) ν :=
    fun ε k => (hf_int k).smul (rS ε k)
  have hsum_int : ∀ ε : Fin n → Bool,
      Integrable (fun x => ∑ k : Fin n, rS ε k • f k x) ν :=
    fun ε => integrable_finsetSum univ fun k _ => hsmul_int ε k
  have htv_sum : ∀ ε : Fin n → Bool,
      tvNorm (∑ k : Fin n, rS ε k • μ k) =
        ∫ x, ‖∑ k : Fin n, rS ε k • f k x‖ ∂ν := by
    intro ε
    have hlin : ∑ k : Fin n, rS ε k • μ k =
        ν.withDensityᵥ (fun x => ∑ k : Fin n, rS ε k • f k x) := by
      rw [wdfs univ fun k _ => hsmul_int ε k]
      refine sum_congr rfl fun k _ => ?_
      rw [withDensityᵥ_smul', hf_eq k]
    rw [hlin, tvwd (hsum_int ε)]
  let F : K → EuclideanSpace ℝ (Fin n) := fun x =>
    ∑ k : Fin n, ‖f k x‖ • EuclideanSpace.single k (1 : ℝ)
  have hF_int : Integrable F ν :=
    integrable_finsetSum univ fun k _ => (hf_int k).norm.smul_const _
  have hF_norm : ∀ x : K, ‖F x‖ = sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hcoord : (F x).ofLp k = ‖f k x‖ := by
      simp [F, Pi.single_apply]
    rw [hcoord, norm_eq_abs, sq_abs]
  have hIntF_norm : ‖∫ x, F x ∂ν‖ = sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) := by
    have hIntF : ∫ x, F x ∂ν =
        ∑ k : Fin n, (∫ x, ‖f k x‖ ∂ν) • EuclideanSpace.single k (1 : ℝ) := by
      dsimp only [F]
      rw [integral_finsetSum univ fun k _ => (hf_int k).norm.smul_const _]
      refine sum_congr rfl fun k _ => integral_smul_const _ _
    rw [hIntF, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hcoord :
        (∑ j : Fin n, (∫ x, ‖f j x‖ ∂ν) • EuclideanSpace.single j (1 : ℝ)).ofLp k =
          ∫ x, ‖f k x‖ ∂ν := by
      simp [Pi.single_apply]
    rw [hcoord, norm_eq_abs, sq_abs, htv k]
  have hmink : sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) ≤
      ∫ x, sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) ∂ν := by
    rw [← hIntF_norm]
    simpa only [hF_norm] using norm_integral_le_integral_norm F
  have hrhs_int : Integrable (fun x =>
      sqrt 3 *
        ((∑ ε : Fin n → Bool, ‖∑ k : Fin n, rS ε k • f k x‖) /
          (2 : ℝ) ^ n)) ν := by
    refine Integrable.const_mul ?_ (sqrt 3)
    refine Integrable.div_const ?_ ((2 : ℝ) ^ n)
    exact integrable_finsetSum univ fun ε _ => (hsum_int ε).norm
  have hkhint_int :
      ∫ x, sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) ∂ν ≤
        sqrt 3 *
          ((∑ ε : Fin n → Bool,
            tvNorm (∑ k : Fin n, rS ε k • μ k)) /
            (2 : ℝ) ^ n) := by
    calc
      ∫ x, sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) ∂ν
        ≤ ∫ x, sqrt 3 *
            ((∑ ε : Fin n → Bool,
                ‖∑ k : Fin n, rS ε k • f k x‖) / (2 : ℝ) ^ n) ∂ν := by
          refine integral_mono ?_ hrhs_int fun x => kCx (fun k => f k x)
          simpa only [hF_norm] using hF_int.norm
      _ = sqrt 3 *
            ((∑ ε : Fin n → Bool,
              ∫ x, ‖∑ k : Fin n, rS ε k • f k x‖ ∂ν) / (2 : ℝ) ^ n) := by
          rw [integral_const_mul, integral_div,
            integral_finsetSum univ fun ε _ => (hsum_int ε).norm]
      _ = sqrt 3 *
            ((∑ ε : Fin n → Bool,
              tvNorm (∑ k : Fin n, rS ε k • μ k)) /
              (2 : ℝ) ^ n) := by
          simp_rw [htv_sum]
  calc
    sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2)
      ≤ ∫ x, sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) ∂ν := hmink
    _ ≤ sqrt 3 *
          ((∑ ε : Fin n → Bool,
            tvNorm (∑ k : Fin n, rS ε k • μ k)) /
            (2 : ℝ) ^ n) := hkhint_int
    _ ≤ sqrt 3 * sqrt
          ((∑ ε : Fin n → Bool,
            tvNorm (∑ k : Fin n, rS ε k • μ k) ^ 2) /
            (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (alsas _) (sqrt_nonneg 3)

end M27

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_275537.main := by
  intro K _ _ _ _ _
  refine ⟨sqrt 3, sqrt_pos.mpr (by norm_num), fun n μ _ => ?_⟩
  exact M27.c2cm n μ
