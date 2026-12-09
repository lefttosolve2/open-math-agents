/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit 1f87bdb4050f0243bc9f91f2c1edace050c87416).
Proof from @bufoproover (PR #187814, commit 3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf).
Source: https://github.com/bufoproover/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/oeis-a217472.lean
Changes: added source attribution, normalized line endings, adapted the proof to the merged statement, and removed an unused tactic.
-/

import OMAStatements.S_oeis_a217472

namespace OMA.Melham
open Polynomial
open OMA.S_oeis_a217472 (lucas)

def F (n : ℕ) : ℤ := Nat.fib n
def L (n : ℕ) : ℤ := lucas (2 * n + 1)
def M (n : ℕ) : ℤ := ∏ j ∈ Finset.range n, L j

lemma mstep (n : ℕ) : M (n+1) = M n * L n := Finset.prod_range_succ _ _

lemma lrec0 (n : ℕ) : (lucas (n+2) : ℤ) = (lucas (n+1) : ℤ) + lucas n := by
  simpa only [add_comm] using
    (show lucas (n + 2) = lucas n + lucas (n + 1) from rfl)

lemma lpos (n : ℕ) : 0 < (lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ => rw [lrec0]; omega

lemma mpos (n : ℕ) : 0 < M n := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [mstep]; exact mul_pos ih (lpos _)

lemma lrec (n : ℕ) : L (n+2) = 3 * L (n+1) - L n := by
  unfold L
  have a := lrec0 (2*n+1)
  have b := lrec0 (2*n+1+1)
  have c := lrec0 (2*n+1+2)
  rw [show 2*(n+2)+1 = (2*n+1+2)+2 by omega, show 2*(n+1)+1 = 2*n+1+2 by omega]
  linear_combination c + b - a

lemma frec (n : ℕ) : F (n+2) = F (n+1) + F n := by
  simp [F, Nat.fib_add_two, add_comm]

lemma fstep (n : ℕ) : F (2*(n+1)) = F (2*n+1) + F (2*n) ∧
    F (2*(n+1)+1) = 2 * F (2*n+1) + F (2*n) := by
  have a := frec (2*n)
  have b := frec (2*n+1)
  rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+1 = 2*n+1+2 by omega]
  constructor
  · exact a
  · linear_combination b + a

lemma fnorm (n : ℕ) : F (2*n+1)^2 - F (2*n+1)*F (2*n) - F (2*n)^2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(fstep n).1, (fstep n).2]
    linear_combination ih

lemma fpair (n : ℕ) : F (2*(n+1)+1) - F (2*n+1) = F (2*(n+1)) ∧
    F (2*(n+1)+1) * F (2*n+1) = 1 + F (2*(n+1))^2 := by
  rw [(fstep n).1, (fstep n).2]
  constructor
  · ring
  · linear_combination fnorm n

noncomputable def D : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 3 + 4 * X
  | n+2 => (2 + 3 * X) * D (n+1) - (1 + X)^2 * D n

lemma diffD (u v t : ℤ) (h : u-v = t) (h' : u*v = 1+t^2) (j : ℕ) :
    u^(2*j+1) - v^(2*j+1) = t * (D j).eval (t^2) := by
  have e : u^2 + v^2 = 2 + 3*t^2 := by
    nlinarith [congrArg (fun z : ℤ => z^2) h]
  induction j using Nat.twoStepInduction with
  | zero => simpa [D] using h
  | one =>
    simp only [D, eval_add, eval_mul, eval_X, eval_ofNat]
    change u^3 - v^3 = t * (3 + 4*t^2)
    calc
      _ = (u-v)*(u^2+v^2+u*v) := by ring
      _ = _ := by rw [h, e, h']; ring
  | more j h₀ h₁ =>
    have idx (i : ℕ) : 2*(i+1)+1 = (2*i+1)+2 := by omega
    calc
      _ = (u^2+v^2)*(u^(2*(j+1)+1)-v^(2*(j+1)+1)) - (u*v)^2*(u^(2*j+1)-v^(2*j+1)) := by
        rw [idx (j+1), idx j]
        simp only [pow_add]
        ring
      _ = _ := by
        rw [h₀, h₁, e, h', D]
        simp only [eval_sub, eval_mul, eval_add, eval_X, eval_pow, eval_one, eval_ofNat]
        ring

lemma dZero (n : ℕ) : (D n).eval 0 = 2*(n : ℤ)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [D]
  | one => norm_num [D]
  | more n h₀ h₁ =>
    simp only [D, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, h₀, h₁]
    push_cast
    ring

lemma topMul {p q : Polynomial ℤ} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
  simpa using Mathlib.Tactic.ComputeDegree.coeff_mul_add_of_le_natDegree_of_eq_ite hp hq rfl rfl (le_refl (a+b))

lemma dInfo (n : ℕ) : (D n).natDegree ≤ n ∧ (D n).coeff n = L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D, show L 0 = 1 by decide]
  | one =>
    constructor
    · unfold D
      compute_degree!
    · rw [show L 1 = 4 by decide, D]
      compute_degree!
  | more n h₀ h₁ =>
    let p : Polynomial ℤ := 2 + 3 * X
    let q : Polynomial ℤ := (1 + X)^2
    have pd : p.natDegree ≤ 1 := by dsimp [p]; compute_degree!
    have qd : q.natDegree ≤ 2 := by dsimp [q]; compute_degree!
    have pc : p.coeff 1 = 3 := by dsimp [p]; compute_degree!
    have qc : q.coeff 2 = 1 := by dsimp [q]; compute_degree!
    obtain ⟨a₀, b₀⟩ := h₀
    obtain ⟨a₁, b₁⟩ := h₁
    rw [D]
    change (p * D (n+1) - q * D n).natDegree ≤ n+2 ∧
      (p * D (n+1) - q * D n).coeff (n+2) = L (n+2)
    have i₁ : 1 + (n+1) = n+2 := by omega
    have i₀ : 2+n = n+2 := by omega
    have pp : (p * D (n+1)).natDegree ≤ n+2 := by simpa only [i₁] using natDegree_mul_le_of_le pd a₁
    have qq : (q * D n).natDegree ≤ n+2 := by simpa only [i₀] using natDegree_mul_le_of_le qd a₀
    refine ⟨(natDegree_sub_le_iff_left qq).2 pp, ?_⟩
    have e₁ := topMul pd a₁
    have e₀ := topMul qd a₀
    rw [i₁, pc, b₁] at e₁
    rw [i₀, qc, b₀, one_mul] at e₀
    rw [coeff_sub, e₁, e₀, lrec]

lemma powSubDegree (k : ℕ) : ((X : Polynomial ℤ)^k - 1).natDegree ≤ k := by
  apply (natDegree_sub_le_iff_left (by simp)).2
  simp

lemma powSubCoeff (k : ℕ) (hk : k ≠ 0) : ((X : Polynomial ℤ)^k - 1).coeff k = 1 := by
  simp [coeff_sub, coeff_X_pow, coeff_one, hk]

structure Rep (m : ℕ) (A Q : Polynomial ℤ) : Prop where
  bound : Q.natDegree ≤ 2*m+1
  top : Q.coeff (2*m+1) = M m * A.coeff m
  root : Q.eval 1 = 0
  deriv : (derivative Q).eval 1 = M (m+1) * A.eval 0
  diff : ∀ (u v t : ℤ), u-v = t → u*v = 1+t^2 →
    Q.eval u - Q.eval v = t * M (m+1) * A.eval (t^2)

set_option maxHeartbeats 400000 in
lemma rep (m : ℕ) (A : Polynomial ℤ) (hA : A.natDegree ≤ m) : ∃ Q, Rep m A Q := by
  induction m generalizing A with
  | zero =>
    have a := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hA)
    refine ⟨C (A.coeff 0) * (X - 1), ?_⟩
    constructor
    · exact (natDegree_C_mul_le _ _).trans (by simpa using powSubDegree 1)
    · simp [coeff_sub, coeff_one, M]
    · simp
    · rw [a]
      simp [M, show L 0 = 1 by decide]
    · intro u v t h _
      have e : A.eval (t^2) = A.coeff 0 := (congrArg (eval (t^2)) a).trans eval_C
      rw [e]
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
      simp only [M, Finset.prod_range_succ, Finset.prod_range_zero, show L 0 = 1 by decide, mul_one]
      linear_combination (A.coeff 0) * h
  | succ m ih =>
    let a := A.coeff (m+1)
    let B := C (L (m+1)) * A - C a * D (m+1)
    have hB : B.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases e : j = m+1
      · subst j
        simp [B, a, coeff_sub, (dInfo (m+1)).2, mul_comm]
      · have hj' : m+1 < j := by omega
        simp [B, coeff_sub, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hj'),
          coeff_eq_zero_of_natDegree_lt ((dInfo (m+1)).1.trans_lt hj')]
    obtain ⟨Q, hQ⟩ := ih B hB
    let k := 2*(m+1)+1
    let c := M (m+1) * a
    have hk : 2*m+1 < k := by dsimp [k]; omega
    refine ⟨Q + C c * (X^k-1), ?_⟩
    constructor
    · exact (natDegree_add_le_iff_left _ _ ((natDegree_C_mul_le _ _).trans (powSubDegree k))).2 (hQ.bound.trans hk.le)
    · change (Q + C c * (X^k-1)).coeff k = c
      simp [coeff_add, coeff_eq_zero_of_natDegree_lt (hQ.bound.trans_lt hk), powSubCoeff k (by omega)]
    · simp [hQ.root]
    · simp only [derivative_add, derivative_C_mul, derivative_sub, derivative_X_pow, derivative_one,
        sub_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, hQ.deriv]
      rw [mstep (m+1)]
      simp only [B, eval_sub, eval_mul, eval_C, dZero]
      dsimp [c, k]
      ring
    · intro u v t h h'
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
      rw [mstep (m+1)]
      have e := hQ.diff u v t h h'
      simp only [B, eval_sub, eval_mul, eval_C] at e
      have f := diffD u v t h h' (m+1)
      change u^k - v^k = _ at f
      dsimp [c]
      linear_combination e + M (m+1) * a * f

lemma evalFib (m : ℕ) (Q : Polynomial ℤ) (hQ : Rep m (X^m) Q) (n : ℕ) :
    Q.eval (F (2*n+1)) = M (m+1) * ∑ k ∈ Finset.range (n+1), F (2*k)^(2*m+1) := by
  induction n with
  | zero => simpa [F] using hQ.root
  | succ n ih =>
    have e := hQ.diff _ _ _ (fpair n).1 (fpair n).2
    rw [ih] at e
    simp only [eval_pow, eval_X, ← pow_mul] at e
    rw [Finset.sum_range_succ]
    have he : F (2*(n+1)) ^ (2*m+1) = F (2*(n+1)) ^ (2*m) * F (2*(n+1)) := pow_succ _ _
    rw [he]
    linear_combination e

lemma doubleRoot (Q : Polynomial ℤ) (hr : Q.eval 1 = 0) (hd : (derivative Q).eval 1 = 0) :
    ∃ P, Q = (X-1)^2 * P := by
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot 1 from hr)
  rw [hR] at hd
  have hR' : R.IsRoot 1 := by
    simpa [IsRoot, derivative_mul, derivative_sub] using hd
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr hR'
  refine ⟨P, ?_⟩
  rw [hR, hP, map_one, pow_two, mul_assoc]

end OMA.Melham

open Polynomial OMA.Melham in
theorem OMA.solution : type_of% @OMA.S_oeis_a217472.main := by
  intro m hm
  obtain ⟨Q,hQ⟩ := rep m (X^m) (by simp)
  have hcoef : Q.coeff (2*m+1) = M m := by simpa [coeff_X_pow] using hQ.top
  have hc : Q.coeff (2*m+1) ≠ 0 := by rw [hcoef]; exact (mpos m).ne'
  have hdeg := eq_natDegree_of_le_mem_support hQ.bound (mem_support_iff.mpr hc)
  have hne : Q ≠ 0 := by intro h; simp [h] at hc
  have hd : (derivative Q).eval 1 = 0 := by
    simpa [zero_pow (by omega : m ≠ 0)] using hQ.deriv
  obtain ⟨P,hP⟩ := doubleRoot Q hQ.root hd
  refine ⟨P, ?_, ?_⟩
  · have hp : P ≠ 0 := by
      intro hp
      apply hne
      simp [hP, hp]
    have hx : (X : Polynomial ℤ)-1 ≠ 0 := by
      simpa only [map_one] using (X_sub_C_ne_zero (1 : ℤ))
    rw [hP, natDegree_mul (pow_ne_zero _ hx) hp, natDegree_pow,
      ← map_one C, natDegree_X_sub_C] at hdeg
    omega
  · intro n
    change M (m+1) * (∑ k ∈ Finset.range (n+1), F (2*k)^(2*m+1)) =
      (F (2*n+1)-1)^2 * P.eval (F (2*n+1))
    rw [← evalFib m Q hQ n, hP]
    simp
