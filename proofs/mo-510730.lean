-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Statement by @JeremyDevs. First LTS proof by @Solfanbtc in PR #54545.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/656263605fe74a6d743dcf89f5654c6294e3f898/proofs/mo-510730.lean
-- Changes: separate the p-periodic sign from the signed factorial quotient.
-- Retain the block factorization and finite-difference interpretation.
import OMAStatements.S_mo_510730

namespace BinomialSteps

open Finset OMA.S_mo_510730
open scoped fwdDiff

variable {p : ℕ}

/-- A divisibility version of the discrete product rule. No coefficients are needed. -/
lemma split_product (n : ℕ) (c : ℤ) (f g : ℕ → ℤ)
    (h : ∀ i j, i + j = n → ∀ x y, c ∣ Δ_[1]^[i] f x * Δ_[1]^[j] g y) (x : ℕ) :
    c ∣ Δ_[1]^[n] (fun t => f t * g t) x := by
  induction n generalizing f g x with
  | zero => exact h 0 0 rfl x x
  | succ n ih =>
    have step : Δ_[1] (fun t => f t * g t) =
        (fun t => Δ_[1] f t * g (t + 1)) + (fun t => f t * Δ_[1] g t) := by
      ext t
      simp only [fwdDiff, Pi.add_apply]
      ring
    rw [Function.iterate_succ_apply, step, fwdDiff_iter_add, Pi.add_apply]
    apply dvd_add
    · refine ih (Δ_[1] f) (fun t => g (t+1)) ?_ x
      intro i j hij u v
      rw [fwdDiff_iter_comp_add]
      exact h (i+1) j (by omega) u (v+1)
    · exact ih f (Δ_[1] g) (fun i j hij u v => h i (j+1) (by omega) u v) x

lemma combine {i j k : ℕ} {a b : ℤ} (h : k ≤ i + j)
    (ha : (p : ℤ)^i ∣ a) (hb : (p : ℤ)^j ∣ b) : (p : ℤ)^k ∣ a*b := by
  apply (pow_dvd_pow (p : ℤ) h).trans
  rw [pow_add]
  exact mul_dvd_mul ha hb

/-- Each difference of a product of affine factors costs at least one power of p. -/
lemma affine (p : ℕ) (s : Finset ℕ) (n x : ℕ) :
    (p : ℤ)^n ∣ Δ_[1]^[n] (fun t : ℕ => ∏ i ∈ s, ((p : ℤ) * t + i)) x := by
  induction s using Finset.induction_on generalizing n x with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [prod_empty]
      rw [Function.iterate_succ_apply, fwdDiff_const]
      simp [fwdDiff_iter_eq_sum_shift]
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    apply split_product
    intro i j hij u v
    refine combine (le_of_eq hij.symm) ?_ (ih j v)
    have first : Δ_[1] (fun t : ℕ => (p : ℤ) * t + a) = fun _ => (p : ℤ) := by
      ext t
      simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
      ring
    match i with
    | 0 => simp
    | 1 => rw [Function.iterate_one, first, pow_one]
    | i+2 =>
      rw [Function.iterate_succ_apply, first, Function.iterate_succ_apply, fwdDiff_const]
      simp [fwdDiff_iter_eq_sum_shift]

def block (p t : ℕ) : ℤ := ∏ i ∈ Ico 1 p, ((p : ℤ)*t+i)

lemma wilson (hp : p.Prime) (x : ℕ) : (p : ℤ) ∣ block p x + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := ZMod.wilsons_lemma p
  rw [← prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.pos, Nat.cast_prod] at h
  simp [block, h]

def errorTerm (p t : ℕ) : ℤ := -(block p t + 1)

lemma block_power (hp : p.Prime) (ho : 2 < p) (n x : ℕ) :
    (p : ℤ)^((n+1)/(p-1)+1) ∣ Δ_[1]^[n] (errorTerm p) x := by
  cases n with
  | zero =>
    rw [Nat.div_eq_of_lt (by omega : 0+1 < p-1), zero_add, pow_one]
    exact dvd_neg.mpr (wilson hp x)
  | succ m =>
    have deriv : Δ_[1] (errorTerm p) = (-1 : ℤ) • Δ_[1] (block p) := by
      ext t
      simp [errorTerm, fwdDiff]
      ring
    rw [Function.iterate_succ_apply, deriv, fwdDiff_iter_const_smul, Pi.smul_apply,
      smul_eq_mul, neg_one_mul, dvd_neg, ← Function.iterate_succ_apply]
    by_cases small : p = 3 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := small
      change (3 : ℤ)^2 ∣ block 3 (x+1) - block 3 x
      have hb (t : ℕ) : block 3 t = (3*(t : ℤ)+1)*(3*t+2) := by
        unfold block
        rw [show Ico 1 (3 : ℕ) = {1,2} by decide]
        norm_num
      rw [hb, hb]
      exact ⟨2*(x : ℤ)+2, by push_cast; ring⟩
    have le : (m+1+1)/(p-1) < m+1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      by_cases h : m = 0
      · subst m
        simp
        omega
      have := Nat.mul_le_mul_left (m+1) (show 2 ≤ p-1 by omega)
      omega
    exact (pow_dvd_pow (p : ℤ) le).trans (affine p (Ico 1 p) (m+1) x)

/-- The signed factorial quotient, starting with index zero. -/
def smooth (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => -block p n * smooth p n

lemma exact_factorial (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (p * n).factorial =
      (p ^ n * n.factorial) * ∏ j ∈ range n, ∏ i ∈ Ico 1 p, (p*j+i) := by
  have fact (a m : ℕ) :
      (a+m).factorial = a.factorial * ∏ i ∈ Ico 1 (m+1), (a+i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, ih, prod_Ico_succ_top (show 1 ≤ m+1 by omega)]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, fact, ih, prod_Ico_succ_top hp, prod_range_succ, pow_succ,
      Nat.factorial_succ]
    ring

lemma smooth_eq (hp : 0 < p) (n : ℕ) :
    smooth p n = (-1 : ℤ)^n *
      (((p*n).factorial / (p^n * n.factorial) : ℕ) : ℤ) := by
  rw [exact_factorial p hp n, Nat.mul_div_cancel_left _ (by positivity)]
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    rw [smooth, ih, prod_range_succ, pow_succ]
    simp only [block, Nat.cast_prod, Nat.cast_add, Nat.cast_mul]
    ring

/-- All positive differences have strictly more precision than their order
divided by p−1. This strict inequality is useful for detecting exact valuations. -/
lemma smooth_power (hp : p.Prime) (ho : 2 < p) (n : ℕ) (hn : 0 < n) (x : ℕ) :
    (p : ℤ)^(n/(p-1)+1) ∣ Δ_[1]^[n] (smooth p) x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      have deriv : Δ_[1] (smooth p) = fun t => errorTerm p t * smooth p t := by
        ext t
        simp only [fwdDiff, smooth, errorTerm]
        ring
      rw [Function.iterate_succ_apply, deriv]
      apply split_product
      intro i j hij u v
      by_cases hj : j = 0
      · subst j
        simp only [Nat.add_zero] at hij
        subst i
        exact dvd_mul_of_dvd_left (block_power hp ho n u) _
      refine combine ?_ (block_power hp ho i u) (ih j (by omega) (by omega) v)
      have hd : 0 < p-1 := by omega
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [add_mul]
      have h₁ := (Nat.div_lt_iff_lt_mul hd (x := i+1)).mp (Nat.lt_succ_self _)
      have h₂ := (Nat.div_lt_iff_lt_mul hd (x := j)).mp (Nat.lt_succ_self _)
      simp only [Nat.succ_eq_add_one] at h₁ h₂
      omega

/-- For any p-periodic sequence the p-th difference can be expressed using
only orders 1 through p−1, all with coefficients divisible by p. -/
lemma recurrence (hp : 0 < p) {g : ℕ → ℤ} (hg : Function.Periodic g p) (r x : ℕ) :
    Δ_[1]^[p+r] g x = -∑ i ∈ Ico 1 p, (p.choose i : ℤ) * Δ_[1]^[i+r] g x := by
  let f := Δ_[1]^[r] g
  have per : f (x+p) = f x := by
    change Δ_[1]^[r] g (x+p) = _
    rw [← fwdDiff_iter_comp_add, show (fun t => g (t+p)) = g from funext hg]
  have h := shift_eq_sum_fwdDiff_iter 1 f p x
  rw [nsmul_eq_mul, mul_one, Nat.cast_id, per, sum_range_succ, ← sum_range_add_sum_Ico _ hp] at h
  simp only [nsmul_eq_mul, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Function.iterate_zero_apply, Nat.choose_self] at h
  simp only [Function.iterate_add_apply]
  change Δ_[1]^[p] f x = -∑ i ∈ Ico 1 p, (p.choose i : ℤ) * Δ_[1]^[i] f x
  linarith

lemma periodic_power (hp : p.Prime) {g : ℕ → ℤ} (hg : Function.Periodic g p)
    (k n x : ℕ) (hn : k * (p-1) < n) : (p : ℤ)^k ∣ Δ_[1]^[n] g x := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    have hpos := hp.pos
    rw [show n = p+(n-p) by omega, recurrence hp.pos hg, dvd_neg, pow_succ']
    apply dvd_sum
    intro i hi
    rw [mem_Ico] at hi
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hi.2))
      (ih _ (by omega))

def signs (p j : ℕ) : ℤ := (-1 : ℤ)^(j + (j+1)/p)

lemma repeating (hp : p.Prime) (ho : 2 < p) : Function.Periodic (signs p) p := by
  intro j
  have he : Even (p+1) := (hp.odd_of_ne_two (by omega)).add_one
  unfold signs
  rw [show j+p+1=j+1+p by omega, Nat.add_div_right _ hp.pos,
    show j+p+((j+1)/p+1) = j+(j+1)/p+(p+1) by omega, pow_add, he.neg_one_pow, mul_one]

lemma difference_sum (hp : 0 < p) (n : ℕ) :
    a p (n+1) = Δ_[1]^[n] (fun j => smooth p (j+1) * signs p j) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold a
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [nsmul_eq_mul, mul_one, Nat.cast_id, zero_add, smooth_eq hp, smul_eq_mul, Nat.add_sub_cancel]
  unfold signs
  have e : n+1+(j+1)/p+j = n-j+(j+1)+(j+(j+1)/p) := by omega
  rw [e, pow_add, pow_add]
  ring

lemma near_one (hp : p.Prime) (x : ℕ) : (p : ℤ) ∣ smooth p x - 1 := by
  induction x with
  | zero => simp [smooth]
  | succ n ih =>
    rw [smooth, show -block p n * smooth p n - 1 =
        -(block p n + 1) * smooth p n + (smooth p n - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr (wilson hp n)) _) ih

lemma remainder_power (hp : p.Prime) (ho : 2 < p) (i x : ℕ) :
    (p : ℤ)^(i/(p-1)+1) ∣ Δ_[1]^[i] (fun t => smooth p (t+1) - 1) x := by
  cases i with
  | zero => simpa using near_one hp (x+1)
  | succ i =>
    have h : Δ_[1] (fun t => smooth p (t+1) - 1) =
        Δ_[1] (fun t => smooth p (t+1)) := by ext t; simp [fwdDiff]
    rw [Function.iterate_succ_apply, h, ← Function.iterate_succ_apply, fwdDiff_iter_comp_add]
    exact smooth_power hp ho _ (by omega) _

/-- Modulo p^(n/(p−1)), only the periodic sequence remains. -/
theorem remove_factorial (hp : p.Prime) (ho : 2 < p) (n : ℕ) :
    (p : ℤ)^(n/(p-1)) ∣ a p (n+1) - Δ_[1]^[n] (signs p) 0 := by
  rw [difference_sum hp.pos,
    show (fun j => smooth p (j+1) * signs p j) =
        (fun j => (smooth p (j+1) - 1) * signs p j) + signs p by
      ext t; simp only [Pi.add_apply]; ring,
    fwdDiff_iter_add, Pi.add_apply, add_sub_cancel_right]
  apply split_product
  intro i j hij u v
  have hi := remainder_power hp ho i u
  by_cases hj : j = 0
  · subst j
    simp only [Nat.add_zero] at hij
    subst i
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ _)).trans hi) _
  have hd : 0 < p-1 := by omega
  have hj' : (j-1)/(p-1)*(p-1) < j := by
    rw [mul_comm]
    have := Nat.mul_div_le (j-1) (p-1)
    omega
  refine combine ?_ hi (periodic_power hp (repeating hp ho) _ j v hj')
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_eq_add_one, add_assoc, add_mul]
  have h₁ := (Nat.div_lt_iff_lt_mul hd (x := i)).mp (Nat.lt_succ_self _)
  have h₂ := (Nat.div_lt_iff_lt_mul hd (x := j-1)).mp (Nat.lt_succ_self _)
  simp only [Nat.succ_eq_add_one] at h₁ h₂
  omega

end BinomialSteps

open BinomialSteps OMA.S_mo_510730 in
theorem OMA.solution : type_of% @OMA.S_mo_510730.main := by
  intro p m hp ho hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [show n+1-2 = n-1 by omega]
  by_cases hn : n = 0
  · simp [hn]
  have h : (n-1)/(p-1)*(p-1) < n := by
    rw [mul_comm]
    have := Nat.mul_div_le (n-1) (p-1)
    omega
  have h₁ := periodic_power hp (repeating hp ho) _ n 0 h
  have h₂ := (pow_dvd_pow (p : ℤ) (Nat.div_le_div_right (Nat.sub_le n 1))).trans
    (remove_factorial hp ho n)
  exact (dvd_sub_left h₁).mp h₂
